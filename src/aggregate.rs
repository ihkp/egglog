//! Aggregates over tables and the stratified run that makes them complete.
//!
//! [`add_commands`] adds two commands to an e-graph:
//!
//! - `(aggregate Name Source n Out)` declares the primitive `(Name k1 .. kn)`.
//!   It groups the rows of the table `Source` by their first `n` input
//!   columns and yields, for the key `k1 .. kn`, the remaining input columns
//!   of the rows in that group. `Out` is a `Set` or `Vec` sort. A `Set`
//!   holds the one remaining column. A `Vec` holds the last column, with the
//!   rows ordered by all remaining columns, left to right, in the
//!   [`Sort::value_order`] of each column's sort. A key without rows yields
//!   the empty container. No input column of `Source` has a sort whose
//!   values can hold a term of an eq sort, and a function value counts as
//!   one that can, so `union` never changes an aggregate's result.
//!   `unstable-fn` cannot wrap an aggregate. A later primitive with the
//!   name of an aggregate is an overload and no aggregate.
//! - `(run-stratified R)` runs the rules of ruleset `R` in strata, each to
//!   saturation. A rule reads the tables of its body atoms; it writes the
//!   tables its actions insert into or set. A call of an aggregate reads
//!   the aggregate's source strictly, and a lookup in a rule's actions reads
//!   its table strictly: every rule of `R` that writes the table runs to
//!   saturation in an earlier stratum. Each `run-stratified` matches a rule
//!   that reads strictly against every row again, so it sees the rows that
//!   commands added since an earlier run. The command rejects `R` when a
//!   strict read lies on a cycle of reads, and when a rule of `R` unions,
//!   deletes, subsumes, or sets a function whose output is an eq sort; those
//!   actions could change the rows that a stratum read.
//!
//! An aggregate reads its source as it is when the rule runs. A `run` of a
//! ruleset with a rule that calls an aggregate is an error. Both commands
//! reject a rule that sets a function whose `:merge` calls an aggregate,
//! and a rule that unions while such a function exists. Rows that a later
//! command adds do not retract what a stratified run derived.

use std::cmp::Ordering;

use crate::ast::{FunctionSubtype, Ruleset};
use crate::core::{GenericCoreAction, ResolvedCall};
use crate::*;
use egglog_bridge::{ScanEntry, TableAction};

/// Adds the commands `aggregate` and `run-stratified` to `egraph`.
pub fn add_commands(egraph: &mut EGraph) -> Result<(), Error> {
    egraph.add_command("aggregate".into(), Arc::new(Declare))?;
    egraph.add_command("run-stratified".into(), Arc::new(RunStratified))
}

/// The name and the source table of each aggregate, under each of its
/// external function ids.
#[derive(Clone, Default)]
struct Aggregates(HashMap<ExternalFunctionId, (String, String)>);

impl Aggregates {
    /// The name and the source of the aggregate that `call` calls.
    fn of(&self, call: &ResolvedCall) -> Option<&(String, String)> {
        match call {
            ResolvedCall::Primitive(p) => p.external_ids().find_map(|id| self.0.get(&id)),
            ResolvedCall::Func(_) => None,
        }
    }

    /// The name of an aggregate that `expr` calls.
    fn called_in(&self, expr: &ResolvedExpr) -> Option<&str> {
        match expr {
            GenericExpr::Call(_, head, args) => self
                .of(head)
                .map(|(name, _)| name.as_str())
                .or_else(|| args.iter().find_map(|a| self.called_in(a))),
            _ => None,
        }
    }

    /// Each function whose `:merge` calls an aggregate, with that aggregate.
    fn in_merges<'e>(&'e self, egraph: &'e EGraph) -> HashMap<&'e str, &'e str> {
        egraph
            .functions
            .values()
            .filter_map(|f| {
                let merge = f.decl.merge.as_ref()?;
                Some((f.name(), self.called_in(merge)?))
            })
            .collect()
    }
}

fn fail(message: String, args: &[Expr]) -> Error {
    let span = args.first().map_or_else(|| span!(), |a| a.span());
    Error::AggregateError(message, span)
}

/// Whether a value of `sort` can hold a term of an eq sort.
fn holds_terms(sort: &ArcSort) -> bool {
    sort.is_eq_sort()
        || sort.is_eq_container_sort()
        || sort.value_type() == Some(TypeId::of::<FunctionContainer>())
        || sort.is_container_sort() && sort.inner_sorts().iter().any(holds_terms)
}

struct Declare;

impl UserDefinedCommand for Declare {
    fn update(&self, egraph: &mut EGraph, args: &[Expr]) -> Result<Vec<CommandOutput>, Error> {
        let [
            Expr::Var(_, name),
            Expr::Var(_, source),
            Expr::Lit(_, Literal::Int(n)),
            Expr::Var(_, out),
        ] = args
        else {
            return Err(fail("expected (aggregate Name Source n Out)".into(), args));
        };
        if egraph.functions.contains_key(name)
            || egraph.type_info.get_prims(name).is_some()
            || egraph.commands.contains_key(name)
        {
            return Err(fail(format!("`{name}` is already defined"), args));
        }
        let Some(func) = egraph.functions.get(source) else {
            return Err(fail(format!("no table named `{source}`"), args));
        };
        let inputs = func.func_type.input.clone();
        if inputs.is_empty() {
            return Err(fail(format!("`{source}` has no column to collect"), args));
        }
        if let Some(s) = inputs.iter().find(|s| holds_terms(s)) {
            return Err(fail(
                format!(
                    "`{source}` has a column of the sort `{}`, whose values can hold a term of an eq sort",
                    s.name()
                ),
                args,
            ));
        }
        let prefix = usize::try_from(*n)
            .ok()
            .filter(|p| *p < inputs.len())
            .ok_or_else(|| {
                fail(
                    format!(
                        "`{source}` has {} columns, so the key takes 0 to {}",
                        inputs.len(),
                        inputs.len() - 1
                    ),
                    args,
                )
            })?;
        let Some(out_sort) = egraph.type_info.get_sort_by_name(out).cloned() else {
            return Err(fail(format!("no sort named `{out}`"), args));
        };
        let rest = &inputs[prefix..];
        let element = out_sort
            .is_container_sort()
            .then(|| out_sort.inner_sorts())
            .and_then(|s| s.first().cloned());
        let kind = match out_sort.value_type() {
            Some(t) if t == TypeId::of::<SetContainer>() && rest.len() == 1 => Kind::Set,
            Some(t) if t == TypeId::of::<VecContainer>() => Kind::Vec(
                rest.iter()
                    .map(|s| {
                        s.value_order().ok_or_else(|| {
                            fail(format!("the sort `{}` has no order", s.name()), args)
                        })
                    })
                    .collect::<Result<_, _>>()?,
            ),
            _ => {
                return Err(fail(
                    format!(
                        "`{out}` is no `Set` of one remaining column and no `Vec` of the last column"
                    ),
                    args,
                ));
            }
        };
        let last = rest.last().expect("one column remains");
        if element.is_none_or(|e| e.name() != last.name()) {
            return Err(fail(
                format!("`{out}` does not hold `{}`", last.name()),
                args,
            ));
        }
        let prim = Aggregate {
            name: name.clone(),
            sorts: inputs[..prefix].iter().cloned().chain([out_sort]).collect(),
            table: TableAction::new(&egraph.backend, func.backend_id),
            columns: inputs.len(),
            kind,
        };
        egraph.add_pure_primitive(prim, None);
        let registered = egraph
            .type_info
            .last_prim_mut(name)
            .expect("the aggregate is registered");
        registered.wrappable = false;
        let ids: Vec<_> = registered.context_ids.values().flatten().copied().collect();
        let aggregates = &mut egraph.extension_state_or_default::<Aggregates>().0;
        for id in ids {
            aggregates.insert(id, (name.clone(), source.clone()));
        }
        Ok(vec![])
    }
}

#[derive(Clone)]
enum Kind {
    Set,
    /// The order of each remaining column.
    Vec(Vec<ValueOrder>),
}

#[derive(Clone)]
struct Aggregate {
    name: String,
    /// The sorts of the key columns, then the output sort.
    sorts: Vec<ArcSort>,
    table: TableAction,
    columns: usize,
    kind: Kind,
}

impl Primitive for Aggregate {
    fn name(&self) -> &str {
        &self.name
    }

    fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
        SimpleTypeConstraint::new(&self.name, self.sorts.clone(), span.clone()).into_box()
    }
}

impl PurePrim for Aggregate {
    fn apply<'a, 'db>(&self, mut state: PureState<'a, 'db>, key: &[Value]) -> Option<Value> {
        let mut rows: Vec<&[Value]> = Vec::new();
        let mut buffer: Vec<Value> = Vec::new();
        let width = self.columns - key.len();
        let mut take = |entry: ScanEntry<'_>| {
            let vals = &entry.vals[..self.columns];
            if !entry.subsumed && vals[..key.len()] == *key {
                buffer.extend_from_slice(&vals[key.len()..]);
            }
        };
        match key.first() {
            Some(k) => self
                .table
                .for_each_column_value(state.inner, 0, *k, &mut take),
            None => self.table.for_each(state.inner, &mut take),
        }
        rows.extend(buffer.chunks(width));
        match &self.kind {
            Kind::Set => {
                let data = rows.iter().map(|r| r[0]).collect();
                Some(state.container_to_value(SetContainer {
                    do_rebuild: false,
                    data,
                }))
            }
            Kind::Vec(orders) => {
                let values = state.inner.base_values();
                rows.sort_by(|a, b| {
                    a.iter()
                        .zip(b.iter())
                        .zip(orders)
                        .map(|((x, y), order)| order(values, *x, *y))
                        .find(|o| *o != Ordering::Equal)
                        .unwrap_or(Ordering::Equal)
                });
                let data = rows.iter().map(|r| r[width - 1]).collect();
                Some(state.container_to_value(VecContainer {
                    do_rebuild: false,
                    data,
                }))
            }
        }
    }
}

/// Rejects a `run` of `ruleset` when one of its rules calls an aggregate.
pub(crate) fn check_run(egraph: &EGraph, ruleset: &str) -> Result<(), Error> {
    let Some(aggregates) = egraph.extension_state::<Aggregates>() else {
        return Ok(());
    };
    let merges = aggregates.in_merges(egraph);
    for (name, rule) in rules(egraph, ruleset) {
        let access = Access::of(aggregates, &merges, name, rule)
            .map_err(|m| Error::AggregateError(m, span!()))?;
        if let Some(c) = access.aggregate {
            return Err(Error::AggregateError(
                format!(
                    "rule `{name}` calls the aggregate `{c}`; run its ruleset with `run-stratified`"
                ),
                span!(),
            ));
        }
    }
    Ok(())
}

/// The rules of `ruleset` and of the rulesets it combines.
fn rules<'e>(egraph: &'e EGraph, ruleset: &str) -> Vec<(&'e str, &'e CompiledRule)> {
    let mut out = Vec::new();
    match egraph.rulesets.get(ruleset) {
        Some(Ruleset::Rules(rules)) => out.extend(rules.iter().map(|(n, r)| (n.as_str(), r))),
        Some(Ruleset::Combined(subs)) => {
            for s in subs {
                out.extend(rules(egraph, s));
            }
        }
        None => {}
    }
    out
}

/// The tables that one rule reads and writes.
#[derive(Default)]
struct Access<'e> {
    /// Each table the rule reads, with how it reads the table strictly, if
    /// it does.
    reads: Vec<(&'e str, Option<String>)>,
    writes: Vec<&'e str>,
    /// An aggregate that the rule calls.
    aggregate: Option<&'e str>,
    /// An action that a stratified run rejects.
    rejected: Option<String>,
}

impl<'e> Access<'e> {
    /// The access of rule `name`. A merge that an action of the rule can
    /// call and that calls an aggregate is an error.
    fn of(
        aggregates: &'e Aggregates,
        merges: &HashMap<&'e str, &'e str>,
        name: &str,
        rule: &'e CompiledRule,
    ) -> Result<Self, String> {
        let mut access = Access::default();
        for atom in &rule.core.body.atoms {
            access.call(aggregates, &atom.head);
        }
        for action in &rule.core.head.0 {
            match action {
                GenericCoreAction::Let(_, _, ResolvedCall::Func(f), _)
                    if f.subtype == FunctionSubtype::Custom =>
                {
                    access
                        .reads
                        .push((&f.name, Some(format!("`{}` in an action", f.name))));
                }
                GenericCoreAction::Let(_, _, ResolvedCall::Func(f), _) => {
                    access.writes.push(&f.name);
                }
                GenericCoreAction::Let(_, _, c, _) => access.call(aggregates, c),
                GenericCoreAction::Set(_, ResolvedCall::Func(f), _, _) => {
                    if let Some(a) = merges.get(f.name.as_str()) {
                        return Err(format!(
                            "rule `{name}` sets `{}`, whose merge calls the aggregate `{a}`",
                            f.name
                        ));
                    }
                    if f.output.is_eq_sort() {
                        access.rejected.get_or_insert(format!(
                            "rule `{name}` sets `{}`, whose output is an eq sort",
                            f.name
                        ));
                    }
                    access.writes.push(&f.name);
                }
                GenericCoreAction::Union(..) => {
                    if let Some((f, a)) = merges.iter().next() {
                        return Err(format!(
                            "rule `{name}` unions, and the merge of `{f}` calls the aggregate `{a}`"
                        ));
                    }
                    access
                        .rejected
                        .get_or_insert(format!("rule `{name}` unions"));
                }
                GenericCoreAction::Change(..) => {
                    access
                        .rejected
                        .get_or_insert(format!("rule `{name}` deletes or subsumes"));
                }
                _ => {}
            }
        }
        Ok(access)
    }

    /// Records a call in the body or a primitive call in an action.
    fn call(&mut self, aggregates: &'e Aggregates, c: &'e ResolvedCall) {
        match c {
            ResolvedCall::Func(f) => self.reads.push((&f.name, None)),
            ResolvedCall::Primitive(_) => {
                if let Some((name, source)) = aggregates.of(c) {
                    self.reads
                        .push((source, Some(format!("an aggregate of `{source}`"))));
                    self.aggregate.get_or_insert(name);
                }
            }
        }
    }
}

struct RunStratified;

impl UserDefinedCommand for RunStratified {
    fn update(&self, egraph: &mut EGraph, args: &[Expr]) -> Result<Vec<CommandOutput>, Error> {
        let [Expr::Var(span, ruleset)] = args else {
            return Err(fail("expected (run-stratified Ruleset)".into(), args));
        };
        if !egraph.rulesets.contains_key(ruleset) {
            return Err(Error::NoSuchRuleset(ruleset.clone(), span.clone()));
        }
        let (strata, strict) = strata(egraph, ruleset).map_err(|m| fail(m, args))?;
        for rule in strict {
            egraph.backend.reset_rule(rule);
        }
        let mut report = RunReport::default();
        for ids in strata {
            loop {
                let iteration = egraph
                    .backend
                    .run_rules(&ids, Some(&egraph.type_info))
                    .map_err(|e| Error::BackendError(e.to_string()))?;
                let changed = iteration.changed();
                report.union(RunReport::singleton(ruleset, iteration));
                if !changed {
                    break;
                }
            }
        }
        egraph.overall_run_report.union(report.clone());
        Ok(vec![CommandOutput::RunSchedule(report)])
    }
}

/// The rules of `ruleset` grouped into strata, in the order they run, and
/// the rules that read strictly.
#[allow(clippy::type_complexity)]
fn strata(
    egraph: &EGraph,
    ruleset: &str,
) -> Result<(Vec<Vec<egglog_bridge::RuleId>>, Vec<egglog_bridge::RuleId>), String> {
    let empty = Aggregates::default();
    let aggregates = egraph.extension_state::<Aggregates>().unwrap_or(&empty);
    let merges = aggregates.in_merges(egraph);
    let rules = rules(egraph, ruleset);
    let mut access = Vec::new();
    let mut writers: HashMap<&str, Vec<usize>> = HashMap::default();
    for (i, (name, rule)) in rules.iter().enumerate() {
        let a = Access::of(aggregates, &merges, name, rule)?;
        if let Some(r) = a.rejected {
            return Err(r);
        }
        for w in &a.writes {
            writers.entry(w).or_default().push(i);
        }
        access.push(a.reads);
    }
    // An edge from each writer of a table to each rule that reads it.
    let mut edges: Vec<Vec<Edge<'_>>> = vec![Vec::new(); rules.len()];
    for (r, reads) in access.iter().enumerate() {
        for &(table, ref strict) in reads {
            for &w in writers.get(table).into_iter().flatten() {
                edges[w].push(Edge {
                    to: r,
                    strict: strict.as_deref(),
                    table,
                });
            }
        }
    }
    let component = components(&edges);
    // The stratum of a component: the most strict reads on a path to it.
    // Components complete writers first in decreasing number.
    let count = component.iter().max().map_or(0, |c| c + 1);
    let mut members = vec![Vec::new(); count];
    for (r, c) in component.iter().enumerate() {
        members[*c].push(r);
    }
    let mut level = vec![0usize; count];
    for c in (0..count).rev() {
        for &w in &members[c] {
            for e in &edges[w] {
                if component[e.to] == c
                    && let Some(how) = e.strict
                {
                    return Err(format!(
                        "rule `{}` reads {how}, but rule `{}`, which writes `{}`, depends on what the first rule derives",
                        rules[e.to].0, rules[w].0, e.table
                    ));
                }
                if component[e.to] != c {
                    let l = level[c] + usize::from(e.strict.is_some());
                    level[component[e.to]] = level[component[e.to]].max(l);
                }
            }
        }
    }
    let mut strata = vec![Vec::new(); level.iter().max().map_or(0, |l| l + 1)];
    for (r, (_, rule)) in rules.iter().enumerate() {
        strata[level[component[r]]].push(rule.backend_id);
    }
    let strict = rules
        .iter()
        .zip(&access)
        .filter(|(_, reads)| reads.iter().any(|(_, s)| s.is_some()))
        .map(|((_, rule), _)| rule.backend_id)
        .collect();
    Ok((strata, strict))
}

#[derive(Clone)]
struct Edge<'t> {
    to: usize,
    /// How the reader reads the table strictly, if it does.
    strict: Option<&'t str>,
    table: &'t str,
}

/// The strongly connected component of each rule, numbered so that an edge
/// between two components runs from a higher number to a lower one.
fn components(edges: &[Vec<Edge<'_>>]) -> Vec<usize> {
    struct Tarjan<'g, 't> {
        edges: &'g [Vec<Edge<'t>>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        component: Vec<usize>,
        next: usize,
        count: usize,
    }
    impl Tarjan<'_, '_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on_stack[v] = true;
            for w in self.edges[v].iter().map(|e| e.to) {
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(i) if self.on_stack[w] => self.low[v] = self.low[v].min(i),
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    self.component[w] = self.count;
                    if w == v {
                        break;
                    }
                }
                self.count += 1;
            }
        }
    }
    let n = edges.len();
    let mut t = Tarjan {
        edges,
        index: vec![None; n],
        low: vec![0; n],
        stack: Vec::new(),
        on_stack: vec![false; n],
        component: vec![0; n],
        next: 0,
        count: 0,
    };
    for v in 0..n {
        if t.index[v].is_none() {
            t.visit(v);
        }
    }
    t.component
}
