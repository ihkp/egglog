//! The `aggregate` and `run-stratified` commands.

use egglog::{EGraph, Error};

fn egraph() -> EGraph {
    let mut egraph = EGraph::default();
    egglog::aggregate::add_commands(&mut egraph).unwrap();
    egraph
}

fn run(program: &str) -> Result<(), Error> {
    egraph().parse_and_run_program(None, program).map(drop)
}

fn rejects(program: &str, message: &str) {
    let error = run(program).expect_err("the program fails").to_string();
    assert!(error.contains(message), "{error}");
}

const SORTS: &str = "
    (sort IntSet (Set i64))
    (sort IntVec (Vec i64))
    (sort StrVec (Vec String))
";

#[test]
fn a_set_aggregate_groups_rows_by_their_key() {
    run(&format!(
        "{SORTS}
        (relation edge (i64 i64))
        (edge 1 2) (edge 1 3) (edge 2 3)
        (aggregate succ edge 1 IntSet)
        (check (= (succ 1) (set-of 2 3)))
        (check (= (succ 2) (set-of 3)))
        (check (= (succ 3) (set-empty)))"
    ))
    .unwrap();
}

#[test]
fn a_vec_aggregate_orders_by_the_remaining_columns() {
    run(&format!(
        "{SORTS}
        (relation item (i64 i64 String))
        (item 0 2 \"b\") (item 0 1 \"z\") (item 0 2 \"a\") (item 0 3 \"z\") (item 1 0 \"c\")
        (aggregate items item 1 StrVec)
        (check (= (items 0) (vec-of \"z\" \"a\" \"b\" \"z\")))
        (check (= (items 1) (vec-of \"c\")))
        (check (= (items 2) (vec-empty)))"
    ))
    .unwrap();
}

#[test]
fn an_aggregate_with_an_empty_key_reads_the_whole_table() {
    run(&format!(
        "{SORTS}
        (relation num (i64))
        (num 5) (num -1) (num 3)
        (aggregate nums num 0 IntVec)
        (check (= (nums) (vec-of -1 3 5)))"
    ))
    .unwrap();
}

#[test]
fn a_stratified_run_reads_each_aggregate_after_its_source_is_complete() {
    // The rules are written in the reverse of the order they must run in.
    run(&format!(
        "{SORTS}
        (relation edge (i64 i64))
        (relation path (i64 i64))
        (relation node (i64))
        (function size (i64) i64 :no-merge)
        (relation sink (i64))
        (aggregate reach path 1 IntSet)
        (aggregate succ edge 1 IntSet)
        (ruleset r)
        (rule ((node x) (= 0 (set-length (succ x)))) ((sink x)) :ruleset r)
        (rule ((node x) (= s (reach x))) ((set (size x) (set-length s))) :ruleset r)
        (rule ((path x y) (edge y z)) ((path x z)) :ruleset r)
        (rule ((edge x y)) ((path x y) (node x) (node y)) :ruleset r)
        (edge 1 2) (edge 2 3) (edge 3 4) (edge 4 2) (edge 4 5)
        (run-stratified r)
        (check (= (size 1) 4))
        (check (= (size 2) 4))
        (check (= (size 5) 0))
        (check (sink 5))
        (fail (check (sink 4)))"
    ))
    .unwrap();
}

#[test]
fn the_last_of_an_ordered_aggregate_picks_the_last_write() {
    run(&format!(
        "{SORTS}
        (relation write (i64 i64 i64))
        (relation wrote (i64 i64))
        (relation last (i64 i64))
        (aggregate writes write 1 IntVec)
        (ruleset r)
        (rule ((wrote at v)) ((write at 0 v)) :ruleset r)
        (rule ((write at pos v) (= ps (writes at)) (= v (vec-get ps (- (vec-length ps) 1))))
              ((last at v)) :ruleset r)
        (wrote 1 7) (write 1 2 9) (write 1 1 8) (write 2 5 4)
        (run-stratified r)
        (check (last 1 9))
        (fail (check (last 1 7)))
        (check (last 2 4))"
    ))
    .unwrap();
}

#[test]
fn a_run_of_a_rule_that_calls_an_aggregate_is_an_error() {
    rejects(
        &format!(
            "{SORTS}
            (relation edge (i64 i64))
            (relation sink (i64))
            (aggregate succ edge 1 IntSet)
            (rule ((edge x y) (= 0 (set-length (succ y)))) ((sink y)))
            (run 1)"
        ),
        "run its ruleset with `run-stratified`",
    );
}

#[test]
fn a_strict_read_on_a_cycle_is_rejected() {
    rejects(
        &format!(
            "{SORTS}
            (relation edge (i64 i64))
            (aggregate succ edge 1 IntSet)
            (ruleset r)
            (rule ((edge x y) (= 1 (set-length (succ y)))) ((edge y x)) :ruleset r)
            (edge 1 2)
            (run-stratified r)"
        ),
        "reads an aggregate of `edge`",
    );
    rejects(
        &format!(
            "{SORTS}
            (relation a (i64))
            (relation b (i64))
            (aggregate as a 0 IntSet)
            (ruleset r)
            (rule ((b x) (= s (as))) ((a (+ x 1))) :ruleset r)
            (rule ((a x)) ((b x)) :ruleset r)
            (run-stratified r)"
        ),
        "reads an aggregate of `a`",
    );
}

#[test]
fn a_stratified_ruleset_that_unions_deletes_or_subsumes_is_rejected() {
    let base = "
        (datatype E (Num i64))
        (function val (i64) E :no-merge)
        (relation r (i64))
        (ruleset s)";
    rejects(
        &format!(
            "{base} (rule ((r x)) ((union (Num x) (Num (+ x 1)))) :ruleset s) (run-stratified s)"
        ),
        "unions",
    );
    rejects(
        &format!("{base} (rule ((r x)) ((delete (r x))) :ruleset s) (run-stratified s)"),
        "deletes or subsumes",
    );
    rejects(
        &format!("{base} (rule ((r x)) ((set (val x) (Num x))) :ruleset s) (run-stratified s)"),
        "whose output is an eq sort",
    );
}

#[test]
fn a_declaration_outside_the_contract_is_rejected() {
    let base = format!(
        "{SORTS}
        (datatype E (Num i64))
        (relation two (i64 i64))
        (relation triple (i64 i64 i64))
        (relation tagged (E i64))
        (sort IntVecVec (Vec IntVec))
        (relation lists (i64 IntVec))
        (relation flag ())
        (sort Fn (UnstableFn (i64) i64))
        (sort FnSet (Set Fn))
        (sort FnVec (Vec Fn))
        (sort FnVecSet (Set FnVec))
        (relation fns (i64 Fn))
        (relation fnvecs (i64 FnVec))"
    );
    for (declaration, message) in [
        ("(aggregate a nothing 0 IntSet)", "no table named `nothing`"),
        (
            "(aggregate a flag 0 IntSet)",
            "`flag` has no column to collect",
        ),
        ("(aggregate a two 2 IntSet)", "the key takes 0 to 1"),
        (
            "(aggregate a triple 0 IntSet)",
            "no `Set` of one remaining column",
        ),
        ("(aggregate a two 1 StrVec)", "does not hold `i64`"),
        (
            "(aggregate a tagged 1 IntSet)",
            "the sort `E`, whose values",
        ),
        ("(aggregate a fns 1 FnSet)", "the sort `Fn`, whose values"),
        (
            "(aggregate a fnvecs 1 FnVecSet)",
            "the sort `FnVec`, whose values",
        ),
        ("(aggregate a lists 0 IntVecVec)", "has no order"),
        ("(aggregate two two 1 IntSet)", "already defined"),
    ] {
        rejects(&format!("{base} {declaration}"), message);
    }
}

#[test]
fn a_second_stratified_run_matches_the_current_rows() {
    run(&format!(
        "{SORTS}
        (relation edge (i64 i64))
        (relation node (i64))
        (relation deg (i64 i64))
        (aggregate succ edge 1 IntSet)
        (ruleset r)
        (rule ((node x) (= s (succ x))) ((deg x (set-length s))) :ruleset r)
        (node 1) (edge 1 2)
        (run-stratified r)
        (check (deg 1 1))
        (edge 1 3)
        (run-stratified r)
        (check (deg 1 2))"
    ))
    .unwrap();
}

#[test]
fn a_lookup_in_an_action_reads_its_table_strictly() {
    run(&format!(
        "{SORTS}
        (relation edge (i64 i64))
        (relation path (i64 i64))
        (relation q (i64))
        (relation out (i64 i64))
        (function size (i64) i64 :no-merge)
        (aggregate reach path 1 IntSet)
        (ruleset r)
        (rule ((q x)) ((out x (size x))) :ruleset r :naive)
        (rule ((q x) (= s (reach x))) ((set (size x) (set-length s))) :ruleset r)
        (rule ((path x y) (edge y z)) ((path x z)) :ruleset r)
        (rule ((edge x y)) ((path x y)) :ruleset r)
        (edge 1 2) (edge 2 3) (edge 3 4) (q 1)
        (run-stratified r)
        (check (out 1 3))"
    ))
    .unwrap();
    rejects(
        "(relation q (i64))
        (function size (i64) i64 :merge (max old new))
        (ruleset r)
        (rule ((q x)) ((set (size x) (+ 1 (size x)))) :ruleset r :naive)
        (run-stratified r)",
        "reads `size` in an action",
    );
}

#[test]
fn a_merge_that_calls_an_aggregate_is_rejected() {
    let base = format!(
        "{SORTS}
        (datatype E (Num i64))
        (relation path (i64 i64))
        (relation go (i64))
        (aggregate reach path 1 IntSet)
        (function n (i64) i64 :merge (set-length (reach 1)))"
    );
    let sets = "(rule ((go x)) ((set (n 0) x)) :ruleset r)";
    let unions = "(rule ((go x)) ((union (Num x) (Num 0))) :ruleset r)";
    for (rule, run, message) in [
        (
            sets,
            "(run-stratified r)",
            "whose merge calls the aggregate `reach`",
        ),
        (sets, "(run r 1)", "whose merge calls the aggregate `reach`"),
        (
            unions,
            "(run r 1)",
            "the merge of `n` calls the aggregate `reach`",
        ),
    ] {
        rejects(&format!("{base} (ruleset r) {rule} {run}"), message);
    }
}

#[test]
fn unstable_fn_cannot_wrap_an_aggregate() {
    let base = format!(
        "{SORTS}
        (sort Reach (UnstableFn (i64) IntSet))
        (relation path (i64 i64))
        (relation q (i64))
        (relation size (i64 i64))
        (aggregate reach path 1 IntSet)"
    );
    for use_ in [
        "(rule ((q x) (= s (unstable-app (unstable-fn \"reach\") x))) ((size x (set-length s))))",
        "(relation f (Reach)) (f (unstable-fn \"reach\"))",
    ] {
        rejects(
            &format!("{base} {use_}"),
            "`unstable-fn` cannot wrap the primitive `reach`",
        );
    }
}

#[test]
fn a_later_primitive_with_the_name_of_an_aggregate_is_no_aggregate() {
    let base = "
        (sort IntVec (Vec i64))
        (relation e (i64 i64))
        (relation out (i64))
        (e 1 2) (e 1 3)
        (aggregate set-of e 1 IntVec)
        (sort IntSet (Set i64))";
    run(&format!(
        "{base}
        (rule ((e x y) (= s (set-of y 7))) ((out (set-length s))))
        (run 1)
        (check (out 2))
        (check (= (set-of 1) (vec-of 2 3)))"
    ))
    .unwrap();
    rejects(
        &format!("{base} (rule ((e x y) (= v (set-of x))) ((out (vec-length v)))) (run 1)"),
        "calls the aggregate `set-of`",
    );
}
