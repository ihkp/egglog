use super::*;

#[derive(Debug)]
pub struct UnitSort;

impl BaseSort for UnitSort {
    type Base = ();

    fn value_order(&self) -> Option<ValueOrder> {
        Some(order_by::<()>())
    }

    fn name(&self) -> &str {
        "Unit"
    }

    fn reconstruct_termdag(
        &self,
        _base_values: &BaseValues,
        _value: Value,
        termdag: &mut TermDag,
    ) -> TermId {
        termdag.lit(Literal::Unit)
    }
}
