module

public import Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise

/-!
# `Wastral.Basic.MeasureTheory.CountablePiecewise`, deprecated

Its content is the module `Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise` of the
library `Phylogenetics` of lean4-phylogenetics, with the same names
(`MeasureTheory.measurable_of_countable_fibers`, `Finset.measurable_sInf_image`, …). Import that
module instead. `Finset.measurable_inf'_real` is `Finset.measurable_inf'` there, for any measurable
infimum, and keeps its name below as a deprecated alias.
-/

deprecated_module "use Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise"
  (since := "2026-12-14")

@[expose] public section

@[deprecated (since := "2026-12-14")] alias Finset.measurable_inf'_real := Finset.measurable_inf'

end
