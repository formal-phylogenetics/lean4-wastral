module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance

/-!
# The mean and the variance of the beta distribution

For shape parameters `a, b > 0`, the beta distribution `betaMeasure a b` lives on `[0, 1]`, has
mean `a / (a + b)` and variance `a b / ((a + b)² (a + b + 1))`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The beta distribution gives no mass outside `[0, 1]`. -/
theorem betaMeasure_compl_Icc {a b : ℝ} : betaMeasure a b (Set.Icc 0 1)ᶜ = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
  rcases not_and_or.1 (show ¬ (0 ≤ x ∧ x ≤ 1) from hx) with h | h
  · exact betaPDF_eq_zero_of_nonpos (le_of_lt (not_le.1 h))
  · exact betaPDF_eq_zero_of_one_le (le_of_lt (not_le.1 h))

/-- The mean of the beta distribution: `∫ x d Beta(a, b) = a / (a + b)`. -/
theorem integral_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ∂betaMeasure a b = a / (a + b) := by
  sorry

/-- The variance of the beta distribution: `a b / ((a + b)² (a + b + 1))`. -/
theorem variance_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    variance id (betaMeasure a b) = a * b / ((a + b) ^ 2 * (a + b + 1)) := by
  sorry

end ProbabilityTheory
