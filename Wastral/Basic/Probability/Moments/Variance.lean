module

public import Mathlib.Probability.Moments.Variance

/-!
# The variance is the least mean square deviation

For a random variable `X` on a probability space and any constant `c`,
`Var[X] ≤ E[(X - c)²]`: the variance of `X` is that of `X - c`, which is at most its second
moment.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The variance of `X` is at most the mean square deviation of `X` from any constant `c`. -/
theorem variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (c : ℝ) :
    variance X μ ≤ ∫ ω, (X ω - c) ^ 2 ∂μ := by
  rw [← variance_sub_const hX c]
  exact variance_le_expectation_sq (by fun_prop)

end ProbabilityTheory
