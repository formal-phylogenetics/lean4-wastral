module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# An upper bound for `E[e^{-Y}]` from the mean and the variance of `Y ≥ 0`

For a nonnegative random variable `Y` with mean `m > 0` and variance `v`,
`E[e^{-Y}] ≤ e^{-m} + v/m²`. By convexity `E[e^{-Y}] ≥ e^{-m}` (Jensen), so this bounds the
excess of `E[e^{-Y}]` over `e^{-m}` by the variance. The proof compares `e^{-y}` with the quadratic
`e^{-m} - e^{-m}(y - m) + (y - m)²/m²`, which lies above it on `[0, ∞)`, and takes expectations.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- For a nonnegative square-integrable random variable `Y` with mean `m > 0` on a probability
space, `E[e^{-Y}] ≤ e^{-m} + Var[Y]/m²`. -/
theorem exp_neg_le_of_mean_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (hY0 : 0 ≤ᵐ[μ] Y)
    (hm : 0 < ∫ ω, Y ω ∂μ) :
    ∫ ω, Real.exp (-Y ω) ∂μ ≤
      Real.exp (-∫ ω, Y ω ∂μ) + variance Y μ / (∫ ω, Y ω ∂μ) ^ 2 := by
  sorry

end ProbabilityTheory
