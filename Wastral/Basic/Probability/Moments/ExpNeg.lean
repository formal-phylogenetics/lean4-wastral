module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Wastral.Basic.Analysis.SpecialFunctions.ExpBounds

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
  set m := ∫ ω, Y ω ∂μ with hm_def
  have hYi : Integrable Y μ := hY.integrable one_le_two
  have hsq : Integrable (fun ω => (Y ω - m) ^ 2) μ :=
    (hY.sub (memLp_const m)).integrable_sq
  have hexp : Integrable (fun ω => Real.exp (-Y ω)) μ := by
    refine Integrable.of_bound (C := 1)
      (Real.continuous_exp.comp_aestronglyMeasurable hYi.1.neg) ?_
    filter_upwards [hY0] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by simpa using hω)
  have hvar : variance Y μ = ∫ ω, (Y ω - m) ^ 2 ∂μ := variance_eq_integral hYi.aemeasurable
  calc ∫ ω, Real.exp (-Y ω) ∂μ
      ≤ ∫ ω, (Real.exp (-m) - Real.exp (-m) * (Y ω - m) + (Y ω - m) ^ 2 / m ^ 2) ∂μ := by
        refine integral_mono_ae hexp ?_ ?_
        · exact ((integrable_const _).sub ((hYi.sub (integrable_const m)).const_mul _)).add
            (hsq.div_const _)
        · filter_upwards [hY0] with ω hω
          exact Real.exp_neg_le_quadratic hω hm
    _ = Real.exp (-m) + variance Y μ / m ^ 2 := by
        rw [integral_add, integral_sub, integral_const_mul, integral_sub, integral_div, hvar]
        · simp [← hm_def]
        all_goals first
          | exact integrable_const _
          | exact hYi
          | exact hsq.div_const _
          | exact (hYi.sub (integrable_const m)).const_mul _
          | exact (integrable_const _).sub ((hYi.sub (integrable_const m)).const_mul _)

end ProbabilityTheory

namespace ProbabilityTheory

/-- Jensen's inequality for `e^{-y}`: `e^{-E[Y]} ≤ E[e^{-Y}]`. -/
theorem exp_neg_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hexp : Integrable (fun ω => Real.exp (-Y ω)) μ) :
    Real.exp (-∫ ω, Y ω ∂μ) ≤ ∫ ω, Real.exp (-Y ω) ∂μ := by
  set m := ∫ ω, Y ω ∂μ
  have hpt : ∀ ω, Real.exp (-m) * (1 - (Y ω - m)) ≤ Real.exp (-Y ω) := by
    intro ω
    have h := Real.add_one_le_exp (-(Y ω - m))
    have e : Real.exp (-Y ω) = Real.exp (-m) * Real.exp (-(Y ω - m)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hint : Integrable (fun ω => Real.exp (-m) * (1 - (Y ω - m))) μ :=
    ((integrable_const 1).sub (hY.sub (integrable_const m))).const_mul _
  calc Real.exp (-m) = ∫ ω, Real.exp (-m) * (1 - (Y ω - m)) ∂μ := by
        have h1 : Integrable (fun ω => Y ω - m) μ := hY.sub (integrable_const m)
        rw [integral_const_mul, integral_sub (integrable_const 1) h1,
          integral_sub hY (integrable_const m)]
        simp [m]
    _ ≤ ∫ ω, Real.exp (-Y ω) ∂μ := integral_mono hint hexp hpt

end ProbabilityTheory
