module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation

/-!
# The mean from the derivative of the Laplace transform at `0`

For a random variable `C ≥ 0` and a weight `0 ≤ D ≤ 1`, if `Φ(t) = E[e^{-tC} D]` for `t ≥ 0` and
`Φ` is differentiable at `0`, then `C D` is integrable and `E[C D] = -Φ'(0)`: the difference
quotients `(1 - e^{-tC})/t D` tend to `C D` and are dominated by it (Fatou's lemma gives the
integrability, dominated convergence the value).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Real

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The mean from the derivative of the Laplace transform at `0`.** -/
theorem integral_mul_eq_neg_deriv {C D : Ω → ℝ} (hCm : AEStronglyMeasurable C μ)
    (hDm : AEStronglyMeasurable D μ) (hC : ∀ᵐ ω ∂μ, 0 ≤ C ω) (hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω)
    (hD1 : ∀ᵐ ω ∂μ, D ω ≤ 1) {Φ : ℝ → ℝ} {Φ' : ℝ}
    (hΦ : ∀ t, 0 ≤ t → ∫ ω, exp (-(t * C ω)) * D ω ∂μ = Φ t) (hd : HasDerivAt Φ Φ' 0) :
    Integrable (fun ω => C ω * D ω) μ ∧ ∫ ω, C ω * D ω ∂μ = -Φ' := by
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht
  have htpos : ∀ n, 0 < t n := fun n => by simp only [ht]; positivity
  set g : ℕ → Ω → ℝ := fun n ω => (1 - exp (-(t n * C ω))) / t n * D ω with hg
  have hexpm : ∀ s : ℝ, AEStronglyMeasurable (fun ω => exp (-(s * C ω)) * D ω) μ := fun s =>
    ((Real.continuous_exp.comp_aestronglyMeasurable (hCm.const_mul s).neg)).mul hDm
  have hexpi : ∀ s : ℝ, 0 ≤ s → Integrable (fun ω => exp (-(s * C ω)) * D ω) μ := by
    intro s hs
    refine Integrable.of_bound (hexpm s) 1 ?_
    filter_upwards [hC, hD0, hD1] with ω h1 h2 h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg h2]
    have : exp (-(s * C ω)) ≤ 1 := by rw [exp_le_one_iff, neg_nonpos]; positivity
    nlinarith
  have hDi : Integrable D μ := by
    refine Integrable.of_bound hDm 1 ?_
    filter_upwards [hD0, hD1] with ω h2 h3
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h3
  have hgm : ∀ n, AEStronglyMeasurable (g n) μ := by
    intro n
    have hc : Continuous fun p : ℝ × ℝ => (1 - exp (-(t n * p.1))) / t n * p.2 := by fun_prop
    exact hc.comp_aestronglyMeasurable (hCm.prodMk hDm)
  -- the integrals of the difference quotients
  have hgint : ∀ n, ∫ ω, g n ω ∂μ = (Φ 0 - Φ (t n)) / t n := by
    intro n
    have : (fun ω => g n ω) = fun ω => (t n)⁻¹ * (D ω - exp (-(t n * C ω)) * D ω) := by
      funext ω
      simp only [hg]
      field_simp
    rw [this, integral_const_mul, integral_sub hDi (hexpi _ (htpos n).le), hΦ _ (htpos n).le,
      ← hΦ 0 le_rfl]
    simp only [zero_mul, neg_zero, exp_zero, one_mul]
    field_simp
  -- the bounds and the limits
  have hgnn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ g n ω ∧ g n ω ≤ C ω * D ω := by
    intro n
    filter_upwards [hC, hD0] with ω h1 h2
    have he1 : exp (-(t n * C ω)) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]; exact mul_nonneg (htpos n).le h1
    have he2 : 1 - t n * C ω ≤ exp (-(t n * C ω)) := by
      have := add_one_le_exp (-(t n * C ω)); linarith
    constructor
    · exact mul_nonneg (div_nonneg (by linarith) (htpos n).le) h2
    · refine mul_le_mul_of_nonneg_right ?_ h2
      rw [div_le_iff₀ (htpos n)]
      linarith
  have httend : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (htpos n).ne'⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimΦ : Tendsto (fun n => ∫ ω, g n ω ∂μ) atTop (𝓝 (-Φ')) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hd).comp httend
    simp_rw [hgint]
    refine (this.neg).congr fun n => ?_
    simp only [Function.comp_apply, slope_def_field, sub_zero]
    ring
  have hlimpt : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 (C ω * D ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hdexp : HasDerivAt (fun s => exp (-(s * C ω))) (-C ω) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (C ω)).neg.exp
      simpa using this
    have := ((hasDerivAt_iff_tendsto_slope.1 hdexp).comp httend).neg.mul_const (D ω)
    rw [neg_neg] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, slope_def_field, sub_zero, zero_mul, neg_zero, exp_zero, hg]
    ring
  -- Fatou: the product is integrable
  have hint : Integrable (fun ω => C ω * D ω) μ := by
    refine ⟨hCm.mul hDm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by filter_upwards [hC, hD0] with ω h1 h2; positivity)]
    have hfat := lintegral_liminf_le' (μ := μ) (u := atTop)
      (f := fun n ω => ENNReal.ofReal (g n ω)) fun n => (hgm n).aemeasurable.ennreal_ofReal
    have hlim : ∀ᵐ ω ∂μ, liminf (fun n => ENNReal.ofReal (g n ω)) atTop =
        ENNReal.ofReal (C ω * D ω) := by
      filter_upwards [hlimpt] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq
    rw [lintegral_congr_ae hlim] at hfat
    have hrhs : liminf (fun n => ∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ) atTop = ENNReal.ofReal (-Φ') := by
      have : (fun n => ∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ) =
          fun n => ENNReal.ofReal (∫ ω, g n ω ∂μ) := by
        funext n
        rw [ofReal_integral_eq_lintegral_ofReal]
        · refine Integrable.of_bound (hgm n) (1 / t n) ?_
          filter_upwards [hC, hD0, hD1] with ω h1 h2 h3
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by
            have : exp (-(t n * C ω)) ≤ 1 := by
              rw [exp_le_one_iff, neg_nonpos]; exact mul_nonneg (htpos n).le h1
            linarith) (htpos n).le) h2)]
          have : 1 - exp (-(t n * C ω)) ≤ 1 := by linarith [exp_pos (-(t n * C ω))]
          calc (1 - exp (-(t n * C ω))) / t n * D ω ≤ 1 / t n * 1 := by
                gcongr
              _ = 1 / t n := mul_one _
        · exact (hgnn n).mono fun ω h => h.1
      rw [this]
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hlimΦ).liminf_eq
    rw [hrhs] at hfat
    exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  -- dominated convergence
  have hdct := tendsto_integral_of_dominated_convergence (μ := μ) (fun ω => C ω * D ω) hgm hint
    (fun n => (hgnn n).mono fun ω h => by
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2) hlimpt
  exact tendsto_nhds_unique hdct hlimΦ

end ProbabilityTheory
