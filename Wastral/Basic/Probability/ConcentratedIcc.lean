module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measures on the real line with no mass outside a closed interval

A finite measure `μ` on `ℝ` with `μ (Icc a b)ᶜ = 0` integrates every continuous function and has
moments of every order. For a probability measure, the integral of a quadratic polynomial is given
by the first two moments, and the second moment is the square of the mean plus the variance.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {μ : Measure ℝ} {a b : ℝ}

/-- A measure with no mass outside `[a, b]` is concentrated on `[a, b]`. -/
theorem ae_mem_Icc_of_measure_compl_Icc_eq_zero (hμ : μ (Set.Icc a b)ᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
  rw [ae_iff]
  exact hμ

/-- A continuous function is integrable for a finite measure with no mass outside `[a, b]`. -/
theorem Continuous.integrable_of_measure_compl_Icc_eq_zero [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc a b)ᶜ = 0) {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) : Integrable g μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_of_measure_compl_Icc_eq_zero hμ)]
  exact hg.integrableOn_Icc

/-- The identity is in every `L^p` for a finite measure with no mass outside `[a, b]`. -/
theorem memLp_id_of_measure_compl_Icc_eq_zero [IsFiniteMeasure μ] (hμ : μ (Set.Icc a b)ᶜ = 0)
    (p : ℝ≥0∞) : MemLp id p μ := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [ae_mem_Icc_of_measure_compl_Icc_eq_zero hμ] with x hx
  rw [id, Real.norm_eq_abs]
  exact abs_le_max_abs_abs hx.1 hx.2

/-- The integral of a quadratic polynomial for a probability measure with no mass outside
`[a, b]`: `∫ (c₂ x² + c₁ x + c₀) dμ = c₂ ∫ x² dμ + c₁ ∫ x dμ + c₀`. -/
theorem integral_quadratic_of_measure_compl_Icc_eq_zero [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc a b)ᶜ = 0) (c₂ c₁ c₀ : ℝ) :
    ∫ x, (c₂ * x ^ 2 + c₁ * x + c₀) ∂μ = c₂ * ∫ x, x ^ 2 ∂μ + c₁ * ∫ x, x ∂μ + c₀ := by
  have h2 : Integrable (fun x : ℝ => c₂ * x ^ 2) μ :=
    Continuous.integrable_of_measure_compl_Icc_eq_zero hμ (by fun_prop)
  have h1 : Integrable (fun x : ℝ => c₁ * x) μ :=
    Continuous.integrable_of_measure_compl_Icc_eq_zero hμ (by fun_prop)
  have h21 : Integrable (fun x : ℝ => c₂ * x ^ 2 + c₁ * x) μ := h2.add h1
  rw [integral_add h21 (integrable_const c₀), integral_add h2 h1, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]

end MeasureTheory

namespace ProbabilityTheory

variable {μ : Measure ℝ} {a b : ℝ}

/-- The second moment of a probability measure with no mass outside `[a, b]` is the square of its
mean plus its variance. -/
theorem integral_sq_eq_sq_integral_add_variance [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc a b)ᶜ = 0) :
    ∫ x, x ^ 2 ∂μ = (∫ x, x ∂μ) ^ 2 + variance id μ := by
  rw [variance_eq_sub (memLp_id_of_measure_compl_Icc_eq_zero hμ 2)]
  simp

end ProbabilityTheory
