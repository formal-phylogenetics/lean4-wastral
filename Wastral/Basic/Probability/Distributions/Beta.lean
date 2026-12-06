module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Wastral.Basic.Probability.ConcentratedIcc

/-!
# The beta integral, and the mean and the variance of the beta distribution

For shape parameters `a, b > 0`, `B(a, b) = ∫_0^1 x^{a-1} (1 - x)^{b-1} dx`, and the beta
distribution `betaMeasure a b` lives on `[0, 1]`, has mean `a / (a + b)` and variance
`a b / ((a + b)² (a + b + 1))`.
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

/-- The density of the beta distribution is nonnegative. -/
theorem betaPDFReal_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

/-- An integral against the beta distribution is the integral against its density. -/
theorem integral_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂betaMeasure a b = ∫ x, betaPDFReal a b x * g x := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg ha hb x), smul_eq_mul]

/-- The density of the beta distribution integrates to `1`. -/
theorem integral_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, betaPDFReal a b x = 1 := by
  have h := lintegral_betaPDF_eq_one ha hb
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (betaPDFReal_nonneg ha hb))
    (measurable_betaPDFReal a b).aestronglyMeasurable]
  simp only [betaPDF] at h
  rw [h, ENNReal.toReal_one]

/-- The beta function as an integral: `∫_0^1 x^{a-1} (1 - x)^{b-1} dx = B(a, b)` for `a, b > 0`. -/
theorem intervalIntegral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) = beta a b := by
  have h := integral_betaPDFReal ha hb
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := betaPDFReal a b)
    (s := Set.Ioo 0 1) fun x hx => by
      unfold betaPDFReal
      split_ifs with h'
      · exact absurd h' hx
      · rfl, setIntegral_congr_fun measurableSet_Ioo
      (g := fun x => (beta a b)⁻¹ * (x ^ (a - 1) * (1 - x) ^ (b - 1))) fun x hx => by
        unfold betaPDFReal
        split_ifs with h'
        · ring
        · exact absurd hx h', integral_const_mul] at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hB := (beta_pos ha hb).ne'
  field_simp at h
  exact h

/-- `B(a + 1, b) = a / (a + b) · B(a, b)`. -/
theorem beta_add_one_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta (a + 1) b = a / (a + b) * beta a b := by
  unfold beta
  have hab : 0 < a + b := by linarith
  rw [Real.Gamma_add_one ha.ne', show a + 1 + b = (a + b) + 1 by ring,
    Real.Gamma_add_one hab.ne']
  have hG : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
  field_simp

/-- `x` times the density of `Beta(a, b)` is `a / (a + b)` times the density of
`Beta(a + 1, b)`. -/
theorem betaPDFReal_mul_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    betaPDFReal a b x * x = a / (a + b) * betaPDFReal (a + 1) b x := by
  unfold betaPDFReal
  split_ifs with h
  · rw [beta_add_one_left ha hb, add_sub_cancel_right, Real.rpow_sub_one h.1.ne']
    have hB := (beta_pos ha hb).ne'
    have hab : a + b ≠ 0 := by linarith
    have hx := h.1.ne'
    field_simp
  · simp

/-- The mean of the beta distribution: `∫ x d Beta(a, b) = a / (a + b)`. -/
theorem integral_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ∂betaMeasure a b = a / (a + b) := by
  rw [integral_betaMeasure ha hb (fun x => x)]
  simp_rw [betaPDFReal_mul_self ha hb]
  rw [integral_const_mul, integral_betaPDFReal (by linarith) hb, mul_one]

/-- The variance of the beta distribution: `a b / ((a + b)² (a + b + 1))`. -/
theorem variance_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    variance id (betaMeasure a b) = a * b / ((a + b) ^ 2 * (a + b + 1)) := by
  have := isProbabilityMeasureBeta ha hb
  have h2 : ∫ x, x ^ 2 ∂betaMeasure a b = a / (a + b) * ((a + 1) / (a + 1 + b)) := by
    rw [integral_betaMeasure ha hb (fun x => x ^ 2)]
    have h : ∀ x, betaPDFReal a b x * x ^ 2 =
        a / (a + b) * (betaPDFReal (a + 1) b x * x) := by
      intro x
      calc betaPDFReal a b x * x ^ 2 = betaPDFReal a b x * x * x := by ring
        _ = a / (a + b) * betaPDFReal (a + 1) b x * x := by rw [betaPDFReal_mul_self ha hb]
        _ = a / (a + b) * (betaPDFReal (a + 1) b x * x) := by ring
    simp_rw [h, betaPDFReal_mul_self (a := a + 1) (by linarith) hb]
    rw [integral_const_mul, integral_const_mul, integral_betaPDFReal (by linarith) hb, mul_one]
  rw [variance_eq_sub (memLp_id_of_measure_compl_Icc_eq_zero betaMeasure_compl_Icc 2)]
  simp only [Pi.pow_apply, id]
  rw [h2, integral_id_betaMeasure ha hb]
  have hab : a + b ≠ 0 := by linarith
  have hab1 : a + b + 1 ≠ 0 := by linarith
  have hab1' : a + 1 + b ≠ 0 := by linarith
  field_simp
  ring

end ProbabilityTheory
