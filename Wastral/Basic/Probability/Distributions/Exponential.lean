module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exponential distribution: tails and expectations as integrals against the density

For a rate `r > 0`, the exponential law `expMeasure r` lives on `[0, ∞)`, gives the intervals
`(-∞, x]` and `(-∞, x)` the mass `1 - e^{-rx}` and the intervals `[x, ∞)` and `(x, ∞)` the mass
`e^{-rx}` (`x ≥ 0`), and integrates a function `g` as `∫₀^∞ g(x) r e^{-rx} dx`; in particular
`E[e^{-cE}] = r / (r + c)`. For independent exponential times `E`, `E'` of rates `r ≠ s`,
`P(E < y ≤ E + E') = r / (r - s) (e^{-sy} - e^{-ry})`.
-/

@[expose] public section

open MeasureTheory Real Set

open scoped ENNReal

namespace ProbabilityTheory

variable {r : ℝ}

/-- The exponential law is Lebesgue measure with the density `exponentialPDF r`. -/
theorem expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

/-- The exponential law has no atoms. -/
instance instNullSingletonClassExpMeasure (r : ℝ) : NullSingletonClass (expMeasure r) := by
  rw [expMeasure_eq_withDensity]
  infer_instance

/-- The exponential law gives no mass to the negative reals. -/
theorem expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun x hx => exponentialPDF_of_neg hx

/-- An exponential time is nonnegative almost surely. -/
theorem ae_nonneg_expMeasure (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  convert expMeasure_Iio_zero r using 2
  ext x
  simp

/-- An exponential time is positive almost surely. -/
theorem ae_pos_expMeasure (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 < x := by
  have h0 : ∀ᵐ x ∂expMeasure r, x ∈ ({0} : Set ℝ)ᶜ :=
    compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [ae_nonneg_expMeasure r, h0] with x hx h0
  exact lt_of_le_of_ne hx (Ne.symm h0)

/-- `P(E ≤ x) = 1 - e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Iic (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Iic x) = 1 - exp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hx]

/-- `P(E < x) = 1 - e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Iio (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Iio x) = 1 - exp (-(r * x)) := by
  rw [measureReal_def, measure_congr Iio_ae_eq_Iic, ← measureReal_def, expMeasure_real_Iic hr hx]

/-- `P(E > x) = e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Ioi (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Ioi x) = exp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, expMeasure_real_Iic hr hx]
  ring

/-- `P(E ≥ x) = e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Ici (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Ici x) = exp (-(r * x)) := by
  rw [measureReal_def, measure_congr Ioi_ae_eq_Ici.symm, ← measureReal_def,
    expMeasure_real_Ioi hr hx]

/-- The density of the exponential law is measurable. -/
theorem measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

/-- The lower integral against the exponential law of rate `r` is the integral against its density
`r e^{-rx}` on `(0, ∞)`. -/
theorem lintegral_expMeasure (r : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂expMeasure r = ∫⁻ x in Ioi 0, ENNReal.ofReal (r * exp (-(r * x))) * g x := by
  rw [expMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_exponentialPDF r)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 ≤ x
  · simp [indicator, hx, exponentialPDF_of_nonneg hx]
  · simp [indicator, hx, exponentialPDF_of_neg (not_le.1 hx)]

/-- The integral against the exponential law of rate `r > 0` is the integral against its density
`r e^{-rx}` on `(0, ∞)`: `E[g(E)] = ∫₀^∞ r e^{-rx} g(x) dx`. -/
theorem integral_expMeasure (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ x, g x ∂expMeasure r = ∫ x in Ioi 0, r * exp (-(r * x)) * g x := by
  rw [expMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDF r)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : 0 ≤ x
  · simp [indicator, hx, exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity :
      0 ≤ r * exp (-(r * x)))]
  · simp [indicator, hx, exponentialPDF_of_neg (not_le.1 hx)]

/-- The Laplace transform of the exponential law: `E[e^{-cE}] = r / (r + c)` for `r > 0` and
`r + c > 0`. -/
theorem integral_exp_neg_mul_expMeasure (hr : 0 < r) {c : ℝ} (hc : 0 < r + c) :
    ∫ x, exp (-(c * x)) ∂expMeasure r = r / (r + c) := by
  rw [integral_expMeasure hr]
  have h : ∀ x : ℝ, r * exp (-(r * x)) * exp (-(c * x)) = r * exp (-(r + c) * x) := by
    intro x
    rw [mul_assoc, ← exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, exp_zero]
  field_simp

/-- For independent exponential times `E` and `E'` of rates `r ≠ s`, the first ends before `y ≥ 0`
and the second after it: `P(E < y ≤ E + E') = r / (r - s) (e^{-sy} - e^{-ry})`. -/
theorem expMeasure_prod_real_lt_le_add {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    {y : ℝ} (hy : 0 ≤ y) :
    ((expMeasure r).prod (expMeasure s)).real {p | p.1 < y ∧ y ≤ p.1 + p.2} =
      r / (r - s) * (exp (-(s * y)) - exp (-(r * y))) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  have hT : MeasurableSet {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
  have hsec : ∀ x, expMeasure s (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2}) =
      (Iio y).indicator (fun x => ENNReal.ofReal (exp (-(s * (y - x))))) x := by
    intro x
    by_cases hx : x < y
    · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} = Ici (y - x) := by
        ext v
        simp only [mem_preimage, mem_ofPred_eq, mem_Ici, hx, true_and]
        constructor <;> intro h <;> linarith
      rw [hpre, indicator_of_mem (show x ∈ Iio y from hx), ← ofReal_measureReal,
        expMeasure_real_Ici hs (by linarith)]
    · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} = ∅ := by
        ext v
        simp [hx]
      rw [hpre, measure_empty, indicator_of_notMem (show x ∉ Iio y from hx)]
  rw [measureReal_def, Measure.prod_apply hT]
  simp_rw [hsec]
  rw [lintegral_expMeasure]
  have hind : ∀ x, ENNReal.ofReal (r * exp (-(r * x))) *
      (Iio y).indicator (fun x => ENNReal.ofReal (exp (-(s * (y - x))))) x =
      (Iio y).indicator (fun x => ENNReal.ofReal (r * exp (-(s * y)) * exp ((s - r) * x))) x := by
    intro x
    by_cases hx : x < y
    · rw [indicator_of_mem (show x ∈ Iio y from hx), indicator_of_mem (show x ∈ Iio y from hx),
        ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add, mul_assoc, ← exp_add]
      congr 3
      ring
    · rw [indicator_of_notMem (show x ∉ Iio y from hx),
        indicator_of_notMem (show x ∉ Iio y from hx), mul_zero]
  simp_rw [hind]
  rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ => by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy,
      intervalIntegral.integral_const_mul]
    have hc : s - r ≠ 0 := sub_ne_zero.2 (Ne.symm hrs)
    rw [intervalIntegral.integral_comp_mul_left (fun x => exp x) hc, integral_exp, mul_zero,
      exp_zero, smul_eq_mul]
    rw [show -(r * y) = -(s * y) + (s - r) * y by ring, exp_add]
    field_simp
    ring
  · exact (continuous_const.mul (continuous_const.mul continuous_id).rexp).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall fun x => by positivity

end ProbabilityTheory
