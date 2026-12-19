module

public import Phylogenetics.ForMathlib.Probability.Distributions.Exponential
public import Wastral.Basic.MeasureTheory.Integral.PiFinThree

/-!
# Mixtures of exponential laws, and integrals of exponentials

* `expMeasure_one_eq_mix`: the exponential law of rate `1` is the mixture, with weights `1/3` and
  `2/3`, of the exponential law of rate `3` and of the law of the sum of independent exponential
  times of rates `1` and `3` (the thinning `ProbabilityTheory.expMeasure_eq_mix` of
  lean4-phylogenetics at the rates `1` and `3`). In the coalescent, it says that among three
  lineages the time until a given pair coalesces is exponential of rate `1`: the next coalescence
  comes after an exponential time of rate `3` and is that of the given pair with probability
  `1/3`; otherwise the pair coalesces after a further exponential time of rate `1`.
* Integrals of `e^{-cx}` over half-lines and intervals.
-/

@[expose] public noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace MeasureTheory

/-- Translation of an integral over a half-line: `∫_{(a, ∞)} φ = ∫_{(0, ∞)} φ(a + ·)`. -/
theorem setIntegral_Ioi_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (φ : ℝ → E) : ∫ x in Ioi a, φ x = ∫ z in Ioi 0, φ (a + z) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding φ (Ioi a)
  rw [Set.preimage_const_add_Ioi, sub_self] at h
  exact h.symm

/-- Translation of an integral over a closed half-line: `∫_{[a, ∞)} φ = ∫_{[0, ∞)} φ(a + ·)`. -/
theorem setIntegral_Ici_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (φ : ℝ → E) : ∫ x in Ici a, φ x = ∫ z in Ici 0, φ (a + z) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding φ (Ici a)
  rw [Set.preimage_const_add_Ici, sub_self] at h
  exact h.symm

end MeasureTheory

namespace ProbabilityTheory

/-- **Among three lineages, a given pair coalesces after an exponential time of rate `1`.** The
exponential law of rate `1` is the mixture, with weights `1/3` and `2/3`, of the exponential law of
rate `3` and of the law of the sum of independent exponential times of rates `1` and `3`. -/
theorem expMeasure_one_eq_mix :
    expMeasure 1 = (1 / 3 : ℝ≥0∞) • expMeasure 3 +
      (2 / 3 : ℝ≥0∞) • ((expMeasure 1).prod (expMeasure 3)).map (fun p => p.1 + p.2) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have hswap : ((expMeasure 3).prod (expMeasure 1)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      ((expMeasure 1).prod (expMeasure 3)).map (fun p : ℝ × ℝ => p.1 + p.2) := by
    have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
    rw [← Measure.prod_swap, Measure.map_map hm measurable_swap]
    congr 1
    funext p
    exact add_comm _ _
  have h1 : ENNReal.ofReal (1 / 3) = 1 / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (1 - 1 / 3) = 2 / 3 := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  refine (expMeasure_eq_mix one_pos (by norm_num : (1 : ℝ) < 3)).trans ?_
  rw [hswap, h1, h2]

/-- **Among three lineages, a given pair coalesces after an exponential time of rate `1`**, for
expectations: for a bounded measurable `φ`,
`E[φ(E₁)] = E[(1/3) φ(E₃) + (2/3) φ(E₃ + E₁')]` with `E₃` of rate `3` and `E₁'` of rate `1`
independent. -/
theorem integral_expMeasure_one_eq_mix {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) :
    ∫ x, φ x ∂expMeasure 1 =
      ∫ d, ∫ e, (1 / 3 * φ e + 2 / 3 * φ (e + d)) ∂expMeasure 3 ∂expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable φ μ := fun μ _ =>
    integrable_of_measurable_of_abs_le hφ hC
  -- the right-hand side
  have hR : ∫ d, ∫ e, (1 / 3 * φ e + 2 / 3 * φ (e + d)) ∂expMeasure 3 ∂expMeasure 1 =
      1 / 3 * ∫ e, φ e ∂expMeasure 3 + 2 / 3 * ∫ d, ∫ e, φ (e + d) ∂expMeasure 3 ∂expMeasure 1 := by
    have hin : ∀ d, ∫ e, (1 / 3 * φ e + 2 / 3 * φ (e + d)) ∂expMeasure 3 =
        1 / 3 * ∫ e, φ e ∂expMeasure 3 + 2 / 3 * ∫ e, φ (e + d) ∂expMeasure 3 := by
      intro d
      have h2 : Integrable (fun e => φ (e + d)) (expMeasure 3) :=
        integrable_of_measurable_of_abs_le (hφ.comp (measurable_id.add_const d)) (fun e => hC _)
      rw [integral_add ((hint _).const_mul _) (h2.const_mul _), integral_const_mul,
        integral_const_mul]
    simp_rw [hin]
    rw [integral_add (integrable_const _) ((integrable_integral_of_abs_le
      (F := fun p : ℝ × ℝ => φ (p.2 + p.1)) (hφ.comp (measurable_snd.add measurable_fst))
      (fun p => hC _)).const_mul _), integral_const, integral_const_mul]
    simp
  rw [hR]
  conv_lhs => rw [expMeasure_one_eq_mix]
  rw [integral_add_measure ((hint _).smul_measure (by simp))
    ((hint _).smul_measure (ENNReal.div_lt_top (by simp) (by simp)).ne),
    integral_smul_measure, integral_smul_measure, integral_map hmeas.aemeasurable
      hφ.aestronglyMeasurable,
    integral_prod_of_abs_le (F := fun p : ℝ × ℝ => φ (p.1 + p.2)) (hφ.comp hmeas) (fun p => hC _)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, add_comm]

/-- The exponential law has no atoms. -/
@[deprecated "use `MeasureTheory.Measure.ae_ne`" (since := "2026-12-14")]
theorem ae_ne_expMeasure (r t : ℝ) : ∀ᵐ x ∂expMeasure r, x ≠ t :=
  (expMeasure r).ae_ne t

/-- `x ↦ e^{-cx + k} F(x)` is integrable on `(0, ∞)` for `c > 0` and a bounded measurable `F`. -/
theorem integrableOn_Ioi_exp_mul_of_abs_le {c : ℝ} (hc : 0 < c) (k : ℝ) {F : ℝ → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    IntegrableOn (fun x => exp (-(c * x) + k) * F x) (Ioi 0) := by
  have h : IntegrableOn (fun x => exp k * exp (-c * x)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc).const_mul _
  have h' : IntegrableOn (fun x => exp (-(c * x) + k)) (Ioi 0) := by
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only
    rw [← exp_add]
    ring_nf
  exact h'.mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hM x)

/-- `∫₀^∞ e^{-cx + k} F(x) dx = (e^k / c) E[F(E)]` for `E` exponential of rate `c > 0`. -/
theorem setIntegral_exp_mul_eq_integral_expMeasure {c : ℝ} (hc : 0 < c) (k : ℝ) (F : ℝ → ℝ) :
    ∫ x in Ioi 0, exp (-(c * x) + k) * F x = exp k / c * ∫ x, F x ∂expMeasure c := by
  rw [integral_expMeasure hc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [exp_add]
  field_simp

end ProbabilityTheory
