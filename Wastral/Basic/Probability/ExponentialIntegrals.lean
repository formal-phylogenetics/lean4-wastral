module

public import Wastral.Basic.Probability.Distributions.Exponential
public import Wastral.Basic.MeasureTheory.Integral.PiFinThree

/-!
# Mixtures of exponential laws, and integrals of exponentials

* `expMeasure_one_eq_mix`: the exponential law of rate `1` is the mixture, with weights `1/3` and
  `2/3`, of the exponential law of rate `3` and of the law of the sum of independent exponential
  times of rates `1` and `3`. In the coalescent, it says that among three lineages the time until a
  given pair coalesces is exponential of rate `1`: the next coalescence comes after an exponential
  time of rate `3` and is that of the given pair with probability `1/3`; otherwise the pair
  coalesces after a further exponential time of rate `1`.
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

/-- Two independent exponential times are almost surely nonnegative. -/
theorem ae_nonneg_prod_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ p ∂(expMeasure r).prod (expMeasure s), 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  rw [ae_iff]
  refine measure_mono_null (t := (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) ?_ ?_
  · intro p hp
    simp only [mem_ofPred_eq, not_and_or, not_le] at hp
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, hp⟩
  · refine measure_union_null ?_ ?_ <;> rw [Measure.prod_prod] <;> simp [expMeasure_Iio_zero]

/-- An exponential time is at least `a ≤ 0` almost surely. -/
theorem expMeasure_real_Ici_of_nonpos {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : a ≤ 0) :
    (expMeasure r).real (Ici a) = 1 := by
  have := isProbabilityMeasure_expMeasure hr
  have : Ici a =ᵐ[expMeasure r] (univ : Set ℝ) := by
    refine ae_eq_univ.2 (measure_mono_null (t := Iio 0) ?_ (expMeasure_Iio_zero r))
    intro x hx
    simp only [mem_compl_iff, mem_Ici, not_le] at hx
    exact lt_of_lt_of_le hx ha
  rw [measureReal_def, measure_congr this, measure_univ, ENNReal.toReal_one]

/-- **Among three lineages, a given pair coalesces after an exponential time of rate `1`.** The
exponential law of rate `1` is the mixture, with weights `1/3` and `2/3`, of the exponential law of
rate `3` and of the law of the sum of independent exponential times of rates `1` and `3`. -/
theorem expMeasure_one_eq_mix :
    expMeasure 1 = (1 / 3 : ℝ≥0∞) • expMeasure 3 +
      (2 / 3 : ℝ≥0∞) • ((expMeasure 1).prod (expMeasure 3)).map (fun p => p.1 + p.2) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, Measure.map_apply hmeas measurableSet_Ici, smul_eq_mul, smul_eq_mul]
  have h1 : (1 / 3 : ℝ≥0∞) * expMeasure 3 (Ici a) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have h2 : (2 / 3 : ℝ≥0∞) * ((expMeasure 1).prod (expMeasure 3))
      ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici a) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.div_lt_top (by simp) (by simp)).ne (measure_ne_top _ _)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨h1, h2⟩)]
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, ← measureReal_def]
  have hsum : ((expMeasure 1).prod (expMeasure 3)).real ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici a) =
      ((expMeasure 1).prod (expMeasure 3)).real ({p : ℝ × ℝ | a ≤ p.1} ∪
        {p | p.1 < a ∧ a ≤ p.1 + p.2}) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_nonneg_prod_expMeasure (r := 1) (s := 3) one_pos (by norm_num)] with p hp
    simp only [mem_preimage, mem_Ici, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h1 : a ≤ p.1
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.1 h1, h⟩
    · rintro (h | ⟨-, h⟩)
      · linarith [hp.2]
      · exact h
  by_cases ha : a ≤ 0
  · rw [expMeasure_real_Ici_of_nonpos one_pos ha, expMeasure_real_Ici_of_nonpos (by norm_num) ha]
    have : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici a =ᵐ[(expMeasure 1).prod (expMeasure 3)]
        (univ : Set (ℝ × ℝ)) := by
      filter_upwards [ae_nonneg_prod_expMeasure (r := 1) (s := 3) one_pos (by norm_num)] with p hp
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      linarith [hp.1, hp.2]
    rw [measureReal_def, measure_congr this, measure_univ]
    norm_num
  · have ha' : 0 ≤ a := (not_le.1 ha).le
    have hT : MeasurableSet {p : ℝ × ℝ | p.1 < a ∧ a ≤ p.1 + p.2} :=
      (measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_le measurable_const hmeas)
    have hdisj : Disjoint {p : ℝ × ℝ | a ≤ p.1} {p | p.1 < a ∧ a ≤ p.1 + p.2} := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact absurd hp (not_le.2 hq.1)
    rw [hsum, measureReal_union hdisj hT,
      expMeasure_prod_real_lt_le_add one_pos (by norm_num) (by norm_num) ha',
      expMeasure_real_Ici one_pos ha', expMeasure_real_Ici (by norm_num) ha']
    · have : {p : ℝ × ℝ | a ≤ p.1} = Ici a ×ˢ univ := by ext p; simp
      rw [this, measureReal_prod_prod, expMeasure_real_Ici one_pos ha', probReal_univ]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      ring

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

/-- **Memorylessness of the exponential law**: for `t ≥ 0`,
`E[1{t ≤ E} φ(E)] = e^{-rt} E[φ(t + E)]`. -/
theorem integral_expMeasure_ite_le {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ → ℝ) :
    ∫ x, (if t ≤ x then φ x else 0) ∂expMeasure r =
      exp (-(r * t)) * ∫ z, φ (t + z) ∂expMeasure r := by
  rw [integral_expMeasure hr, integral_expMeasure hr, ← integral_const_mul]
  have h1 : ∫ x in Ioi 0, r * exp (-(r * x)) * (if t ≤ x then φ x else 0) =
      ∫ x in Ici t, r * exp (-(r * x)) * φ x := by
    have : (fun x => r * exp (-(r * x)) * (if t ≤ x then φ x else 0)) =
        (Ici t).indicator (fun x => r * exp (-(r * x)) * φ x) := by
      funext x
      by_cases hx : t ≤ x <;> simp [hx, Set.indicator]
    rw [this, setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_set ?_
    rcases ht.lt_or_eq with ht | ht
    · rw [Set.inter_eq_right.2 (Set.Ici_subset_Ioi.2 ht)]
    · subst ht
      rw [Set.inter_eq_left.2 Set.Ioi_subset_Ici_self]
      exact Ioi_ae_eq_Ici
  rw [h1, setIntegral_Ici_eq_add, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [show -(r * (t + z)) = -(r * t) + -(r * z) by ring, exp_add]
  ring

/-- The exponential law has no atoms. -/
theorem ae_ne_expMeasure (r t : ℝ) : ∀ᵐ x ∂expMeasure r, x ≠ t := by
  rw [expMeasure_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (compl_mem_ae_iff.2 (Real.volume_singleton (a := t)))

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

theorem integrable_exp_neg_mul_expMeasure {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    Integrable (fun x => exp (-(c * x))) (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_expMeasure r] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hc hx

/-- `E[1{E ≥ f} e^{-cE}] = e^{-(r + c) f} r / (r + c)` for `E` exponential of rate `r`. -/
theorem integral_expMeasure_ite_le_exp {r c f : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    ∫ a, (if f ≤ a then exp (-(c * a)) else 0) ∂expMeasure r =
      exp (-((r + c) * f)) * (r / (r + c)) := by
  rw [integral_expMeasure_ite_le hr hf]
  have : ∀ z, exp (-(c * (f + z))) = exp (-(c * f)) * exp (-(c * z)) := fun z => by
    rw [← exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_exp_neg_mul_expMeasure hr (by linarith),
    show -((r + c) * f) = -(r * f) + -(c * f) by ring, exp_add]
  ring

/-- `E[1{E < f} e^{-cE}] = r / (r + c) (1 - e^{-(r + c) f})` for `E` exponential of rate `r`. -/
theorem integral_expMeasure_ite_lt_exp {r c f : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    ∫ a, (if a < f then exp (-(c * a)) else 0) ∂expMeasure r =
      r / (r + c) * (1 - exp (-((r + c) * f))) := by
  have := isProbabilityMeasure_expMeasure hr
  have h : ∀ a, (if a < f then exp (-(c * a)) else 0) =
      exp (-(c * a)) - (if f ≤ a then exp (-(c * a)) else 0) := by
    intro a
    by_cases ha : a < f
    · simp [ha, not_le.2 ha]
    · simp [ha, not_lt.1 ha]
  simp_rw [h]
  have hi := integrable_exp_neg_mul_expMeasure hr hc
  rw [integral_sub hi (Integrable.of_bound (Measurable.ite measurableSet_Ici (by fun_prop)
      measurable_const).aestronglyMeasurable 1 ?_),
    integral_exp_neg_mul_expMeasure hr (by linarith), integral_expMeasure_ite_le_exp hr hc hf]
  · ring
  · filter_upwards [ae_nonneg_expMeasure r] with x hx
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hc hx
    · simp

end ProbabilityTheory
