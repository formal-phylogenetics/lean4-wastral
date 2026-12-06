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

end ProbabilityTheory
