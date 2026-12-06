module

public import Wastral.Basic.Probability.ExponentialIntegrals

/-!
# Memorylessness and thinning of exponential laws, for lower integrals

* `expMeasure_restrict_Ici`, `lintegral_indicator_Ici_expMeasure`: memorylessness. On `[x, ∞)`,
  `x ≥ 0`, the exponential law of rate `r > 0` is `e^{-rx}` times its translate by `x`.
* `expMeasure_eq_mix`, `lintegral_expMeasure_eq_mix`: for rates `0 < a < r`, the exponential law of
  rate `a` is the mixture, with weights `a / r` and `1 - a / r`, of the exponential law of rate `r`
  and of the law of the sum of independent exponential times of rates `r` and `a`. In the
  coalescent: when `C(j, 2)` of the `C(i, 2)` pairs of `i` lineages are marked, the next
  coalescence comes after an exponential time of rate `r = C(i, 2)` and merges a marked pair with
  probability `a / r`, `a = C(j, 2)`; otherwise the time until a marked pair merges starts again.
-/

@[expose] public noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

/-- **Memorylessness of the exponential law**: on `[x, ∞)`, `x ≥ 0`, the exponential law of rate
`r > 0` is `e^{-rx}` times its translate by `x`. -/
theorem expMeasure_restrict_Ici {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).restrict (Ici x) =
      ENNReal.ofReal (exp (-(r * x))) • (expMeasure r).map (x + ·) := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable fun w : ℝ => x + w := measurable_const_add x
  refine Measure.ext_of_Ici _ _ fun y => ?_
  rw [Measure.restrict_apply measurableSet_Ici, smul_apply,
    Measure.map_apply hm measurableSet_Ici, smul_eq_mul, Ici_inter_Ici]
  have hpre : (fun w : ℝ => x + w) ⁻¹' Ici y = Ici (y - x) := by
    ext w
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpre, ← ofReal_measureReal, ← ofReal_measureReal,
    expMeasure_real_Ici hr (le_max_of_le_right hx), ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  by_cases hyx : y ≤ x
  · rw [max_eq_right hyx, expMeasure_real_Ici_of_nonpos hr (by linarith), mul_one]
  · rw [max_eq_left (not_le.1 hyx).le, expMeasure_real_Ici hr (by linarith), ← exp_add]
    congr 1
    ring

/-- **Memorylessness of the exponential law**, for lower integrals:
`∫_{[x, ∞)} φ dExp(r) = e^{-rx} ∫ φ(x + ·) dExp(r)` for `x ≥ 0`. -/
theorem lintegral_indicator_Ici_expMeasure {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w, (Ici x).indicator φ w ∂expMeasure r =
      ENNReal.ofReal (exp (-(r * x))) * ∫⁻ w, φ (x + w) ∂expMeasure r := by
  rw [lintegral_indicator measurableSet_Ici, expMeasure_restrict_Ici hr hx, lintegral_smul_measure,
    lintegral_map hφ (measurable_const_add x), smul_eq_mul]

/-- **Thinning of exponential laws**: for rates `0 < a < r`, the exponential law of rate `a` is
the mixture, with weights `a / r` and `1 - a / r`, of the exponential law of rate `r` and of the
law of the sum of independent exponential times of rates `r` and `a`. -/
theorem expMeasure_eq_mix {a r : ℝ} (ha : 0 < a) (har : a < r) :
    expMeasure a = ENNReal.ofReal (a / r) • expMeasure r +
      ENNReal.ofReal (1 - a / r) • ((expMeasure r).prod (expMeasure a)).map
        (fun p => p.1 + p.2) := by
  have hr : 0 < r := ha.trans har
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hr
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  have hw1 : 0 ≤ a / r := (div_pos ha hr).le
  have hw2 : 0 ≤ 1 - a / r := by
    rw [sub_nonneg, div_le_one hr]
    exact har.le
  refine Measure.ext_of_Ici _ _ fun y => ?_
  rw [add_apply, smul_apply, smul_apply,
    Measure.map_apply hmeas measurableSet_Ici, smul_eq_mul, smul_eq_mul, ← ofReal_measureReal,
    ← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul hw1,
    ← ENNReal.ofReal_mul hw2, ← ENNReal.ofReal_add (mul_nonneg hw1 measureReal_nonneg)
      (mul_nonneg hw2 measureReal_nonneg)]
  congr 1
  have hsum : ((expMeasure r).prod (expMeasure a)).real ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici y) =
      ((expMeasure r).prod (expMeasure a)).real ({p : ℝ × ℝ | y ≤ p.1} ∪
        {p | p.1 < y ∧ y ≤ p.1 + p.2}) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_nonneg_prod_expMeasure hr ha] with p hp
    simp only [mem_preimage, mem_Ici, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h1 : y ≤ p.1
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.1 h1, h⟩
    · rintro (h | ⟨-, h⟩)
      · linarith [hp.2]
      · exact h
  by_cases hy : y ≤ 0
  · rw [expMeasure_real_Ici_of_nonpos ha hy, expMeasure_real_Ici_of_nonpos hr hy]
    have : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici y =ᵐ[(expMeasure r).prod (expMeasure a)]
        (univ : Set (ℝ × ℝ)) := by
      filter_upwards [ae_nonneg_prod_expMeasure hr ha] with p hp
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      linarith [hp.1, hp.2]
    rw [measureReal_def, measure_congr this, measure_univ, ENNReal.toReal_one]
    ring
  · have hy' : 0 ≤ y := (not_le.1 hy).le
    have hT : MeasurableSet {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} :=
      (measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_le measurable_const hmeas)
    have hdisj : Disjoint {p : ℝ × ℝ | y ≤ p.1} {p | p.1 < y ∧ y ≤ p.1 + p.2} := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact absurd hp (not_le.2 hq.1)
    have hra : r - a ≠ 0 := sub_ne_zero.2 (ne_of_gt har)
    rw [hsum, measureReal_union hdisj hT,
      expMeasure_prod_real_lt_le_add hr ha (ne_of_gt har) hy', expMeasure_real_Ici ha hy',
      expMeasure_real_Ici hr hy']
    have : {p : ℝ × ℝ | y ≤ p.1} = Ici y ×ˢ univ := by ext p; simp
    rw [this, measureReal_prod_prod, expMeasure_real_Ici hr hy', probReal_univ]
    field_simp
    ring

/-- **Thinning of exponential laws**, for lower integrals: for rates `0 < a < r`,
`∫ φ dExp(a) = (a / r) ∫ φ dExp(r) + (1 - a / r) ∫∫ φ(w + w') dExp(a)(w') dExp(r)(w)`. -/
theorem lintegral_expMeasure_eq_mix {a r : ℝ} (ha : 0 < a) (har : a < r) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂expMeasure a = ENNReal.ofReal (a / r) * ∫⁻ w, φ w ∂expMeasure r +
      ENNReal.ofReal (1 - a / r) * ∫⁻ w, ∫⁻ w', φ (w + w') ∂expMeasure a ∂expMeasure r := by
  have := isProbabilityMeasure_expMeasure ha
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  conv_lhs => rw [expMeasure_eq_mix ha har]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hφ hmeas, smul_eq_mul, smul_eq_mul,
    lintegral_prod (fun p : ℝ × ℝ => φ (p.1 + p.2)) (hφ.comp hmeas).aemeasurable]

/-- **Thinning of exponential laws**, with integer rates `0 < a ≤ r`:
`∫ φ dExp(a) = ∫ (a φ(w) + (r - a) ∫ φ(w + w') dExp(a)(w')) / r dExp(r)(w)`. -/
theorem lintegral_expMeasure_natCast_eq_mix {a r : ℕ} (ha : 0 < a) (har : a ≤ r)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂expMeasure (a : ℝ) =
      ∫⁻ w, ((a : ℝ≥0∞) * φ w + ((r - a : ℕ) : ℝ≥0∞) * ∫⁻ w', φ (w + w') ∂expMeasure (a : ℝ)) /
        (r : ℝ≥0∞) ∂expMeasure (r : ℝ) := by
  have := isProbabilityMeasure_expMeasure (r := (a : ℝ)) (by exact_mod_cast ha)
  rcases har.lt_or_eq with har | rfl
  · have hr : (0 : ℝ) < r := by exact_mod_cast ha.trans har
    have har' : (a : ℝ) < r := by exact_mod_cast har
    have hΨ : Measurable fun w => ∫⁻ w', φ (w + w') ∂expMeasure (a : ℝ) :=
      (hφ.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
    have h1 : ENNReal.ofReal ((a : ℝ) / r) = (a : ℝ≥0∞) / (r : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have h2 : ENNReal.ofReal (1 - (a : ℝ) / r) = ((r - a : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) := by
      have : 1 - (a : ℝ) / r = ((r - a : ℕ) : ℝ) / r := by
        rw [Nat.cast_sub har.le]
        field_simp
      rw [this, ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [lintegral_expMeasure_eq_mix (by exact_mod_cast ha) har' hφ, h1, h2]
    simp_rw [ENNReal.add_div, ENNReal.mul_div_right_comm]
    rw [lintegral_add_left (hφ.const_mul _), lintegral_const_mul _ hφ,
      lintegral_const_mul _ hΨ]
  · have hc : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine lintegral_congr fun w => ?_
    rw [mul_comm, ENNReal.mul_div_cancel_right hc (ENNReal.natCast_ne_top a)]

end ProbabilityTheory
