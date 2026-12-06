module

public import Wastral.Length.Symmetry
public import Wastral.Basic.Probability.ExponentialIntegrals

/-!
# The expectations of the densities of the supplement, as iterated integrals

The expectations `E[1{a, b coalesce first} h(x, z)]` (caterpillar) and the analogous ones of the
balanced tree, computed from the explicit gene trees (`catFX`, `balShallow`, `balDeep`) by
integrating out the waiting times and the choices of pairs of the root population first: given
what happens below the root, the time until two given lineages coalesce above it is exponential of
rate `1` (`integral_expMeasure_one_eq_mix`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped Classical

namespace Wastral

/-- `∫₀^∞ e^{-z} h(x, z) dz`, the expectation of `h(x, Z)` for `Z` exponential of rate `1`. -/
def expAvg (h : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, h x z ∂expMeasure 1

section Bounded

variable {h : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry h)) {M : ℝ} (hM : ∀ x z, |h x z| ≤ M)

include hm in
theorem measurable_section (x : ℝ) : Measurable (h x) :=
  hm.comp (measurable_const.prodMk measurable_id)

include hm in
theorem measurable_expAvg : Measurable (expAvg h) :=
  (hm.stronglyMeasurable.integral_prod_right (ν := expMeasure 1)).measurable

include hM in
theorem abs_expAvg_le (x : ℝ) : |expAvg h x| ≤ M :=
  abs_integral_le_of_abs_le fun z => hM x z

include hm hM in
/-- Among three lineages, a given pair coalesces after an exponential time of rate `1`. -/
theorem integral_pair_mix (x : ℝ) :
    ∫ d, ∫ e, (1 / 3 * h x e + 2 / 3 * h x (e + d)) ∂expMeasure 3 ∂expMeasure 1 = expAvg h x :=
  (integral_expMeasure_one_eq_mix (measurable_section hm x) (hM x)).symm

/-- The average of `catFX` over the choices of pairs. -/
def catAvg (h : ℝ → ℝ → ℝ) (f y₀ a b c d e g : ℝ) : ℝ :=
  if a < f then (if b < y₀ then h a d else 1 / 3 * h a e + 2 / 3 * h a (e + d))
  else if c < y₀ then 1 / 3 * (if c + b < y₀ then h (f + c) d
    else 1 / 3 * h (f + c) e + 2 / 3 * h (f + c) (e + d))
  else 1 / 6 * (1 / 3 * h (f + y₀ + g) (g + e) + 2 / 3 * h (f + y₀ + g) (g + e + d))

omit hm hM in
theorem pickAvg_catFX (f y₀ a b c d e g : ℝ) :
    pickAvg (catFX h f y₀ a b c d e g) = catAvg h f y₀ a b c d e g := by
  unfold pickAvg catFX catAvg
  by_cases h1 : a < f
  · by_cases h2 : b < y₀
    · simp [h1, h2]
      ring
    · simp only [h1, h2, ite_true, ite_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp [Fin.sum_univ_succ]
      ring
  · by_cases h3 : c < y₀
    · by_cases h4 : c + b < y₀
      · simp [h1, h3, h4]
        ring
      · simp only [h1, h3, h4, ite_true, ite_false]
        simp [Fin.sum_univ_succ]
        ring
    · simp only [h1, h3, ite_false]
      simp [Fin.sum_univ_succ]
      ring

/-- `z ↦ h(r + x, x + z)`: the height of the ancestor of `a, b` is `r + x` and that of `c, d` is
`x + z` above `r`. -/
def shiftedH (h : ℝ → ℝ → ℝ) (r : ℝ) (x z : ℝ) : ℝ := h (r + x) (x + z)

include hm in
theorem measurable_shiftedH (r : ℝ) : Measurable (Function.uncurry (shiftedH h r)) :=
  hm.comp ((measurable_const.add measurable_fst).prodMk (measurable_fst.add measurable_snd))

include hM in
theorem abs_shiftedH_le (r : ℝ) (x z : ℝ) : |shiftedH h r x z| ≤ M := hM _ _

include hm hM in
/-- Integrating out the root population with two and three lineages. -/
theorem integral_catAvg_de (f y₀ a b c g : ℝ) :
    ∫ d, ∫ e, catAvg h f y₀ a b c d e g ∂expMeasure 3 ∂expMeasure 1 =
      if a < f then expAvg h a
      else if c < y₀ then 1 / 3 * expAvg h (f + c)
      else 1 / 6 * expAvg (shiftedH h (f + y₀)) g := by
  have h3 := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have h1 := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold catAvg
  split_ifs with h1 h2 h3 h4
  · simp [expAvg]
  · exact integral_pair_mix hm hM a
  · simp [expAvg, integral_const_mul]
  · simp_rw [integral_const_mul]
    rw [integral_pair_mix hm hM]
  · have : ∀ d e, (1 / 3 * h (f + y₀ + g) (g + e) + 2 / 3 * h (f + y₀ + g) (g + e + d)) =
        1 / 3 * shiftedH h (f + y₀) g e + 2 / 3 * shiftedH h (f + y₀) g (e + d) := by
      intro d e
      simp only [shiftedH, add_assoc]
    simp_rw [this, integral_const_mul]
    rw [integral_pair_mix (measurable_shiftedH hm _) (abs_shiftedH_le hM _)]

omit hm hM in
theorem integral_ite_of_isProbability {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (p : Prop) [Decidable p] (A : ℝ) (F : α → ℝ) :
    ∫ x, (if p then A else F x) ∂μ = if p then A else ∫ x, F x ∂μ := by
  split_ifs <;> simp

include hm hM in
/-- **The expectation of `catFX` as an iterated integral**: the root population integrated
out. -/
theorem integral_catAvg (f y₀ : ℝ) :
    ∫ a, ∫ b, ∫ c, ∫ g, ∫ d, ∫ e, catAvg h f y₀ a b c d e g ∂expMeasure 3 ∂expMeasure 1
        ∂expMeasure 6 ∂expMeasure 3 ∂expMeasure 1 ∂expMeasure 1 =
      ∫ a, (if a < f then expAvg h a else ∫ c, (if c < y₀ then 1 / 3 * expAvg h (f + c)
        else 1 / 6 * ∫ g, expAvg (shiftedH h (f + y₀)) g ∂expMeasure 6) ∂expMeasure 3)
        ∂expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  simp_rw [integral_catAvg_de hm hM, integral_ite_of_isProbability, integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a < f
  · simp [ha]
  · simp only [ha, ite_false]
    simp

/-- The average of `balDeep` over the choices of pairs. -/
def balDeepAvg (h : ℝ → ℝ → ℝ) (x₀ y₀ a b d e g : ℝ) : ℝ :=
  if a < x₀ then 0 else if b < y₀ then 0
  else 1 / 6 * (1 / 3 * h (x₀ + g) (y₀ + g + e) + 2 / 3 * h (x₀ + g) (y₀ + g + e + d))

omit hm hM in
theorem pickAvg_balDeep (x₀ y₀ a b d e g : ℝ) :
    pickAvg (fun (_ : Fin 3) (j : Fin 3) (k : Fin 6) => balDeep h x₀ y₀ a b d e g j k) =
      balDeepAvg h x₀ y₀ a b d e g := by
  unfold pickAvg balDeep balDeepAvg
  by_cases h1 : a < x₀
  · simp [h1]
  · by_cases h2 : b < y₀
    · simp [h1, h2]
    · simp only [h1, h2, ite_false]
      simp [Fin.sum_univ_succ]
      ring

/-- `z ↦ h(x₀ + x, y₀ + x + z)`. -/
def deepH (h : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) (x z : ℝ) : ℝ := h (x₀ + x) (y₀ + x + z)

include hm in
theorem measurable_deepH (x₀ y₀ : ℝ) : Measurable (Function.uncurry (deepH h x₀ y₀)) :=
  hm.comp ((measurable_const.add measurable_fst).prodMk
    ((measurable_const.add measurable_fst).add measurable_snd))

include hm hM in
/-- **The expectation of `balDeep` as an iterated integral**. -/
theorem integral_balDeepAvg (x₀ y₀ : ℝ) (hx : 0 ≤ x₀) (hy : 0 ≤ y₀) :
    ∫ a, ∫ b, ∫ _, ∫ g, ∫ d, ∫ e, balDeepAvg h x₀ y₀ a b d e g ∂expMeasure 3 ∂expMeasure 1
        ∂expMeasure 6 ∂expMeasure 3 ∂expMeasure 1 ∂expMeasure 1 =
      exp (-x₀) * exp (-y₀) * (1 / 6 * ∫ g, expAvg (deepH h x₀ y₀) g ∂expMeasure 6) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  have hde : ∀ a b g, ∫ d, ∫ e, balDeepAvg h x₀ y₀ a b d e g ∂expMeasure 3 ∂expMeasure 1 =
      if a < x₀ then 0 else if b < y₀ then 0 else 1 / 6 * expAvg (deepH h x₀ y₀) g := by
    intro a b g
    unfold balDeepAvg
    split_ifs
    · simp
    · simp
    · have : ∀ d e, (1 / 3 * h (x₀ + g) (y₀ + g + e) + 2 / 3 * h (x₀ + g) (y₀ + g + e + d)) =
          1 / 3 * deepH h x₀ y₀ g e + 2 / 3 * deepH h x₀ y₀ g (e + d) := by
        intro d e
        simp only [deepH, add_assoc]
      simp_rw [this, integral_const_mul]
      rw [integral_pair_mix (measurable_deepH hm _ _) (fun x z => hM _ _)]
  simp_rw [hde, integral_ite_of_isProbability, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  set K := 1 / 6 * ∫ g, expAvg (deepH h x₀ y₀) g ∂expMeasure 6
  have h1 : ∀ a : ℝ, (if a < x₀ then (0 : ℝ) else ∫ b, (if b < y₀ then 0 else K) ∂expMeasure 1) =
      if x₀ ≤ a then exp (-y₀) * K else 0 := by
    intro a
    have : ∫ b, (if b < y₀ then (0 : ℝ) else K) ∂expMeasure 1 = exp (-y₀) * K := by
      have e := integral_expMeasure_ite_le one_pos hy (fun _ => K)
      simp only [integral_const, probReal_univ, one_smul, one_mul] at e
      rw [← e]
      refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
      by_cases hb : b < y₀
      · simp [hb, not_le.2 hb]
      · simp [hb, not_lt.1 hb]
    rw [this]
    by_cases ha : a < x₀
    · simp [ha, not_le.2 ha]
    · simp [ha, not_lt.1 ha]
  simp_rw [h1]
  rw [integral_expMeasure_ite_le one_pos hx (fun _ => exp (-y₀) * K)]
  simp only [integral_const, probReal_univ, one_smul, one_mul]
  ring

end Bounded

end Wastral
