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

/-- The average of `balShallow` over the choices of pairs. -/
def balShAvg (h : ℝ → ℝ → ℝ) (x₀ y₀ a b d e : ℝ) : ℝ :=
  if a < x₀ then (if b < y₀ then h a b else 1 / 3 * h a (y₀ + e) + 2 / 3 * h a (y₀ + e + d))
  else if b < y₀ then 1 / 3 * h (x₀ + e) b + 2 / 3 * h (x₀ + e + d) b
  else 0

omit hm hM in
theorem pickAvg_balShallow (x₀ y₀ a b d e : ℝ) :
    pickAvg (fun (_ : Fin 3) (j : Fin 3) (_ : Fin 6) => balShallow h x₀ y₀ a b d e j) =
      balShAvg h x₀ y₀ a b d e := by
  unfold pickAvg balShallow balShAvg
  by_cases h1 : a < x₀
  · by_cases h2 : b < y₀
    · simp [h1, h2]
      ring
    · simp only [h1, h2, ite_true, ite_false]
      simp [Fin.sum_univ_succ]
      ring
  · by_cases h2 : b < y₀
    · simp only [h1, h2, ite_true, ite_false]
      simp [Fin.sum_univ_succ]
      ring
    · simp [h1, h2]

include hm hM in
/-- **The expectation of `balShallow` as an iterated integral**: the root population integrated
out. -/
theorem integral_balShAvg (x₀ y₀ : ℝ) :
    ∫ a, ∫ b, ∫ _, ∫ _, ∫ d, ∫ e, balShAvg h x₀ y₀ a b d e ∂expMeasure 3 ∂expMeasure 1
        ∂expMeasure 6 ∂expMeasure 3 ∂expMeasure 1 ∂expMeasure 1 =
      ∫ a, ∫ b, (if a < x₀ then (if b < y₀ then h a b else expAvg (fun x z => h x (y₀ + z)) a)
        else if b < y₀ then expAvg (fun x z => h (x₀ + z) x) b else 0)
        ∂expMeasure 1 ∂expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  have hm1 : Measurable (Function.uncurry fun x z => h x (y₀ + z)) :=
    hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hm2 : Measurable (Function.uncurry fun x z => h (x₀ + z) x) :=
    hm.comp ((measurable_const.add measurable_snd).prodMk measurable_fst)
  have hde : ∀ a b, ∫ d, ∫ e, balShAvg h x₀ y₀ a b d e ∂expMeasure 3 ∂expMeasure 1 =
      if a < x₀ then (if b < y₀ then h a b else expAvg (fun x z => h x (y₀ + z)) a)
        else if b < y₀ then expAvg (fun x z => h (x₀ + z) x) b else 0 := by
    intro a b
    unfold balShAvg
    split_ifs
    · simp
    · have : ∀ d e, 1 / 3 * h a (y₀ + e) + 2 / 3 * h a (y₀ + e + d) =
          1 / 3 * (fun x z => h x (y₀ + z)) a e + 2 / 3 * (fun x z => h x (y₀ + z)) a (e + d) := by
        intro d e
        simp only [add_assoc]
      simp_rw [this]
      exact integral_pair_mix hm1 (fun x z => hM _ _) a
    · have : ∀ d e, 1 / 3 * h (x₀ + e) b + 2 / 3 * h (x₀ + e + d) b =
          1 / 3 * (fun x z => h (x₀ + z) x) b e + 2 / 3 * (fun x z => h (x₀ + z) x) b (e + d) := by
        intro d e
        simp only [add_assoc]
      simp_rw [this]
      exact integral_pair_mix hm2 (fun x z => hM _ _) b
    · simp
  simp_rw [hde]
  simp only [integral_const, probReal_univ, one_smul]

include hm hM in
/-- The two shallow scenarios of the balanced tree: the iterated integral of `integral_balShAvg`
is that of `h` on `{x < x₀ ∨ y < y₀}` against two independent exponential laws of rate `1`. -/
theorem integral_shallow_eq (x₀ y₀ : ℝ) (hx : 0 ≤ x₀) (hy : 0 ≤ y₀) :
    ∫ a, ∫ b, (if a < x₀ then (if b < y₀ then h a b else expAvg (fun x z => h x (y₀ + z)) a)
        else if b < y₀ then expAvg (fun x z => h (x₀ + z) x) b else 0)
        ∂expMeasure 1 ∂expMeasure 1 =
      ∫ a, ∫ b, (if a < x₀ ∨ b < y₀ then h a b else 0) ∂expMeasure 1 ∂expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hm2 : Measurable (Function.uncurry fun x z => h (x₀ + z) x) :=
    hm.comp ((measurable_const.add measurable_snd).prodMk measurable_fst)
  set C₂ := ∫ b, (if b < y₀ then expAvg (fun x z => h (x₀ + z) x) b else 0) ∂expMeasure 1
  set Φ : ℝ → ℝ := fun a => ∫ b, (if b < y₀ then h a b else 0) ∂expMeasure 1
  -- the integrals in `b`, for each `a`
  have hL : ∀ a, ∫ b, (if a < x₀ then (if b < y₀ then h a b else
      expAvg (fun x z => h x (y₀ + z)) a) else if b < y₀ then
      expAvg (fun x z => h (x₀ + z) x) b else 0) ∂expMeasure 1 =
      if a < x₀ then ∫ b, h a b ∂expMeasure 1 else C₂ := by
    intro a
    by_cases ha : a < x₀
    · simp only [ha, ite_true]
      -- memorylessness: both are `Φ a + e^{-y₀} E[h(a, y₀ + Z)]`
      have e1 : ∫ b, (if b < y₀ then h a b else expAvg (fun x z => h x (y₀ + z)) a) ∂expMeasure 1
          = Φ a + exp (-y₀) * expAvg (fun x z => h x (y₀ + z)) a := by
        have : ∀ b, (if b < y₀ then h a b else expAvg (fun x z => h x (y₀ + z)) a) =
            (if b < y₀ then h a b else 0) +
              (if y₀ ≤ b then expAvg (fun x z => h x (y₀ + z)) a else 0) := by
          intro b
          by_cases hb : b < y₀
          · simp [hb, not_le.2 hb]
          · simp [hb, not_lt.1 hb]
        simp_rw [this]
        rw [integral_add (integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Iio
            (measurable_section hm a) measurable_const) (C := M)
            (fun b => by split_ifs; exacts [hM a b, by simpa using hM0]))
          (integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Ici measurable_const
            measurable_const) (C := |expAvg (fun x z => h x (y₀ + z)) a|)
            (fun b => by split_ifs <;> simp)),
          integral_expMeasure_ite_le one_pos hy (fun _ => expAvg (fun x z => h x (y₀ + z)) a)]
        simp [Φ]
      have e2 : ∫ b, h a b ∂expMeasure 1 = Φ a + exp (-y₀) * expAvg (fun x z => h x (y₀ + z)) a
          := by
        have : ∀ b, h a b = (if b < y₀ then h a b else 0) + (if y₀ ≤ b then h a b else 0) := by
          intro b
          by_cases hb : b < y₀
          · simp [hb, not_le.2 hb]
          · simp [hb, not_lt.1 hb]
        conv_lhs => rw [show (fun b => h a b) = fun b => (if b < y₀ then h a b else 0) +
          (if y₀ ≤ b then h a b else 0) from funext this]
        rw [integral_add (integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Iio
            (measurable_section hm a) measurable_const) (C := M)
            (fun b => by split_ifs; exacts [hM a b, by simpa using hM0]))
          (integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Ici
            (measurable_section hm a) measurable_const) (C := M)
            (fun b => by split_ifs; exacts [hM a b, by simpa using hM0])),
          integral_expMeasure_ite_le one_pos hy (h a)]
        simp [Φ, expAvg]
      rw [e1, e2]
    · simp [ha, C₂]
  have hR : ∀ a, ∫ b, (if a < x₀ ∨ b < y₀ then h a b else 0) ∂expMeasure 1 =
      if a < x₀ then ∫ b, h a b ∂expMeasure 1 else Φ a := by
    intro a
    by_cases ha : a < x₀
    · simp [ha]
    · simp [ha, Φ]
  simp_rw [hL, hR]
  -- split at `x₀`
  have hΦm : Measurable Φ := (Measurable.ite (measurableSet_lt measurable_snd measurable_const) hm
    measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hUm : Measurable fun a => ∫ b, h a b ∂expMeasure 1 :=
    (hm.stronglyMeasurable.integral_prod_right (ν := expMeasure 1)).measurable
  have hsplit : ∀ (V : ℝ → ℝ) (a : ℝ), (if a < x₀ then ∫ b, h a b ∂expMeasure 1 else V a) =
      (if a < x₀ then ∫ b, h a b ∂expMeasure 1 else 0) + (if x₀ ≤ a then V a else 0) := by
    intro V a
    by_cases ha : a < x₀
    · simp [ha, not_le.2 ha]
    · simp [ha, not_lt.1 ha]
  have iU : Integrable (fun a => if a < x₀ then ∫ b, h a b ∂expMeasure 1 else 0) (expMeasure 1) :=
    integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Iio hUm measurable_const)
      (C := M) (fun a => by
        split_ifs
        · exact abs_integral_le_of_abs_le (hM a)
        · simpa using hM0)
  rw [show (fun a => if a < x₀ then ∫ b, h a b ∂expMeasure 1 else C₂) =
      fun a => (if a < x₀ then ∫ b, h a b ∂expMeasure 1 else 0) + (if x₀ ≤ a then C₂ else 0)
      from funext (hsplit fun _ => C₂),
    show (fun a => if a < x₀ then ∫ b, h a b ∂expMeasure 1 else Φ a) =
      fun a => (if a < x₀ then ∫ b, h a b ∂expMeasure 1 else 0) + (if x₀ ≤ a then Φ a else 0)
      from funext (hsplit Φ)]
  rw [integral_add iU (integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Ici
      measurable_const measurable_const) (C := |C₂|) (fun a => by split_ifs <;> simp)),
    integral_add iU (integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Ici hΦm
      measurable_const) (C := M) (fun a => by
        split_ifs
        · exact abs_integral_le_of_abs_le fun b => by
            split_ifs; exacts [hM a b, by simpa using hM0]
        · simpa using hM0)),
    integral_expMeasure_ite_le one_pos hx (fun _ => C₂), integral_expMeasure_ite_le one_pos hx Φ]
  congr 2
  simp only [integral_const, probReal_univ, one_smul, Φ, C₂, expAvg]
  -- Fubini
  have hint : Integrable (fun p : ℝ × ℝ => if p.2 < y₀ then h (x₀ + p.1) p.2 else 0)
      ((expMeasure 1).prod (expMeasure 1)) :=
    integrable_of_measurable_of_abs_le (C := M)
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const)
        (hm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)) measurable_const)
      (fun p => by split_ifs; exacts [hM _ _, by simpa using hM0])
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only
  split_ifs <;> simp

end Bounded

/-! ### The length weight as an integrand -/

/-- `h(x, z) = e^{-κ(2x + 2z + L)}` on `{P x, z ≥ 0}`: the `κ`-th power of the length weight of
`ab|cd` under the naive model with multiplier `κ`, on the event `P` on the height `x`. -/
def expH (P : ℝ → Prop) [DecidablePred P] (κ L : ℝ) (x z : ℝ) : ℝ :=
  if P x ∧ 0 ≤ z then exp (-(κ * (2 * x + 2 * z + L))) else 0

section ExpH

variable {P : ℝ → Prop} [DecidablePred P] {κ L : ℝ}

theorem measurable_expH (hP : MeasurableSet {x | P x}) :
    Measurable (Function.uncurry (expH P κ L)) := by
  unfold expH
  refine Measurable.ite ((measurable_fst hP).inter (measurableSet_le measurable_const
    measurable_snd)) (by fun_prop) measurable_const

theorem abs_expH_le (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hP : ∀ x, P x → 0 ≤ x) (x z : ℝ) :
    |expH P κ L x z| ≤ 1 := by
  unfold expH
  split_ifs with h
  · rw [abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
    have := hP x h.1
    exact mul_nonneg hκ (by linarith [h.2])
  · simp

theorem expAvg_expH (hκ : 0 ≤ κ) (x : ℝ) :
    expAvg (expH P κ L) x = if P x then exp (-(κ * (2 * x + L))) / (1 + 2 * κ) else 0 := by
  unfold expAvg expH
  split_ifs with h
  · have : ∫ z, (if P x ∧ 0 ≤ z then exp (-(κ * (2 * x + 2 * z + L))) else 0) ∂expMeasure 1 =
        ∫ z, exp (-(κ * (2 * x + L))) * exp (-(2 * κ * z)) ∂expMeasure 1 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_expMeasure 1] with z hz
      rw [ite_eq_left ⟨h, hz⟩, ← exp_add]
      ring_nf
    rw [this, integral_const_mul, integral_exp_neg_mul_expMeasure one_pos (by linarith)]
    ring
  · simp [h]

theorem expAvg_shiftedH_expH (hκ : 0 ≤ κ) (r : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    expAvg (shiftedH (expH P κ L) r) g =
      if P (r + g) then exp (-(κ * (2 * r + 4 * g + L))) / (1 + 2 * κ) else 0 := by
  unfold expAvg shiftedH expH
  split_ifs with h
  · have : ∫ z, (if P (r + g) ∧ 0 ≤ g + z then exp (-(κ * (2 * (r + g) + 2 * (g + z) + L)))
        else 0) ∂expMeasure 1 =
        ∫ z, exp (-(κ * (2 * r + 4 * g + L))) * exp (-(2 * κ * z)) ∂expMeasure 1 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_expMeasure 1] with z hz
      rw [ite_eq_left ⟨h, by linarith⟩, ← exp_add]
      ring_nf
    rw [this, integral_const_mul, integral_exp_neg_mul_expMeasure one_pos (by linarith)]
    ring
  · simp [h]

/-- The normal form of `integral_density_caterpillar_eq_normal` for the first scenario. -/
theorem normal_expH_one (hκ : 0 ≤ κ) {f y₀ : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y₀) :
    ∫ a, (if a < f then expAvg (expH (fun x => 0 ≤ x ∧ x < f) κ L) a else 0) ∂expMeasure 1 +
        exp (-f) * (1 / 3 * ∫ c, (if c < y₀ then expAvg (expH (fun x => 0 ≤ x ∧ x < f) κ L)
          (f + c) else 0) ∂expMeasure 3) +
        exp (-f) * exp (-(3 * y₀)) * (1 / 6 * ∫ g, expAvg (shiftedH
          (expH (fun x => 0 ≤ x ∧ x < f) κ L) (f + y₀)) g ∂expMeasure 6) =
      exp (-(κ * L)) * (1 - exp (-((1 + 2 * κ) * f))) / (1 + 2 * κ) ^ 2 := by
  have h1 : ∫ a, (if a < f then expAvg (expH (fun x => 0 ≤ x ∧ x < f) κ L) a else 0)
      ∂expMeasure 1 = exp (-(κ * L)) / (1 + 2 * κ) *
        ∫ a, (if a < f then exp (-(2 * κ * a)) else 0) ∂expMeasure 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_expMeasure 1] with a ha
    rw [expAvg_expH hκ]
    by_cases h : a < f
    · simp only [h, ha, and_self, ite_true]
      rw [show -(κ * (2 * a + L)) = -(κ * L) + -(2 * κ * a) by ring, exp_add]
      ring
    · simp [h]
  have h2 : ∫ c, (if c < y₀ then expAvg (expH (fun x => 0 ≤ x ∧ x < f) κ L) (f + c) else 0)
      ∂expMeasure 3 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_nonneg_expMeasure 3] with c hc
    simp only [Pi.zero_apply]
    have : ¬ (0 ≤ f + c ∧ f + c < f) := fun h' => by linarith [h'.2]
    by_cases h : c < y₀
    · rw [ite_eq_left h, expAvg_expH hκ, ite_eq_right this]
    · rw [ite_eq_right h]
  have h3 : ∫ g, expAvg (shiftedH (expH (fun x => 0 ≤ x ∧ x < f) κ L) (f + y₀)) g
      ∂expMeasure 6 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_nonneg_expMeasure 6] with g hg
    simp only [Pi.zero_apply]
    rw [expAvg_shiftedH_expH hκ _ hg]
    have : ¬ (0 ≤ f + y₀ + g ∧ f + y₀ + g < f) := fun h' => by linarith [h'.2]
    rw [ite_eq_right this]
  rw [h1, h2, h3, integral_expMeasure_ite_lt_exp one_pos (by linarith) hf]
  field_simp
  ring

/-- The normal form of `integral_density_caterpillar_eq_normal` for the second scenario. -/
theorem normal_expH_two (hκ : 0 ≤ κ) {f y₀ : ℝ} (hy : 0 ≤ y₀) :
    ∫ a, (if a < f then expAvg (expH (fun x => f ≤ x ∧ x < f + y₀) κ L) a else 0)
        ∂expMeasure 1 +
        exp (-f) * (1 / 3 * ∫ c, (if c < y₀ then expAvg (expH (fun x => f ≤ x ∧ x < f + y₀) κ L)
          (f + c) else 0) ∂expMeasure 3) +
        exp (-f) * exp (-(3 * y₀)) * (1 / 6 * ∫ g, expAvg (shiftedH
          (expH (fun x => f ≤ x ∧ x < f + y₀) κ L) (f + y₀)) g ∂expMeasure 6) =
      (1 - exp (-((3 + 2 * κ) * y₀))) * exp (-((1 + 2 * κ) * f) - κ * L) /
        ((1 + 2 * κ) * (3 + 2 * κ)) := by
  have h1 : ∫ a, (if a < f then expAvg (expH (fun x => f ≤ x ∧ x < f + y₀) κ L) a else 0)
      ∂expMeasure 1 = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [Pi.zero_apply]
    by_cases h : a < f
    · have : ¬ (f ≤ a ∧ a < f + y₀) := fun h' => by linarith [h'.1]
      rw [ite_eq_left h, expAvg_expH hκ, ite_eq_right this]
    · rw [ite_eq_right h]
  have h2 : ∫ c, (if c < y₀ then expAvg (expH (fun x => f ≤ x ∧ x < f + y₀) κ L) (f + c)
      else 0) ∂expMeasure 3 = exp (-(κ * (2 * f + L))) / (1 + 2 * κ) *
        ∫ c, (if c < y₀ then exp (-(2 * κ * c)) else 0) ∂expMeasure 3 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_expMeasure 3] with c hc
    by_cases h : c < y₀
    · have : f ≤ f + c ∧ f + c < f + y₀ := ⟨by linarith, by linarith⟩
      rw [ite_eq_left h, ite_eq_left h, expAvg_expH hκ, ite_eq_left this,
        show -(κ * (2 * (f + c) + L)) = -(κ * (2 * f + L)) + -(2 * κ * c) by ring, exp_add]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have h3 : ∫ g, expAvg (shiftedH (expH (fun x => f ≤ x ∧ x < f + y₀) κ L) (f + y₀)) g
      ∂expMeasure 6 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_nonneg_expMeasure 6] with g hg
    simp only [Pi.zero_apply]
    rw [expAvg_shiftedH_expH hκ _ hg]
    have : ¬ (f ≤ f + y₀ + g ∧ f + y₀ + g < f + y₀) := fun h' => by linarith [h'.2]
    rw [ite_eq_right this]
  rw [h1, h2, h3, integral_expMeasure_ite_lt_exp (by norm_num) (by linarith) hy]
  rw [show -((1 + 2 * κ) * f) - κ * L = -f + -(κ * (2 * f + L)) by ring, exp_add]
  field_simp
  ring

/-- The normal form of `integral_density_caterpillar_eq_normal` for the third scenario. -/
theorem normal_expH_three (hκ : 0 ≤ κ) {f y₀ : ℝ} (hy : 0 ≤ y₀) :
    ∫ a, (if a < f then expAvg (expH (fun x => f + y₀ ≤ x) κ L) a else 0) ∂expMeasure 1 +
        exp (-f) * (1 / 3 * ∫ c, (if c < y₀ then expAvg (expH (fun x => f + y₀ ≤ x) κ L)
          (f + c) else 0) ∂expMeasure 3) +
        exp (-f) * exp (-(3 * y₀)) * (1 / 6 * ∫ g, expAvg (shiftedH
          (expH (fun x => f + y₀ ≤ x) κ L) (f + y₀)) g ∂expMeasure 6) =
      exp (-((1 + 2 * κ) * f) - (3 + 2 * κ) * y₀ - κ * L) / ((1 + 2 * κ) * (6 + 4 * κ)) := by
  have h1 : ∫ a, (if a < f then expAvg (expH (fun x => f + y₀ ≤ x) κ L) a else 0)
      ∂expMeasure 1 = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [Pi.zero_apply]
    by_cases h : a < f
    · have : ¬ (f + y₀ ≤ a) := fun h' => by linarith
      rw [ite_eq_left h, expAvg_expH hκ, ite_eq_right this]
    · rw [ite_eq_right h]
  have h2 : ∫ c, (if c < y₀ then expAvg (expH (fun x => f + y₀ ≤ x) κ L) (f + c) else 0)
      ∂expMeasure 3 = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun c => ?_)
    simp only [Pi.zero_apply]
    by_cases h : c < y₀
    · have : ¬ (f + y₀ ≤ f + c) := fun h' => by linarith
      rw [ite_eq_left h, expAvg_expH hκ, ite_eq_right this]
    · rw [ite_eq_right h]
  have h3 : ∫ g, expAvg (shiftedH (expH (fun x => f + y₀ ≤ x) κ L) (f + y₀)) g ∂expMeasure 6 =
      exp (-(κ * (2 * (f + y₀) + L))) / (1 + 2 * κ) *
        ∫ g, exp (-(4 * κ * g)) ∂expMeasure 6 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_expMeasure 6] with g hg
    rw [expAvg_shiftedH_expH hκ _ hg]
    have : f + y₀ ≤ f + y₀ + g := by linarith
    simp only [this, ite_true]
    rw [show -(κ * (2 * (f + y₀) + 4 * g + L)) = -(κ * (2 * (f + y₀) + L)) + -(4 * κ * g) by
      ring, exp_add]
    ring
  rw [h1, h2, h3, integral_exp_neg_mul_expMeasure (by norm_num) (by linarith)]
  rw [show -((1 + 2 * κ) * f) - (3 + 2 * κ) * y₀ - κ * L =
    -f + -(3 * y₀) + -(κ * (2 * (f + y₀) + L)) by ring, exp_add, exp_add]
  field_simp
  ring

end ExpH

end Wastral
