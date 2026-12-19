module

public import Wastral.Length.Model
public import Wastral.Length.Densities
public import Wastral.Basic.Probability.LaplaceDerivative
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib

/-!
# Densities and moments of the length weights under the naive model

Zhang, Mirarab 2022, Supplementary Material, proof of Proposition 2 (pp. 31-35) and of Theorem 2
(p. 42): the densities of the coalescence heights, the symmetry between the discordant topology
and the deep scenarios, equations (11)-(14), the closed forms of the expectations they need, the
moments of `Y_G`, and the claim that gene trees matching the species tree have shorter terminal
branches.

Notation (heights in CU from `p`): `x = heightAB` is the height of `p'`, the most recent common
ancestor of `a` and `b` in the gene tree; `heightCD` is the height of the most recent common
ancestor of `c` and `d` above the species node where `c` and `d` meet (the paper's `z`, the height
of `r'` above `r`, for the caterpillar; its `y`, the height of `q'` above `q`, for the balanced
tree). `w = naiveW λ S = w_G(ab|cd)`, `δ_i = scenarioIndicator S i`.

All the closed forms here are exact. For both shapes, `E[X_G]` and `E[X_G²]` depend only on `λ`,
`L` and `f` (`naiveMean`, `naiveSecondMoment`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Real
open scoped Classical

namespace Wastral

namespace QuartetSpeciesTree

/-- `x`: the height of `p'`, the most recent common ancestor of `a` and `b` in the gene tree, above
`p`. -/
def heightAB (S : QuartetSpeciesTree) (ω : Sources) : ℝ := (S.geneTree ω).mrcaHeight {0, 1}

/-- The height of the most recent common ancestor of `c` and `d` in the gene tree above the node
of the species tree where `c` and `d` meet: the paper's `z` (above `r`) for the caterpillar, its
`y` (above `q`) for the balanced tree. -/
def heightCD (S : QuartetSpeciesTree) (ω : Sources) : ℝ :=
  (S.geneTree ω).mrcaHeight {2, 3} - S.nodeHeight {2, 3}

end QuartetSpeciesTree

open QuartetSpeciesTree

/-! ### The densities (`supp:fX`) -/

/-- The paper's `f_X(x)` (unbalanced case): the density of the event that `a` and `b` coalesce
first, at the height `x` above `p`: `e^{-x}` on `[0, f]`, `e^{-3x + 2f}` on `[f, f + y₀]`,
`e^{-6x + 5f + 3y₀}` above `f + y₀`. -/
def densityX (f y₀ x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ f then exp (-x) else if x ≤ f + y₀ then exp (-3 * x + 2 * f)
  else exp (-6 * x + 5 * f + 3 * y₀)

/-- The paper's `f_{Z|X}(z; x)` (unbalanced case): the conditional density of the height `z` of
`r'` above `r` given that `a` and `b` coalesce first at the height `x`: `e^{-z}` when
`x ≤ f + y₀`, `e^{-z + x - f - y₀}` for `z ≥ x - f - y₀` when `x ≥ f + y₀`. -/
def densityZGivenX (f y₀ x z : ℝ) : ℝ :=
  if z < 0 then 0 else if x ≤ f + y₀ then exp (-z)
  else if x - f - y₀ ≤ z then exp (-z + x - f - y₀) else 0

section DensityProofs

variable {h : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry h)) {M : ℝ}
  (hM : ∀ x z, |h x z| ≤ M)

include hm in
theorem measurable_comp₂ {V : Type*} [MeasurableSpace V] {F G : V → ℝ} (hF : Measurable F)
    (hG : Measurable G) : Measurable fun v => h (F v) (G v) :=
  hm.comp (hF.prodMk hG)

include hm in
theorem measurable_catFX (f y₀ : ℝ) (i j : Fin 3) (k : Fin 6) :
    Measurable fun v : Fin 6 → ℝ => catFX h f y₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k := by
  have m : ∀ n : Fin 6, Measurable fun v : Fin 6 → ℝ => v n := fun n => measurable_pi_apply n
  have lt : ∀ {F : (Fin 6 → ℝ) → ℝ}, Measurable F → ∀ t : ℝ, MeasurableSet {v | F v < t} :=
    fun hF t => measurableSet_lt hF measurable_const
  unfold catFX
  refine Measurable.ite (lt (m 0) f) (Measurable.ite (lt (m 1) y₀)
    (measurable_comp₂ hm (m 0) (m 3)) (Measurable.ite (MeasurableSet.const _)
      (measurable_comp₂ hm (m 0) (m 4)) (measurable_comp₂ hm (m 0) ((m 4).add (m 3)))))
    (Measurable.ite (lt (m 2) y₀) (Measurable.ite (MeasurableSet.const _)
      (Measurable.ite (lt ((m 2).add (m 1)) y₀)
        (measurable_comp₂ hm (measurable_const.add (m 2)) (m 3))
        (Measurable.ite (MeasurableSet.const _)
          (measurable_comp₂ hm (measurable_const.add (m 2)) (m 4))
          (measurable_comp₂ hm (measurable_const.add (m 2)) ((m 4).add (m 3)))))
      measurable_const)
      (Measurable.ite (MeasurableSet.const _) (Measurable.ite (MeasurableSet.const _)
        (measurable_comp₂ hm (measurable_const.add (m 5)) ((m 5).add (m 4)))
        (measurable_comp₂ hm (measurable_const.add (m 5)) (((m 5).add (m 4)).add (m 3))))
        measurable_const))

include hM in
theorem abs_catFX_le (f y₀ a b c d e g : ℝ) (i j : Fin 3) (k : Fin 6) :
    |catFX h f y₀ a b c d e g i j k| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  unfold catFX
  split_ifs <;> first | exact hM _ _ | simpa using hM0

/-- The conditional density of `z` integrated against `h(x, ·)`, for the caterpillar. -/
theorem integral_densityZGivenX {f y₀ : ℝ} (x : ℝ) :
    ∫ z in Set.Ioi 0, h x z * densityX f y₀ x * densityZGivenX f y₀ x z =
      densityX f y₀ x * (if x ≤ f + y₀ then expAvg h x
        else expAvg (fun x u => h x (x - (f + y₀) + u)) x) := by
  have hc : ∀ z, h x z * densityX f y₀ x * densityZGivenX f y₀ x z =
      densityX f y₀ x * (h x z * densityZGivenX f y₀ x z) := fun z => by ring
  simp_rw [hc]
  rw [integral_const_mul]
  congr 1
  by_cases hxr : x ≤ f + y₀
  · rw [ite_eq_left hxr, expAvg, integral_expMeasure one_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp only [densityZGivenX, not_lt.2 (le_of_lt hz), hxr, ite_false, ite_true]
    ring_nf
  · rw [ite_eq_right hxr, expAvg, integral_expMeasure one_pos]
    have hxr' : 0 ≤ x - (f + y₀) := by linarith [not_le.1 hxr]
    have hmem := integral_expMeasure_ite_le one_pos hxr' (h x)
    rw [integral_expMeasure one_pos, integral_expMeasure one_pos] at hmem
    have : ∫ z in Set.Ioi 0, h x z * densityZGivenX f y₀ x z =
        exp (x - (f + y₀)) * ∫ z in Set.Ioi 0, 1 * exp (-(1 * z)) *
          (if x - (f + y₀) ≤ z then h x z else 0) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      simp only [densityZGivenX, not_lt.2 (le_of_lt hz), hxr, ite_false]
      by_cases hzx : x - (f + y₀) ≤ z
      · have : x - f - y₀ ≤ z := by linarith
        simp only [this, hzx, ite_true]
        rw [show -z + x - f - y₀ = (x - (f + y₀)) + -(1 * z) by ring, exp_add]
        ring
      · have : ¬ x - f - y₀ ≤ z := by intro h'; exact hzx (by linarith)
        simp [this, hzx]
    rw [this, hmem, ← mul_assoc, ← exp_add]
    simp only [one_mul, add_neg_cancel, exp_zero]

include hm hM in
/-- The left side of the densities of the unbalanced case, in a normal form. -/
theorem integral_catAvg_eq_normal {f y₀ : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y₀) :
    ∫ a, (if a < f then expAvg h a else ∫ c, (if c < y₀ then 1 / 3 * expAvg h (f + c)
        else 1 / 6 * ∫ g, expAvg (shiftedH h (f + y₀)) g ∂expMeasure 6) ∂expMeasure 3)
        ∂expMeasure 1 =
      ∫ a, (if a < f then expAvg h a else 0) ∂expMeasure 1 +
        exp (-f) * (1 / 3 * ∫ c, (if c < y₀ then expAvg h (f + c) else 0) ∂expMeasure 3) +
        exp (-f) * exp (-(3 * y₀)) * (1 / 6 * ∫ g, expAvg (shiftedH h (f + y₀)) g ∂expMeasure 6)
    := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  set E6 := ∫ g, expAvg (shiftedH h (f + y₀)) g ∂expMeasure 6
  have hE : ∀ x, |expAvg h x| ≤ M := abs_expAvg_le hM
  have hmE := measurable_expAvg hm
  -- split the outer integral at `f`
  have h1 : ∀ a, (if a < f then expAvg h a else ∫ c, (if c < y₀ then 1 / 3 * expAvg h (f + c)
      else 1 / 6 * E6) ∂expMeasure 3) = (if a < f then expAvg h a else 0) +
      (if f ≤ a then ∫ c, (if c < y₀ then 1 / 3 * expAvg h (f + c) else 1 / 6 * E6)
        ∂expMeasure 3 else 0) := by
    intro a
    by_cases ha : a < f
    · simp [ha, not_le.2 ha]
    · simp [ha, not_lt.1 ha]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hE 0)
  set J := ∫ c, (if c < y₀ then 1 / 3 * expAvg h (f + c) else 1 / 6 * E6) ∂expMeasure 3
  have i1 : Integrable (fun a => if a < f then expAvg h a else 0) (expMeasure 1) :=
    integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Iio hmE measurable_const)
      (C := M) (fun a => by split_ifs; exacts [hE a, by simpa using hM0])
  have i2 : Integrable (fun a : ℝ => if f ≤ a then J else 0) (expMeasure 1) :=
    integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Ici measurable_const
      measurable_const) (C := |J|) (fun a => by split_ifs <;> simp)
  simp_rw [h1]
  rw [integral_add i1 i2, integral_expMeasure_ite_le one_pos hf (fun _ => J)]
  simp only [integral_const, probReal_univ, one_smul, one_mul]
  -- split the integral over `c` at `y₀`
  have h2 : ∀ c, (if c < y₀ then 1 / 3 * expAvg h (f + c) else 1 / 6 * E6) =
      1 / 3 * (if c < y₀ then expAvg h (f + c) else 0) + (if y₀ ≤ c then 1 / 6 * E6 else 0) := by
    intro c
    by_cases hc : c < y₀
    · simp [hc, not_le.2 hc]
    · simp [hc, not_lt.1 hc]
  have i3 : Integrable (fun c => 1 / 3 * (if c < y₀ then expAvg h (f + c) else 0))
      (expMeasure 3) :=
    (integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Iio
      (hmE.comp (measurable_const.add measurable_id)) measurable_const) (C := M)
      (fun c => by split_ifs; exacts [hE _, by simpa using hM0])).const_mul _
  have i4 : Integrable (fun c : ℝ => if y₀ ≤ c then 1 / 6 * E6 else 0) (expMeasure 3) :=
    integrable_of_measurable_of_abs_le (Measurable.ite measurableSet_Ici measurable_const
      measurable_const) (C := |1 / 6 * E6|) (fun c => by split_ifs <;> simp)
  simp only [J]
  simp_rw [h2]
  rw [integral_add i3 i4, integral_const_mul,
    integral_expMeasure_ite_le (by norm_num) hy (fun _ => 1 / 6 * E6)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

include hm hM in
/-- The right side of the densities of the unbalanced case, in the normal form of the left
side. -/
theorem integral_density_caterpillar_eq_normal {f y₀ : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y₀) :
    ∫ x in Set.Ioi 0, ∫ z in Set.Ioi 0, h x z * densityX f y₀ x * densityZGivenX f y₀ x z =
      ∫ a, (if a < f then expAvg h a else 0) ∂expMeasure 1 +
        exp (-f) * (1 / 3 * ∫ c, (if c < y₀ then expAvg h (f + c) else 0) ∂expMeasure 3) +
        exp (-f) * exp (-(3 * y₀)) * (1 / 6 * ∫ g, expAvg (shiftedH h (f + y₀)) g ∂expMeasure 6)
    := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 3) (by norm_num)
  have := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  have hm' : Measurable (Function.uncurry fun x u => h x (x - (f + y₀) + u)) :=
    hm.comp (measurable_fst.prodMk ((measurable_fst.sub_const _).add measurable_snd))
  set Ψ : ℝ → ℝ := fun x => if x ≤ f + y₀ then expAvg h x
    else expAvg (fun x u => h x (x - (f + y₀) + u)) x with hΨ
  have hΨm : Measurable Ψ := Measurable.ite measurableSet_Iic (measurable_expAvg hm)
    (measurable_expAvg hm')
  have hΨb : ∀ x, |Ψ x| ≤ M := fun x => by
    simp only [hΨ]
    split_ifs
    · exact abs_expAvg_le hM x
    · exact abs_expAvg_le (fun x u => hM _ _) x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hΨb 0)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => integral_densityZGivenX x)]
  -- the three pieces of the density of `x`
  set F1 : ℝ → ℝ := fun x => if x ≤ f then Ψ x else 0
  set F2 : ℝ → ℝ := fun x => if f < x then (if x ≤ f + y₀ then Ψ x else 0) else 0
  set F3 : ℝ → ℝ := fun x => if f + y₀ < x then Ψ x else 0
  have hF1 : Measurable F1 := Measurable.ite measurableSet_Iic hΨm measurable_const
  have hF2 : Measurable F2 := Measurable.ite measurableSet_Ioi
    (Measurable.ite measurableSet_Iic hΨm measurable_const) measurable_const
  have hF3 : Measurable F3 := Measurable.ite measurableSet_Ioi hΨm measurable_const
  have hdec : ∀ x ∈ Set.Ioi (0 : ℝ), densityX f y₀ x * Ψ x =
      exp (-(1 * x) + 0) * F1 x + exp (-(3 * x) + 2 * f) * F2 x +
        exp (-(6 * x) + (5 * f + 3 * y₀)) * F3 x := by
    intro x hx
    simp only [F1, F2, F3, densityX, not_lt.2 (le_of_lt (Set.mem_Ioi.1 hx)), ite_false]
    by_cases h1 : x ≤ f
    · have h1' : ¬ f < x := not_lt.2 h1
      have h2' : x ≤ f + y₀ := by linarith
      have h3' : ¬ f + y₀ < x := not_lt.2 h2'
      simp only [h1, h1', h2', h3', Ψ, ite_true, ite_false, mul_zero, add_zero]
      ring_nf
    · by_cases h2 : x ≤ f + y₀
      · have h1' : f < x := not_le.1 h1
        have h3' : ¬ f + y₀ < x := not_lt.2 h2
        simp only [h1, h1', h2, h3', Ψ, ite_true, ite_false, mul_zero, zero_add, add_zero]
        ring_nf
      · have h1' : f < x := not_le.1 h1
        have h3' : f + y₀ < x := not_le.1 h2
        simp only [h1, h1', h2, h3', Ψ, ite_true, ite_false, mul_zero, zero_add]
        ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hdec]
  have bF1 : ∀ x, |F1 x| ≤ M := fun x => by
    simp only [F1]; split_ifs <;> simp [hΨb, hM0]
  have bF2 : ∀ x, |F2 x| ≤ M := fun x => by
    simp only [F2]; split_ifs <;> simp [hΨb, hM0]
  have bF3 : ∀ x, |F3 x| ≤ M := fun x => by
    simp only [F3]; split_ifs <;> simp [hΨb, hM0]
  have i1 : IntegrableOn (fun x => exp (-(1 * x) + 0) * F1 x) (Set.Ioi 0) :=
    integrableOn_Ioi_exp_mul_of_abs_le one_pos 0 hF1 bF1
  have i2 : IntegrableOn (fun x => exp (-(3 * x) + 2 * f) * F2 x) (Set.Ioi 0) :=
    integrableOn_Ioi_exp_mul_of_abs_le (by norm_num) _ hF2 bF2
  have i3 : IntegrableOn (fun x => exp (-(6 * x) + (5 * f + 3 * y₀)) * F3 x) (Set.Ioi 0) :=
    integrableOn_Ioi_exp_mul_of_abs_le (by norm_num) _ hF3 bF3
  have i12 : IntegrableOn (fun x => exp (-(1 * x) + 0) * F1 x + exp (-(3 * x) + 2 * f) * F2 x)
      (Set.Ioi 0) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2,
    setIntegral_exp_mul_eq_integral_expMeasure one_pos,
    setIntegral_exp_mul_eq_integral_expMeasure (by norm_num : (0 : ℝ) < 3),
    setIntegral_exp_mul_eq_integral_expMeasure (by norm_num : (0 : ℝ) < 6)]
  have e1 : ∫ x, F1 x ∂expMeasure 1 = ∫ a, (if a < f then expAvg h a else 0) ∂expMeasure 1 := by
    refine integral_congr_ae ?_
    filter_upwards [(expMeasure 1).ae_ne f] with x hx
    simp only [F1, Ψ]
    by_cases h1 : x < f
    · have : x ≤ f + y₀ := by linarith
      simp [h1.le, h1, this]
    · have : ¬ x ≤ f := fun h' => h1 (lt_of_le_of_ne h' hx)
      simp [h1, this]
  have e2 : ∫ x, F2 x ∂expMeasure 3 =
      exp (-(3 * f)) * ∫ c, (if c < y₀ then expAvg h (f + c) else 0) ∂expMeasure 3 := by
    have : ∫ x, F2 x ∂expMeasure 3 = ∫ x, (if f ≤ x then (if x ≤ f + y₀ then Ψ x else 0) else 0)
        ∂expMeasure 3 := by
      refine integral_congr_ae ?_
      filter_upwards [(expMeasure 3).ae_ne f] with x hx
      simp only [F2]
      by_cases h1 : f < x
      · simp [h1, h1.le]
      · have : ¬ f ≤ x := fun h' => h1 (lt_of_le_of_ne h' (Ne.symm hx))
        simp [h1, this]
    rw [this, integral_expMeasure_ite_le (by norm_num) hf]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(expMeasure 3).ae_ne y₀] with c hc
    by_cases h1 : c < y₀
    · have : f + c ≤ f + y₀ := by linarith
      simp [h1, this, Ψ]
    · have : ¬ f + c ≤ f + y₀ := fun h' => h1 (lt_of_le_of_ne (by linarith) hc)
      simp [h1, this]
  have e3 : ∫ x, F3 x ∂expMeasure 6 =
      exp (-(6 * (f + y₀))) * ∫ g, expAvg (shiftedH h (f + y₀)) g ∂expMeasure 6 := by
    have : ∫ x, F3 x ∂expMeasure 6 = ∫ x, (if f + y₀ ≤ x then Ψ x else 0) ∂expMeasure 6 := by
      refine integral_congr_ae ?_
      filter_upwards [(expMeasure 6).ae_ne (f + y₀)] with x hx
      simp only [F3]
      by_cases h1 : f + y₀ < x
      · simp [h1, h1.le]
      · have : ¬ f + y₀ ≤ x := fun h' => h1 (lt_of_le_of_ne h' (Ne.symm hx))
        simp [h1, this]
    rw [this, integral_expMeasure_ite_le (by norm_num) (by linarith)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_expMeasure 6] with g hg
    have : ¬ f + y₀ + g ≤ f + y₀ := by linarith
    simp only [Ψ, this, ite_false, expAvg, shiftedH, add_sub_cancel_left]
  rw [e1, e2, e3]
  have k1 : exp (2 * f) * exp (-(3 * f)) = exp (-f) := by rw [← exp_add]; ring_nf
  have k2 : exp (5 * f + 3 * y₀) * exp (-(6 * (f + y₀))) = exp (-f) * exp (-(3 * y₀)) := by
    rw [← exp_add, ← exp_add]; ring_nf
  simp only [exp_zero, div_one, one_mul]
  linear_combination (1 / 3 * ∫ c, (if c < y₀ then expAvg h (f + c) else 0) ∂expMeasure 3) * k1 +
    (1 / 6 * ∫ g, expAvg (shiftedH h (f + y₀)) g ∂expMeasure 6) * k2

include hm in
theorem measurable_balDeep (x₀ y₀ : ℝ) (j : Fin 3) (k : Fin 6) :
    Measurable fun v : Fin 6 → ℝ => balDeep h x₀ y₀ (v 0) (v 1) (v 3) (v 4) (v 5) j k := by
  have m : ∀ n : Fin 6, Measurable fun v : Fin 6 → ℝ => v n := fun n => measurable_pi_apply n
  unfold balDeep
  refine Measurable.ite (measurableSet_lt (m 0) measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt (m 1) measurable_const) measurable_const
      (Measurable.ite (MeasurableSet.const _) (Measurable.ite (MeasurableSet.const _)
        (measurable_comp₂ hm (measurable_const.add (m 5)) ((measurable_const.add (m 5)).add (m 4)))
        (measurable_comp₂ hm (measurable_const.add (m 5))
          (((measurable_const.add (m 5)).add (m 4)).add (m 3)))) measurable_const))

include hM in
theorem abs_balDeep_le (x₀ y₀ a b d e g : ℝ) (j : Fin 3) (k : Fin 6) :
    |balDeep h x₀ y₀ a b d e g j k| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  unfold balDeep
  split_ifs <;> first | exact hM _ _ | simpa using hM0

/-- The right side of the densities of the deep scenario of the balanced tree, computed. -/
theorem integral_density_balanced_deep {x₀ y₀ : ℝ} :
    ∫ x in Set.Ioi x₀, ∫ y in Set.Ioi (y₀ + (x - x₀)),
        h x y * exp (-x₀ - y₀) * exp (-6 * (x - x₀)) * exp (-((y - y₀) - (x - x₀))) =
      exp (-x₀) * exp (-y₀) * (1 / 6 * ∫ g, expAvg (deepH h x₀ y₀) g ∂expMeasure 6) := by
  have hin : ∀ x, ∫ y in Set.Ioi (y₀ + (x - x₀)),
      h x y * exp (-x₀ - y₀) * exp (-6 * (x - x₀)) * exp (-((y - y₀) - (x - x₀))) =
      exp (-x₀ - y₀) * exp (-6 * (x - x₀)) *
        expAvg (fun x u => h x (y₀ + (x - x₀) + u)) x := by
    intro x
    rw [setIntegral_Ioi_eq_add, expAvg, integral_expMeasure one_pos, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [show -((y₀ + (x - x₀) + u - y₀) - (x - x₀)) = -(1 * u) by ring]
    ring
  simp_rw [hin]
  rw [setIntegral_Ioi_eq_add]
  have hg : ∀ g, exp (-x₀ - y₀) * exp (-6 * (x₀ + g - x₀)) *
      expAvg (fun x u => h x (y₀ + (x - x₀) + u)) (x₀ + g) =
      exp (-x₀ - y₀) * (exp (-(6 * g) + 0) * expAvg (deepH h x₀ y₀) g) := by
    intro g
    simp only [expAvg, deepH, add_sub_cancel_left, add_zero]
    ring_nf
  simp_rw [hg]
  rw [integral_const_mul, setIntegral_exp_mul_eq_integral_expMeasure (by norm_num : (0 : ℝ) < 6),
    exp_zero, show -x₀ - y₀ = -x₀ + -y₀ by ring, exp_add]

include hm in
theorem measurable_balShallow (x₀ y₀ : ℝ) (j : Fin 3) :
    Measurable fun v : Fin 6 → ℝ => balShallow h x₀ y₀ (v 0) (v 1) (v 3) (v 4) j := by
  have m : ∀ n : Fin 6, Measurable fun v : Fin 6 → ℝ => v n := fun n => measurable_pi_apply n
  unfold balShallow
  refine Measurable.ite (measurableSet_lt (m 0) measurable_const)
    (Measurable.ite (measurableSet_lt (m 1) measurable_const) (measurable_comp₂ hm (m 0) (m 1))
      (Measurable.ite (MeasurableSet.const _)
        (measurable_comp₂ hm (m 0) (measurable_const.add (m 4)))
        (measurable_comp₂ hm (m 0) ((measurable_const.add (m 4)).add (m 3)))))
    (Measurable.ite (measurableSet_lt (m 1) measurable_const)
      (Measurable.ite (MeasurableSet.const _)
        (measurable_comp₂ hm (measurable_const.add (m 4)) (m 1))
        (measurable_comp₂ hm ((measurable_const.add (m 4)).add (m 3)) (m 1))) measurable_const)

include hM in
theorem abs_balShallow_le (x₀ y₀ a b d e : ℝ) (j : Fin 3) :
    |balShallow h x₀ y₀ a b d e j| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  unfold balShallow
  split_ifs <;> first | exact hM _ _ | simpa using hM0

/-- The right side of the densities of the shallow scenarios of the balanced tree, as an expectation
against two independent exponential laws of rate `1`. -/
theorem integral_density_balanced_shallow {x₀ y₀ : ℝ} :
    ∫ x in Set.Ioi 0, ∫ y in Set.Ioi 0,
        (if x < x₀ ∨ y < y₀ then h x y * exp (-x) * exp (-y) else 0) =
      ∫ a, ∫ b, (if a < x₀ ∨ b < y₀ then h a b else 0) ∂expMeasure 1 ∂expMeasure 1 := by
  rw [integral_expMeasure one_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [integral_expMeasure one_pos, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  split_ifs
  · simp only [one_mul]
    ring
  · simp

end DensityProofs

/-- The integrand of the densities of the unbalanced case, read off the waiting times and the
choices of pairs. -/
theorem cat_coalescesFirst_ae_eq {f y₀ la lb lc ld : ℝ}
    (hS : (caterpillar f y₀ la lb lc ld).IsValid) (h : ℝ → ℝ → ℝ) :
    (fun ω => if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
      h ((caterpillar f y₀ la lb lc ld).heightAB ω) ((caterpillar f y₀ la lb lc ld).heightCD ω)
      else 0) =ᵐ[sourcesLaw]
    fun ω => catFX h f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0) (ω.clock 2 1)
      (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) := by
  have hn : (caterpillar f y₀ la lb lc ld).nodeHeight {2, 3} = f + y₀ := by
    simp +decide [nodeHeight]
  refine ae_posClocks.mono fun ω hω => ?_
  have e1 := coalescesFirst01_of_term (geneTree_caterpillar f y₀ la lb lc ld ω)
    (catTerm_wellTimed hS hω) (catHTree_leafs ..)
  have e2 := caterpillar_mrcaHeight hS hω (P := {0, 1}) (insert_nonempty _ _)
  have e3 := caterpillar_mrcaHeight hS hω (P := {2, 3}) (insert_nonempty _ _)
  obtain ⟨hf, hy, -⟩ := hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
  simp only [heightAB, heightCD, hn, e2, e3]
  rw [if_congr e1 rfl rfl]
  exact cat_fX hf hy h1 h2 h3 h4 h5 h6 _ _ _ h

theorem aestronglyMeasurable_cat_coalescesFirst {f y₀ la lb lc ld : ℝ}
    (hS : (caterpillar f y₀ la lb lc ld).IsValid) {h : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry h)) :
    AEStronglyMeasurable (fun ω =>
      if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
        h ((caterpillar f y₀ la lb lc ld).heightAB ω)
        ((caterpillar f y₀ la lb lc ld).heightCD ω) else 0) sourcesLaw := by
  refine AEStronglyMeasurable.congr ?_ (cat_coalescesFirst_ae_eq hS h).symm
  refine (measurable_from_prod_countable_left fun q => ?_).aestronglyMeasurable
  exact (measurable_catFX hm f y₀ (q.1 1) (q.1 2) (q.2 2)).comp measurable_sixClocks

/-- **The densities of the unbalanced case** (`supp:fX`). For the caterpillar, the joint
(sub)density of the height `x` of `p'` and the height `z` of `r'` above `r`, on the event that `a`
and `b` coalesce first, is `f_X(x) f_{Z|X}(z; x)`: for every bounded measurable `h`,
`E[1{a, b coalesce first} h(x, z)] = ∫∫ h(x, z) f_X(x) f_{Z|X}(z; x) dz dx`. -/
theorem supp_fX_caterpillar {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) (h : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry h)) (hb : ∃ M, ∀ x z, |h x z| ≤ M) :
    ∫ ω, (if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} then h (S.heightAB ω) (S.heightCD ω)
        else 0) ∂sourcesLaw =
      ∫ x in Set.Ioi 0, ∫ z in Set.Ioi 0, h x z * densityX f y₀ x * densityZGivenX f y₀ x z := by
  subst hcat
  obtain ⟨M, hM⟩ := hb
  have hS' := hS
  obtain ⟨hf, hy, -⟩ := hS'
  rw [integral_congr_ae (cat_coalescesFirst_ae_eq hS h)]
  rw [integral_sourcesLaw_coords' (fun a b c d e g i j k => catFX h f y₀ a b c d e g i j k)
    (fun i j k => measurable_catFX hm f y₀ i j k) (abs_catFX_le hM f y₀)]
  simp_rw [pickAvg_catFX]
  rw [integral_catAvg hm hM, integral_catAvg_eq_normal hm hM hf hy,
    integral_density_caterpillar_eq_normal hm hM hf hy]

/-- **The densities of the balanced case, shallow scenarios** (`supp:fX`, the integrands of the
balanced case of Proposition 2). For the balanced tree, on the scenarios `δ₁` and `δ₂` (`a`, `b`
coalesce in `p–r`, or `c`, `d` coalesce in `q–r`) the heights `x` of `p'` above `p` and `y` of `q'`
above `q` have the joint density `e^{-x} e^{-y}`. -/
theorem supp_fX_balanced_shallow {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) (h : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry h)) (hb : ∃ M, ∀ x z, |h x z| ≤ M) :
    ∫ ω, (if S.heightAB ω < x₀ ∨ S.heightCD ω < y₀ then h (S.heightAB ω) (S.heightCD ω) else 0)
        ∂sourcesLaw =
      ∫ x in Set.Ioi 0, ∫ y in Set.Ioi 0,
        (if x < x₀ ∨ y < y₀ then h x y * exp (-x) * exp (-y) else 0) := by
  subst hbal
  obtain ⟨M, hM⟩ := hb
  have hS' := hS
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS'
  have hn : (balanced x₀ y₀ la lb lc ld).nodeHeight {2, 3} = x₀ - y₀ := by
    simp +decide [nodeHeight]
  have hL : ∫ ω, (if (balanced x₀ y₀ la lb lc ld).heightAB ω < x₀ ∨
      (balanced x₀ y₀ la lb lc ld).heightCD ω < y₀ then
      h ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
      else 0) ∂sourcesLaw =
      ∫ ω, (fun a b (_ : ℝ) d e (_ : ℝ) (_ : Fin 3) (j : Fin 3) (_ : Fin 6) =>
        balShallow h x₀ y₀ a b d e j) (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
        (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) ∂sourcesLaw := by
    refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
    have e2 := balanced_mrcaHeight hS hω (P := {0, 1}) (insert_nonempty _ _)
    have e3 := balanced_mrcaHeight hS hω (P := {2, 3}) (insert_nonempty _ _)
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
    simp only [heightAB, heightCD, hn, e2, e3]
    exact bal_shallow hx hy h1 h2 h4 h5 h6 _ _ h
  rw [hL, integral_sourcesLaw_coords' _ (fun i j k => measurable_balShallow hm x₀ y₀ j)
    (fun a b c d e g i j k => abs_balShallow_le hM x₀ y₀ a b d e j)]
  simp_rw [pickAvg_balShallow]
  rw [integral_balShAvg hm hM, integral_shallow_eq hm hM x₀ y₀ hx hy,
    integral_density_balanced_shallow]

/-- The integrand of the densities of the deep scenario of the balanced tree, read off the waiting
times and the choices of pairs. -/
theorem bal_deep_ae_eq {x₀ y₀ la lb lc ld : ℝ} (hS : (balanced x₀ y₀ la lb lc ld).IsValid)
    (h : ℝ → ℝ → ℝ) :
    (fun ω => if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {0, 1} ∧
      x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧ y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω
      then h ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
      else 0) =ᵐ[sourcesLaw]
    fun ω => balDeep h x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
      (ω.pick3 2) (ω.pick4 2) := by
  have hn : (balanced x₀ y₀ la lb lc ld).nodeHeight {2, 3} = x₀ - y₀ := by
    simp +decide [nodeHeight]
  refine ae_posClocks.mono fun ω hω => ?_
  have e1 := coalescesFirst01_of_term (geneTree_balanced x₀ y₀ la lb lc ld ω)
    (balTerm_wellTimed hS hω) (balHTree_leafs ..)
  have e2 := balanced_mrcaHeight hS hω (P := {0, 1}) (insert_nonempty _ _)
  have e3 := balanced_mrcaHeight hS hω (P := {2, 3}) (insert_nonempty _ _)
  obtain ⟨hx, hy, -⟩ := hS
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
  simp only [heightAB, heightCD, hn, e2, e3, e1]
  exact bal_deep hx hy h1 h2 h4 h5 h6 _ _ h

theorem aestronglyMeasurable_bal_deep {x₀ y₀ la lb lc ld : ℝ}
    (hS : (balanced x₀ y₀ la lb lc ld).IsValid) {h : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry h)) :
    AEStronglyMeasurable (fun ω =>
      if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {0, 1} ∧
        x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧
        y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω then
        h ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
      else 0) sourcesLaw := by
  refine AEStronglyMeasurable.congr ?_ (bal_deep_ae_eq hS h).symm
  refine (measurable_from_prod_countable_left fun q => ?_).aestronglyMeasurable
  exact (measurable_balDeep hm x₀ y₀ (q.1 2) (q.2 2)).comp measurable_sixClocks

/-- **The densities of the balanced case, deep scenario** (`supp:fX`, the integrand of `δ₃` in the
balanced case of Proposition 2). For the balanced tree, on the event that no coalescence happens
below the root and `a`, `b` coalesce first, the heights `x` of `p'` above `p` and `y` of `q'` above
`q` have the joint density `e^{-x₀} e^{-y₀} e^{-6(x - x₀)} e^{-((y - y₀) - (x - x₀))}` on
`x₀ ≤ x`, `y - y₀ ≥ x - x₀` (the paper's integrand is twice this: the case where `c`, `d`
coalesce first is symmetric). -/
theorem supp_fX_balanced_deep {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) (h : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry h)) (hb : ∃ M, ∀ x z, |h x z| ≤ M) :
    ∫ ω, (if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} ∧ x₀ ≤ S.heightAB ω ∧
          y₀ ≤ S.heightCD ω then h (S.heightAB ω) (S.heightCD ω) else 0) ∂sourcesLaw =
      ∫ x in Set.Ioi x₀, ∫ y in Set.Ioi (y₀ + (x - x₀)),
        h x y * exp (-x₀ - y₀) * exp (-6 * (x - x₀)) * exp (-((y - y₀) - (x - x₀))) := by
  subst hbal
  obtain ⟨M, hM⟩ := hb
  have hS' := hS
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS'
  have hn : (balanced x₀ y₀ la lb lc ld).nodeHeight {2, 3} = x₀ - y₀ := by
    simp +decide [nodeHeight]
  have hL : ∫ ω, (if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {0, 1} ∧
      x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧ y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω
      then h ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
      else 0) ∂sourcesLaw =
      ∫ ω, (fun a b (_ : ℝ) d e g (_ : Fin 3) (j : Fin 3) (k : Fin 6) =>
        balDeep h x₀ y₀ a b d e g j k) (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
        (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) ∂sourcesLaw := by
    refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
    have e1 := coalescesFirst01_of_term (geneTree_balanced x₀ y₀ la lb lc ld ω)
      (balTerm_wellTimed hS hω) (balHTree_leafs ..)
    have e2 := balanced_mrcaHeight hS hω (P := {0, 1}) (insert_nonempty _ _)
    have e3 := balanced_mrcaHeight hS hω (P := {2, 3}) (insert_nonempty _ _)
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
    simp only [heightAB, heightCD, hn, e2, e3, e1]
    exact bal_deep hx hy h1 h2 h4 h5 h6 _ _ h
  rw [hL, integral_sourcesLaw_coords' _ (fun i j k => measurable_balDeep hm x₀ y₀ j k)
    (fun a b c d e g i j k => abs_balDeep_le hM x₀ y₀ a b d e g j k)]
  simp_rw [pickAvg_balDeep]
  rw [integral_balDeepAvg hm hM x₀ y₀ hx hy, integral_density_balanced_deep]

/-! ### Symmetry and equations (11)-(14) -/

/-- **The two alternative topologies have the same law** (the "w.l.o.g." of the supplement's
unbalanced case). Under the naive model, `(w_G(ab|cd), w_G(ac|bd))` and `(w_G(ab|cd), w_G(ad|bc))`
have the same joint law, for both shapes: `a` and `b` are exchangeable once they have not
coalesced below `q` (caterpillar) or `r` (balanced tree). -/
theorem alternatives_identDistrib (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ}
    :
    IdentDistrib
      (fun ω => ((S.naiveGeneTree lam ω).weightLength quartetABCD,
        (S.naiveGeneTree lam ω).weightLength quartetACBD))
      (fun ω => ((S.naiveGeneTree lam ω).weightLength quartetABCD,
        (S.naiveGeneTree lam ω).weightLength quartetADBC)) sourcesLaw sourcesLaw := by
  -- relabelling `a ↔ b` exchanges the gene trees with topologies `ac|bd` and `ad|bc`, with the
  -- same length weights, and keeps the length weight of `ab|cd`
  have key : ∀ ω, PosClocks ω →
      ((S.naiveGeneTree lam (permPicks swapThree swapFour ω)).weightLength quartetABCD,
        (S.naiveGeneTree lam (permPicks swapThree swapFour ω)).weightLength quartetACBD) =
      ((S.naiveGeneTree lam ω).weightLength quartetABCD,
        (S.naiveGeneTree lam ω).weightLength quartetADBC) := by
    intro ω hω
    have e1 := naiveW_eq_weight hS (posClocks_permPicks (π₃ := swapThree) (π₄ := swapFour) hω) lam
    have e2 := weight_acbd_eq_weight hS
      (posClocks_permPicks (π₃ := swapThree) (π₄ := swapFour) hω) lam
    have e3 := naiveW_eq_weight hS hω lam
    have e4 := weight_adbc_eq_weight hS hω lam
    simp only [naiveW] at e1 e3
    rw [e1, e2, e3, e4]
    cases S with
    | caterpillar f y₀ la lb lc ld =>
      obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hS
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
      obtain ⟨k1, k2⟩ := cat_swap (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4
        h5 h6 (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) lam
      simp only [term, leafH]
      rw [catTerm_permPicks, k1, k2]
      rfl
    | balanced x₀ y₀ la lb lc ld =>
      obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS
      obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
      obtain ⟨k1, k2⟩ := bal_swap (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
        (ω.pick3 2) (ω.pick4 2) lam
      simp only [term, leafH]
      rw [balTerm_permPicks, k1, k2]
      rfl
  have hX : AEMeasurable (fun ω => ((S.naiveGeneTree lam ω).weightLength quartetABCD,
      (S.naiveGeneTree lam ω).weightLength quartetACBD)) sourcesLaw :=
    (aestronglyMeasurable_naiveW hS lam).aemeasurable.prodMk
      (aestronglyMeasurable_weight_acbd hS lam).aemeasurable
  have hY : AEMeasurable (fun ω => ((S.naiveGeneTree lam ω).weightLength quartetABCD,
      (S.naiveGeneTree lam ω).weightLength quartetADBC)) sourcesLaw :=
    (aestronglyMeasurable_naiveW hS lam).aemeasurable.prodMk
      (aestronglyMeasurable_weight_adbc hS lam).aemeasurable
  refine ⟨hX, hY, ?_⟩
  rw [Measure.map_congr (ae_posClocks.mono fun ω hω => (key ω hω).symm)]
  have hmp' := measurePreserving_permPicks involutive_swapThree involutive_swapFour
  have h2 := AEMeasurable.map_map_of_aemeasurable (μ := sourcesLaw)
    (f := permPicks swapThree swapFour) (hmp'.map_eq.symm ▸ hX) hmp'.measurable.aemeasurable
  rw [hmp'.map_eq] at h2
  exact h2

/-- **Symmetry of the deep scenarios, unbalanced case** (`supp:sym`). For the caterpillar, only
the scenarios `δ₂`, `δ₃` have deep coalescences, and the three topologies are exchangeable under
them: `E[w_G(ac|bd)] = E[(δ₂ + δ₃) w_G(ab|cd)]` and `E[w_G²(ac|bd)] = E[(δ₂ + δ₃) w_G²(ab|cd)]`
(naive model). -/
theorem supp_sym_caterpillar {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} :
    ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw =
        ∫ ω, (S.scenarioIndicator 2 ω + S.scenarioIndicator 3 ω) * S.naiveW lam ω ∂sourcesLaw ∧
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 ∂sourcesLaw =
        ∫ ω, (S.scenarioIndicator 2 ω + S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2
          ∂sourcesLaw := by
  subst hcat
  have hmp : MeasurePreserving (permPicksEquiv involutive_symThree involutive_symFour)
      sourcesLaw sourcesLaw := measurePreserving_permPicks involutive_symThree involutive_symFour
  -- relabelling `b ↔ c` maps the gene trees of the deep scenarios with topology `ab|cd` to those
  -- with topology `ac|bd`, with the same length weights
  have key : ∀ ω, PosClocks ω →
      ((caterpillar f y₀ la lb lc ld).naiveGeneTree lam
          (permPicks symThree symFour ω)).weightLength quartetACBD =
        ((caterpillar f y₀ la lb lc ld).scenarioIndicator 2 ω +
          (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 ω) *
          (caterpillar f y₀ la lb lc ld).naiveW lam ω := by
    intro ω hω
    rw [caterpillar_weight_acbd hS (posClocks_permPicks hω), catTerm_permPicks,
      caterpillar_naiveW hS hω, caterpillar_scenarioIndicator hS hω,
      caterpillar_scenarioIndicator hS hω]
    obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hS
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
    rw [cat_sym hf hy h1 h2 h3 h4 h5 h6 (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) lam,
      ite_scenario_two_add_three]
    simp only [catTerm]
    by_cases hm : f ≤ (catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
      (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)).mrca
        (catLeafHeight f y₀ la lb lc ld) {0, 1} <;> simp [hm]
  constructor
  · rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
    beta_reduce
    rw [coe_permPicksEquiv, key ω hω]
  · rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
    beta_reduce
    rw [coe_permPicksEquiv, key ω hω, mul_pow]
    congr 1
    have h22 := (caterpillar f y₀ la lb lc ld).scenarioIndicator_mul_self 2 ω
    have h33 := (caterpillar f y₀ la lb lc ld).scenarioIndicator_mul_self 3 ω
    have h23 := (caterpillar f y₀ la lb lc ld).scenarioIndicator_mul_of_ne (by norm_num : 2 ≠ 3) ω
    linear_combination h22 + h33 + 2 * h23

/-- **Symmetry of the deep scenario, balanced case** (`supp:sym`). For the balanced tree, only the
scenario `δ₃` has deep coalescences: `E[w_G(ac|bd)] = E[δ₃ w_G(ab|cd)]` and
`E[w_G²(ac|bd)] = E[δ₃ w_G²(ab|cd)]` (naive model). -/
theorem supp_sym_balanced {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} :
    ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw =
        ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ∂sourcesLaw ∧
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 ∂sourcesLaw =
        ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw := by
  subst hbal
  have hmp : MeasurePreserving (permPicksEquiv involutive_symThree involutive_symFour)
      sourcesLaw sourcesLaw := measurePreserving_permPicks involutive_symThree involutive_symFour
  -- relabelling `b ↔ c` maps the gene trees of the deep scenario with topology `ab|cd` to those
  -- with topology `ac|bd`, with the same length weights
  have key : ∀ ω, PosClocks ω →
      ((balanced x₀ y₀ la lb lc ld).naiveGeneTree lam
          (permPicks symThree symFour ω)).weightLength quartetACBD =
        (balanced x₀ y₀ la lb lc ld).scenarioIndicator 3 ω *
          (balanced x₀ y₀ la lb lc ld).naiveW lam ω := by
    intro ω hω
    rw [balanced_weight_acbd hS (posClocks_permPicks hω), balTerm_permPicks,
      balanced_naiveW hS hω, balanced_scenarioIndicator hS hω, ite_scenario_three]
    obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
    rw [bal_sym hx hy h1 h2 h4 h5 h6 (ω.pick3 2) (ω.pick4 2) lam]
    simp only [balTerm]
    by_cases hm : x₀ ≤ (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
        (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
      y₀ ≤ (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
        (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} -
          (x₀ - y₀) <;> simp [hm]
  constructor
  · rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
    beta_reduce
    rw [coe_permPicksEquiv, key ω hω]
  · rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
    beta_reduce
    rw [coe_permPicksEquiv, key ω hω, mul_pow, pow_two (scenarioIndicator _ 3 ω),
      scenarioIndicator_mul_self]

/-- `X_G = w_G(ab|cd) - w_G(ac|bd)` under the naive model. -/
theorem naiveX_eq (S : QuartetSpeciesTree) (lam : ℝ) (ω : Sources) :
    S.naiveX lam ω = S.naiveW lam ω - (S.naiveGeneTree lam ω).weightLength quartetACBD := rfl

/-- `E[X_G] = E[w_G(ab|cd)] - E[c w_G(ab|cd)]` when `E[w_G(ac|bd)] = E[c w_G(ab|cd)]`, for a
combination `c` of the scenario indicators. -/
theorem integral_naiveX_eq_of {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam)
    {c₁ c₂ c₃ : ℝ}
    (hsym : ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw =
      ∫ ω, (c₁ * S.scenarioIndicator 1 ω + c₂ * S.scenarioIndicator 2 ω +
        c₃ * S.scenarioIndicator 3 ω) * S.naiveW lam ω ∂sourcesLaw) :
    ∫ ω, S.naiveX lam ω ∂sourcesLaw =
      ∫ ω, ((1 - c₁) * S.scenarioIndicator 1 ω + (1 - c₂) * S.scenarioIndicator 2 ω +
        (1 - c₃) * S.scenarioIndicator 3 ω) * S.naiveW lam ω ∂sourcesLaw := by
  have hw : Integrable (fun ω => S.naiveW lam ω) sourcesLaw := by
    simpa using integrable_naiveW_pow hS hlam 1
  simp only [naiveX_eq]
  rw [integral_sub hw (by simpa using integrable_weight_acbd_pow hS hlam 1), hsym,
    ← integral_sub hw (by simpa using integrable_scenario_mul_naiveW hS hlam c₁ c₂ c₃ 1)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have := S.scenarioIndicator_sum ω
  simp only
  linear_combination (-S.naiveW lam ω) * this

/-- `Var[X_G] = E[(1 + c) w_G²(ab|cd)] - E[X_G]²` when `E[w_G²(ac|bd)] = E[c w_G²(ab|cd)]`, for a
combination `c` of the scenario indicators. -/
theorem variance_naiveX_eq_of {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) {c₁ c₂ c₃ : ℝ}
    (hsym : ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 ∂sourcesLaw =
      ∫ ω, (c₁ * S.scenarioIndicator 1 ω + c₂ * S.scenarioIndicator 2 ω +
        c₃ * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2 ∂sourcesLaw) :
    variance (S.naiveX lam) sourcesLaw =
      ∫ ω, ((1 + c₁) * S.scenarioIndicator 1 ω + (1 + c₂) * S.scenarioIndicator 2 ω +
        (1 + c₃) * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2 ∂sourcesLaw -
        (∫ ω, S.naiveX lam ω ∂sourcesLaw) ^ 2 := by
  have hXm : AEStronglyMeasurable (S.naiveX lam) sourcesLaw :=
    (aestronglyMeasurable_naiveW hS lam).sub (aestronglyMeasurable_weight_acbd hS lam)
  have hX : MemLp (S.naiveX lam) 2 sourcesLaw := by
    refine MemLp.of_bound hXm 2 ?_
    filter_upwards [ae_abs_naiveW_le hS hlam, ae_abs_weight_acbd_le hS hlam] with ω h1 h2
    rw [naiveX_eq, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith)
  rw [variance_eq_sub hX]
  congr 1
  have h2 : ∫ ω, (S.naiveX lam ^ 2) ω ∂sourcesLaw = ∫ ω, (S.naiveW lam ω ^ 2 +
      (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2) ∂sourcesLaw := by
    refine integral_congr_ae ((ae_naiveW_mul_weight_acbd hS lam).mono fun ω h => ?_)
    simp only [Pi.pow_apply, naiveX_eq]
    linear_combination (-2) * h
  rw [h2, integral_add (integrable_naiveW_pow hS hlam 2) (integrable_weight_acbd_pow hS hlam 2),
    hsym, ← integral_add (integrable_naiveW_pow hS hlam 2)
      (integrable_scenario_mul_naiveW hS hlam c₁ c₂ c₃ 2)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have := S.scenarioIndicator_sum ω
  simp only
  linear_combination (-S.naiveW lam ω ^ 2) * this

/-- **Equation (11)** (`eq:11`): for the caterpillar, `E[X_G] = E[δ₁ w_G(ab|cd)]` (naive
model). -/
theorem eq11 {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ∂sourcesLaw =
      ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ∂sourcesLaw := by
  rw [integral_naiveX_eq_of hS hlam (c₁ := 0) (c₂ := 1) (c₃ := 1) (by
    rw [(supp_sym_caterpillar S hcat hS).1]
    simp only [zero_mul, zero_add, one_mul])]
  simp only [sub_zero, one_mul, sub_self, zero_mul, add_zero]

/-- **Equation (12)** (`eq:12`): for the caterpillar,
`Var[X_G] = E[(δ₁ + 2δ₂ + 2δ₃) w_G²(ab|cd)] - E²[X_G]` (naive model). -/
theorem eq12 {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    variance (S.naiveX lam) sourcesLaw =
      ∫ ω, (S.scenarioIndicator 1 ω + 2 * S.scenarioIndicator 2 ω +
          2 * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2 ∂sourcesLaw -
        (∫ ω, S.naiveX lam ω ∂sourcesLaw) ^ 2 := by
  rw [variance_naiveX_eq_of hS hlam (c₁ := 0) (c₂ := 1) (c₃ := 1) (by
    rw [(supp_sym_caterpillar S hcat hS).2]
    simp only [zero_mul, zero_add, one_mul])]
  norm_num

/-- **Equation (13)** (`eq:13`): for the balanced tree, `E[X_G] = E[(δ₁ + δ₂) w_G(ab|cd)]` (naive
model). -/
theorem eq13 {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ∂sourcesLaw =
      ∫ ω, (S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω) * S.naiveW lam ω ∂sourcesLaw := by
  rw [integral_naiveX_eq_of hS hlam (c₁ := 0) (c₂ := 0) (c₃ := 1) (by
    rw [(supp_sym_balanced S hbal hS).1]
    simp only [zero_mul, zero_add, one_mul])]
  simp only [sub_zero, one_mul, sub_self, zero_mul, add_zero]

/-- **Equation (14)** (`eq:14`): for the balanced tree,
`Var[X_G] = E[(δ₁ + δ₂ + 2δ₃) w_G²(ab|cd)] - E²[X_G]` (naive model). -/
theorem eq14 {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    variance (S.naiveX lam) sourcesLaw =
      ∫ ω, (S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω +
          2 * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2 ∂sourcesLaw -
        (∫ ω, S.naiveX lam ω ∂sourcesLaw) ^ 2 := by
  rw [variance_naiveX_eq_of hS hlam (c₁ := 0) (c₂ := 0) (c₃ := 1) (by
    rw [(supp_sym_balanced S hbal hS).2]
    simp only [zero_mul, zero_add, one_mul])]
  norm_num

/-! ### The closed forms (`supp:prop2:integrals`) -/

/-- The powers of the length weight of `ab|cd` read off a term. -/
theorem HTree.weight_pow (T : HTree) (h : Fin 4 → ℝ) (lam : ℝ) {m : ℕ} (hm : m ≠ 0) :
    T.weight h lam 0 1 2 3 ^ m = if {0, 1} ∈ T.clusters ∨ {2, 3} ∈ T.clusters then
      exp (-(m * lam * ((2 * T.mrca h {0, 1} - h 0 - h 1) + (2 * T.mrca h {2, 3} - h 2 - h 3))))
      else 0 := by
  unfold HTree.weight
  split_ifs
  · rw [mul_one, ← Real.exp_natCast_mul]
    ring_nf
  · simp [hm]

/-- The case analysis of `cat_scenario_mul_pow`, on the height `x` of the ancestor of `a, b`, the
height `y` of that of `c, d`, and which pair coalesces first (`A`: `a, b`; `B`: `c, d`; `D`: the
gene tree displays `ab|cd`). -/
theorem scenario_cases_caterpillar {f y₀ x y κ L : ℝ} {A B D : Prop} [Decidable A] [Decidable B]
    [Decidable D] (hy : 0 ≤ y₀) (hD : D ↔ A ∨ B) (hAB : ¬ (A ∧ B))
    (hB : B → f + y₀ ≤ x) (hA : x < f → A) (hx : 0 < x) (hz : f + y₀ < y) :
    (if (if x < f then 1 else if x < f + y₀ then 2 else 3) = 1 then (1 : ℝ) else 0) *
        (if D then exp (-(κ * (2 * x + 2 * (y - (f + y₀)) + L))) else 0) =
      (if A then expH (fun x => 0 ≤ x ∧ x < f) κ L x (y - (f + y₀)) else 0) ∧
    (if (if x < f then 1 else if x < f + y₀ then 2 else 3) = 2 then (1 : ℝ) else 0) *
        (if D then exp (-(κ * (2 * x + 2 * (y - (f + y₀)) + L))) else 0) =
      (if A then expH (fun x => f ≤ x ∧ x < f + y₀) κ L x (y - (f + y₀)) else 0) ∧
    (if (if x < f then 1 else if x < f + y₀ then 2 else 3) = 3 then (1 : ℝ) else 0) *
        (if D then exp (-(κ * (2 * x + 2 * (y - (f + y₀)) + L))) else 0) =
      (if A then expH (fun x => f + y₀ ≤ x) κ L x (y - (f + y₀)) else 0) +
        (if B then expH (fun x => f + y₀ ≤ x) κ L x (y - (f + y₀)) else 0) := by
  have hz' : 0 ≤ y - (f + y₀) := by linarith
  unfold expH
  refine ⟨?_, ?_, ?_⟩
  · by_cases hxf : x < f
    · have hA' := hA hxf
      have hD' : D := hD.2 (Or.inl hA')
      simp [hxf, hA', hD', hx.le, hz']
    · by_cases hxr : x < f + y₀ <;> simp [hxf, hxr]
  · by_cases hxf : x < f
    · simp [hxf, not_le.2 hxf]
    · by_cases hxr : x < f + y₀
      · have hBn : ¬ B := fun hb => absurd (hB hb) (not_le.2 hxr)
        have hDA : D ↔ A := ⟨fun d => (hD.1 d).resolve_right hBn, fun a => hD.2 (Or.inl a)⟩
        by_cases ha : A
        · simp [hxf, hxr, ha, hDA.2 ha, not_lt.1 hxf, hz']
        · have : ¬ D := fun d => ha (hDA.1 d)
          simp [hxf, hxr, ha, this]
      · simp [hxf, hxr]
  · by_cases hxr : x < f + y₀
    · by_cases hxf : x < f
      · simp [hxf, not_le.2 hxr]
      · simp [hxf, hxr, not_le.2 hxr]
    · have hxf : ¬ x < f := fun h' => hxr (by linarith)
      have hxr' : f + y₀ ≤ x := not_lt.1 hxr
      by_cases ha : A
      · have hb : ¬ B := fun hb => hAB ⟨ha, hb⟩
        simp [hxf, hxr, ha, hb, hD.2 (Or.inl ha), hxr', hz']
      · by_cases hb : B
        · simp [hxf, hxr, ha, hb, hD.2 (Or.inr hb), hxr', hz']
        · have : ¬ D := fun d => (hD.1 d).elim ha hb
          simp [hxf, hxr, ha, hb, this]

/-- **The scenarios of the caterpillar and the length weight**: `δ_i w_G^m(ab|cd)` is the
integrand of the densities (`a`, `b` coalesce first) on the range of the height `x` of the
scenario, plus, for the third scenario, the same with `c`, `d` coalescing first. -/
theorem cat_scenario_mul_pow {f y₀ la lb lc ld : ℝ} (hS : (caterpillar f y₀ la lb lc ld).IsValid)
    {ω : Sources} (hω : PosClocks ω) (lam : ℝ) {m : ℕ} (hm0 : m ≠ 0) :
    (caterpillar f y₀ la lb lc ld).scenarioIndicator 1 ω *
        (caterpillar f y₀ la lb lc ld).naiveW lam ω ^ m =
      (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
        expH (fun x => 0 ≤ x ∧ x < f) (m * lam) (caterpillar f y₀ la lb lc ld).L
          ((caterpillar f y₀ la lb lc ld).heightAB ω) ((caterpillar f y₀ la lb lc ld).heightCD ω)
        else 0) ∧
    (caterpillar f y₀ la lb lc ld).scenarioIndicator 2 ω *
        (caterpillar f y₀ la lb lc ld).naiveW lam ω ^ m =
      (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
        expH (fun x => f ≤ x ∧ x < f + y₀) (m * lam) (caterpillar f y₀ la lb lc ld).L
          ((caterpillar f y₀ la lb lc ld).heightAB ω) ((caterpillar f y₀ la lb lc ld).heightCD ω)
        else 0) ∧
    (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 ω *
        (caterpillar f y₀ la lb lc ld).naiveW lam ω ^ m =
      (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
        expH (fun x => f + y₀ ≤ x) (m * lam) (caterpillar f y₀ la lb lc ld).L
          ((caterpillar f y₀ la lb lc ld).heightAB ω) ((caterpillar f y₀ la lb lc ld).heightCD ω)
        else 0) +
      (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {2, 3} then
        expH (fun x => f + y₀ ≤ x) (m * lam) (caterpillar f y₀ la lb lc ld).L
          ((caterpillar f y₀ la lb lc ld).heightAB ω) ((caterpillar f y₀ la lb lc ld).heightCD ω)
        else 0) := by
  have hn : (caterpillar f y₀ la lb lc ld).nodeHeight {2, 3} = f + y₀ := by
    simp +decide [nodeHeight]
  have hG := geneTree_caterpillar f y₀ la lb lc ld ω
  have hT := catTerm_wellTimed hS hω
  have hl := catHTree_leafs f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
    (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  rw [caterpillar_scenarioIndicator hS hω, caterpillar_scenarioIndicator hS hω,
    caterpillar_scenarioIndicator hS hω, caterpillar_naiveW hS hω, HTree.weight_pow _ _ _ hm0,
    coalescesFirst01_of_term hG hT hl, coalescesFirst23_of_term hG hT hl]
  simp only [heightAB, heightCD, hn, caterpillar_mrcaHeight hS hω (insert_nonempty _ _)]
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
  have hD := cat_displays_abcd (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4 h5 h6
    (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  have hAB := cat_not_both (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4 h5 h6
    (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  have hB := cat_coalFirst23_le (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4 h5
    h6 (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  have hA := cat_coalFirst01_of_lt (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4
    h5 h6 (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  have hx := cat_mrca01_pos (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4 h5 h6
    (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  have hz := cat_mrca23_gt (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4 h5 h6
    (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  simp only [catTerm] at *
  have hc : ∀ x y : ℝ, (2 * x - catLeafHeight f y₀ la lb lc ld 0 - catLeafHeight f y₀ la lb lc ld 1)
      + (2 * y - catLeafHeight f y₀ la lb lc ld 2 - catLeafHeight f y₀ la lb lc ld 3) =
      2 * x + 2 * (y - (f + y₀)) + (caterpillar f y₀ la lb lc ld).L := by
    intro x y
    simp only [catLeafHeight, QuartetSpeciesTree.L]
    simp
    ring
  rw [hc]
  exact scenario_cases_caterpillar hy hD hAB hB hA hx hz

/-- **The symmetry of the third scenario of the caterpillar** ("either `p'` or `q'` must be the
lowest point of coalescence, and by symmetry the two cases must have the same PDFs"): exchanging
the first coalescing pairs `ab ↔ cd` among four lineages above the root. -/
theorem cat_deep_symm {f y₀ la lb lc ld : ℝ} (hS : (caterpillar f y₀ la lb lc ld).IsValid)
    (κ L : ℝ) :
    ∫ ω, (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {2, 3} then
      expH (fun x => f + y₀ ≤ x) κ L ((caterpillar f y₀ la lb lc ld).heightAB ω)
        ((caterpillar f y₀ la lb lc ld).heightCD ω) else 0) ∂sourcesLaw =
    ∫ ω, (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
      expH (fun x => f + y₀ ≤ x) κ L ((caterpillar f y₀ la lb lc ld).heightAB ω)
        ((caterpillar f y₀ la lb lc ld).heightCD ω) else 0) ∂sourcesLaw := by
  have hmp : MeasurePreserving (permPicksEquiv involutive_id_three involutive_rhoFour)
      sourcesLaw sourcesLaw :=
    measurePreserving_permPicks involutive_id_three involutive_rhoFour
  have hn : (caterpillar f y₀ la lb lc ld).nodeHeight {2, 3} = f + y₀ := by
    simp +decide [nodeHeight]
  -- both integrands, read off the terms
  have key : ∀ ω, PosClocks ω →
      (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {2, 3} then
        expH (fun x => f + y₀ ≤ x) κ L ((caterpillar f y₀ la lb lc ld).heightAB ω)
          ((caterpillar f y₀ la lb lc ld).heightCD ω) else 0) =
      (if (catTerm f y₀ ω).CoalFirst (catLeafHeight f y₀ la lb lc ld) 2 3 0 1 ∧
        f + y₀ ≤ (catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} then
        (fun s => exp (-(κ * (2 * s - 2 * (f + y₀) + L))))
          ((catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} +
            (catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {2, 3}) else 0) ∧
      (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
        expH (fun x => f + y₀ ≤ x) κ L ((caterpillar f y₀ la lb lc ld).heightAB ω)
          ((caterpillar f y₀ la lb lc ld).heightCD ω) else 0) =
      (if (catTerm f y₀ ω).CoalFirst (catLeafHeight f y₀ la lb lc ld) 0 1 2 3 ∧
        f + y₀ ≤ (catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} then
        (fun s => exp (-(κ * (2 * s - 2 * (f + y₀) + L))))
          ((catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} +
            (catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {2, 3}) else 0) := by
    intro ω hω
    have hG := geneTree_caterpillar f y₀ la lb lc ld ω
    have hT := catTerm_wellTimed hS hω
    have hl := catHTree_leafs f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
      (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
    rw [coalescesFirst01_of_term hG hT hl, coalescesFirst23_of_term hG hT hl]
    simp only [heightAB, heightCD, hn, caterpillar_mrcaHeight hS hω (insert_nonempty _ _)]
    obtain ⟨hf, hy, -⟩ := hS
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
    have hz := cat_mrca23_gt (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4 h5 h6
      (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
    simp only [catTerm] at *
    have hz' : 0 ≤ (catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
      (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)).mrca
        (catLeafHeight f y₀ la lb lc ld) {2, 3} - (f + y₀) := by linarith
    unfold expH
    simp only [hz', and_true]
    constructor
    · by_cases hA : (catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
          (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)).CoalFirst
          (catLeafHeight f y₀ la lb lc ld) 2 3 0 1
      · by_cases hB : f + y₀ ≤ (catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1)
          (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)).mrca
          (catLeafHeight f y₀ la lb lc ld) {0, 1}
        · simp only [hA, hB, and_self, ite_true]
          congr 1
          ring
        · simp [hA, hB]
      · simp [hA]
    · by_cases hA : (catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
          (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)).CoalFirst
          (catLeafHeight f y₀ la lb lc ld) 0 1 2 3
      · by_cases hB : f + y₀ ≤ (catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1)
          (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)).mrca
          (catLeafHeight f y₀ la lb lc ld) {0, 1}
        · simp only [hA, hB, and_self, ite_true]
          congr 1
          ring
        · simp [hA, hB]
      · simp [hA]
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
  beta_reduce
  rw [coe_permPicksEquiv, (key _ (posClocks_permPicks hω)).1, (key ω hω).2, catTerm_permPicks]
  obtain ⟨hf, hy, -⟩ := hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
  exact cat_rho (la := la) (lb := lb) (lc := lc) (ld := ld) hf hy h1 h2 h3 h4 h5 h6
    (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) (fun s => exp (-(κ * (2 * s - 2 * (f + y₀) + L))))

/-- **The expectations of the unbalanced case** (`supp:prop2:integrals`, pp. 32-33), naive model,
caterpillar, with `L = la + lb + lc + y₀ + ld`:
* `E[δ₁ w] = e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)²`;
* `E[δ₁ w²] = e^{-2λL}(1 - e^{-(1+4λ)f})/(1+4λ)²` (the paper bounds it by `E[δ₁ w] = O(f)`);
* `E[δ₂ w²] = (1 - e^{-(3+4λ)y₀}) e^{-(1+4λ)f - 2λL}/((1+4λ)(3+4λ))`;
* `E[δ₃ w²] = e^{-(1+4λ)f - (3+4λ)y₀ - 2λL}/((3+4λ)(1+4λ))`. -/
theorem integrals_caterpillar {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ∂sourcesLaw =
        exp (-lam * S.L) * (1 - exp (-(1 + 2 * lam) * f)) / (1 + 2 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-2 * lam * S.L) * (1 - exp (-(1 + 4 * lam) * f)) / (1 + 4 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 2 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        (1 - exp (-(3 + 4 * lam) * y₀)) * exp (-(1 + 4 * lam) * f - 2 * lam * S.L) /
          ((1 + 4 * lam) * (3 + 4 * lam)) ∧
      ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-(1 + 4 * lam) * f - (3 + 4 * lam) * y₀ - 2 * lam * S.L) /
          ((3 + 4 * lam) * (1 + 4 * lam)) := by
  subst hcat
  have hS' := hS
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hS'
  have hL : 0 ≤ (caterpillar f y₀ la lb lc ld).L := by
    simp only [QuartetSpeciesTree.L]; linarith
  -- the expectation of the density integrand of a power of the length weight
  have hE : ∀ (P : ℝ → Prop) [DecidablePred P], MeasurableSet {x | P x} → (∀ x, P x → 0 ≤ x) →
      ∀ κ : ℝ, 0 ≤ κ →
      ∫ ω, (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
        expH P κ (caterpillar f y₀ la lb lc ld).L ((caterpillar f y₀ la lb lc ld).heightAB ω)
          ((caterpillar f y₀ la lb lc ld).heightCD ω) else 0) ∂sourcesLaw =
      ∫ a, (if a < f then expAvg (expH P κ (caterpillar f y₀ la lb lc ld).L) a else 0)
          ∂expMeasure 1 +
        exp (-f) * (1 / 3 * ∫ c, (if c < y₀ then
          expAvg (expH P κ (caterpillar f y₀ la lb lc ld).L) (f + c) else 0) ∂expMeasure 3) +
        exp (-f) * exp (-(3 * y₀)) * (1 / 6 * ∫ g, expAvg (shiftedH
          (expH P κ (caterpillar f y₀ la lb lc ld).L) (f + y₀)) g ∂expMeasure 6) := by
    intro P _ hPm hP0 κ hκ
    rw [supp_fX_caterpillar _ rfl hS _ (measurable_expH hPm) ⟨1, abs_expH_le hκ hL hP0⟩,
      integral_density_caterpillar_eq_normal (measurable_expH hPm) (abs_expH_le hκ hL hP0) hf hy]
  have m1 : MeasurableSet {x : ℝ | 0 ≤ x ∧ x < f} := measurableSet_Ici.inter measurableSet_Iio
  have m2 : MeasurableSet {x : ℝ | f ≤ x ∧ x < f + y₀} := measurableSet_Ici.inter measurableSet_Iio
  have m3 : MeasurableSet {x : ℝ | f + y₀ ≤ x} := measurableSet_Ici
  have p1 : ∀ x : ℝ, 0 ≤ x ∧ x < f → 0 ≤ x := fun x h => h.1
  have p2 : ∀ x : ℝ, f ≤ x ∧ x < f + y₀ → 0 ≤ x := fun x h => by linarith [h.1]
  have p3 : ∀ x : ℝ, f + y₀ ≤ x → 0 ≤ x := fun x h => by linarith
  have hκ1 : (0 : ℝ) ≤ (1 : ℕ) * lam := by simp [hlam]
  have hκ2 : (0 : ℝ) ≤ (2 : ℕ) * lam := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ∀ ω, PosClocks ω → (caterpillar f y₀ la lb lc ld).scenarioIndicator 1 ω *
        (caterpillar f y₀ la lb lc ld).naiveW lam ω =
        (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
          expH (fun x => 0 ≤ x ∧ x < f) ((1 : ℕ) * lam) (caterpillar f y₀ la lb lc ld).L
            ((caterpillar f y₀ la lb lc ld).heightAB ω) ((caterpillar f y₀ la lb lc ld).heightCD ω)
          else 0) := fun ω hω => by
      rw [← (cat_scenario_mul_pow hS hω lam one_ne_zero).1, pow_one]
    rw [integral_congr_ae (ae_posClocks.mono e), hE _ m1 p1 _ hκ1, normal_expH_one hκ1 hf hy]
    push_cast
    ring_nf
  · rw [integral_congr_ae (ae_posClocks.mono fun ω hω =>
      (cat_scenario_mul_pow hS hω lam two_ne_zero).1), hE _ m1 p1 _ hκ2,
      normal_expH_one hκ2 hf hy]
    push_cast
    ring_nf
  · rw [integral_congr_ae (ae_posClocks.mono fun ω hω =>
      (cat_scenario_mul_pow hS hω lam two_ne_zero).2.1), hE _ m2 p2 _ hκ2,
      normal_expH_two hκ2 hy]
    push_cast
    ring_nf
  · set S := caterpillar f y₀ la lb lc ld with hSdef
    set A : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} then
      expH (fun x => f + y₀ ≤ x) ((2 : ℕ) * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
    set B : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {2, 3} then
      expH (fun x => f + y₀ ≤ x) ((2 : ℕ) * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
    have hsum : ∀ ω, PosClocks ω → S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 = A ω + B ω :=
      fun ω hω => (cat_scenario_mul_pow hS hω lam two_ne_zero).2.2
    have iA : Integrable A sourcesLaw := integrable_of_ae_abs_le
      (aestronglyMeasurable_cat_coalescesFirst hS (measurable_expH m3)) 1
      (Filter.Eventually.of_forall fun ω => by
        simp only [A]
        split_ifs
        · exact abs_expH_le hκ2 hL p3 _ _
        · simp)
    have i3 : Integrable (fun ω => S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2) sourcesLaw :=
      (integrable_scenario_mul_naiveW hS hlam 0 0 1 2).congr
        (Filter.Eventually.of_forall fun ω => by simp)
    have iB : Integrable B sourcesLaw := (i3.sub iA).congr
      (ae_posClocks.mono fun ω hω => by simp only [Pi.sub_apply, hsum ω hω]; ring)
    rw [integral_congr_ae (ae_posClocks.mono hsum), integral_add iA iB]
    simp only [A, B]
    rw [cat_deep_symm hS, hE _ m3 p3 _ hκ2, normal_expH_three hκ2 hy]
    push_cast
    rw [show -((1 + 2 * (2 * lam)) * f) - (3 + 2 * (2 * lam)) * y₀ - 2 * lam * S.L =
      -(1 + 4 * lam) * f - (3 + 4 * lam) * y₀ - 2 * lam * S.L by ring]
    field_simp
    ring

/-- `h(x, y) = e^{-κ(2x + 2y + L)}` on `{Q x y}`. -/
def expH2 (Q : ℝ → ℝ → Prop) [∀ x y, Decidable (Q x y)] (κ L : ℝ) (x y : ℝ) : ℝ :=
  if Q x y then exp (-(κ * (2 * x + 2 * y + L))) else 0

theorem measurable_expH2 {Q : ℝ → ℝ → Prop} [∀ x y, Decidable (Q x y)]
    (hQ : MeasurableSet {p : ℝ × ℝ | Q p.1 p.2}) (κ L : ℝ) :
    Measurable (Function.uncurry (expH2 Q κ L)) := by
  unfold expH2
  exact Measurable.ite hQ (by fun_prop) measurable_const

theorem abs_expH2_le {Q : ℝ → ℝ → Prop} [∀ x y, Decidable (Q x y)] {κ L : ℝ} (hκ : 0 ≤ κ)
    (hL : 0 ≤ L) (hQ : ∀ x y, Q x y → 0 ≤ x ∧ 0 ≤ y) (x y : ℝ) : |expH2 Q κ L x y| ≤ 1 := by
  unfold expH2
  split_ifs with h
  · rw [abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
    have := hQ x y h
    exact mul_nonneg hκ (by linarith [this.1, this.2])
  · simp

/-- The case analysis of the scenarios of the balanced tree, on the heights `x`, `y` of the
ancestors of `a, b` and of `c, d` and which pair coalesces first (`A`: `a, b`; `B`: `c, d`; `D`:
the gene tree displays `ab|cd`). -/
theorem scenario_cases_balanced {x₀ y₀ x y κ L : ℝ} {A B D : Prop} [Decidable A] [Decidable B]
    [Decidable D] (hsh : x < x₀ ∨ y < y₀ → D) (hdp : x₀ ≤ x ∧ y₀ ≤ y → (D ↔ A ∨ B) ∧ ¬ (A ∧ B))
    (hx : 0 < x) (hy : 0 < y) :
    (if (if x < x₀ then 1 else if y < y₀ then 2 else 3) = 1 then (1 : ℝ) else 0) *
        (if D then exp (-(κ * (2 * x + 2 * y + L))) else 0) =
      (if x < x₀ ∨ y < y₀ then expH2 (fun a b => 0 ≤ a ∧ a < x₀ ∧ 0 ≤ b) κ L x y else 0) ∧
    (if (if x < x₀ then 1 else if y < y₀ then 2 else 3) = 2 then (1 : ℝ) else 0) *
        (if D then exp (-(κ * (2 * x + 2 * y + L))) else 0) =
      (if x < x₀ ∨ y < y₀ then expH2 (fun a b => x₀ ≤ a ∧ 0 ≤ b ∧ b < y₀) κ L x y else 0) ∧
    (if (if x < x₀ then 1 else if y < y₀ then 2 else 3) = 3 then (1 : ℝ) else 0) *
        (if D then exp (-(κ * (2 * x + 2 * y + L))) else 0) =
      (if A ∧ x₀ ≤ x ∧ y₀ ≤ y then expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ L x y else 0) +
        (if B ∧ x₀ ≤ x ∧ y₀ ≤ y then expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ L x y else 0) := by
  unfold expH2
  refine ⟨?_, ?_, ?_⟩
  · by_cases hxa : x < x₀
    · have hD := hsh (Or.inl hxa)
      simp [hxa, hD, hx.le, hy.le]
    · by_cases hyb : y < y₀
      · simp [hxa, hyb]
      · simp [hxa, hyb]
  · by_cases hxa : x < x₀
    · simp [hxa]
    · by_cases hyb : y < y₀
      · have hD := hsh (Or.inr hyb)
        simp [hxa, hyb, hD, not_lt.1 hxa, hy.le]
      · simp [hxa, hyb]
  · by_cases hxa : x < x₀
    · simp [hxa, not_le.2 hxa]
    · by_cases hyb : y < y₀
      · simp [hxa, hyb, not_le.2 hyb]
      · have hxa' := not_lt.1 hxa
        have hyb' := not_lt.1 hyb
        obtain ⟨hD, hAB⟩ := hdp ⟨hxa', hyb'⟩
        by_cases ha : A
        · have hb : ¬ B := fun hb => hAB ⟨ha, hb⟩
          simp [hxa, hyb, ha, hb, hD.2 (Or.inl ha), hxa', hyb', hx.le, hy.le]
        · by_cases hb : B
          · simp [hxa, hyb, ha, hb, hD.2 (Or.inr hb), hxa', hyb', hx.le, hy.le]
          · have : ¬ D := fun d => (hD.1 d).elim ha hb
            simp [hxa, hyb, ha, hb, this]

/-- **The scenarios of the balanced tree and the length weight**. -/
theorem bal_scenario_mul_pow {x₀ y₀ la lb lc ld : ℝ} (hS : (balanced x₀ y₀ la lb lc ld).IsValid)
    {ω : Sources} (hω : PosClocks ω) (lam : ℝ) {m : ℕ} (hm0 : m ≠ 0) :
    (balanced x₀ y₀ la lb lc ld).scenarioIndicator 1 ω *
        (balanced x₀ y₀ la lb lc ld).naiveW lam ω ^ m =
      (if (balanced x₀ y₀ la lb lc ld).heightAB ω < x₀ ∨
          (balanced x₀ y₀ la lb lc ld).heightCD ω < y₀ then
        expH2 (fun a b => 0 ≤ a ∧ a < x₀ ∧ 0 ≤ b) (m * lam) (balanced x₀ y₀ la lb lc ld).L
          ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
        else 0) ∧
    (balanced x₀ y₀ la lb lc ld).scenarioIndicator 2 ω *
        (balanced x₀ y₀ la lb lc ld).naiveW lam ω ^ m =
      (if (balanced x₀ y₀ la lb lc ld).heightAB ω < x₀ ∨
          (balanced x₀ y₀ la lb lc ld).heightCD ω < y₀ then
        expH2 (fun a b => x₀ ≤ a ∧ 0 ≤ b ∧ b < y₀) (m * lam) (balanced x₀ y₀ la lb lc ld).L
          ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
        else 0) ∧
    (balanced x₀ y₀ la lb lc ld).scenarioIndicator 3 ω *
        (balanced x₀ y₀ la lb lc ld).naiveW lam ω ^ m =
      (if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {0, 1} ∧
          x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧
          y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω then
        expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) (m * lam) (balanced x₀ y₀ la lb lc ld).L
          ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
        else 0) +
      (if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {2, 3} ∧
          x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧
          y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω then
        expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) (m * lam) (balanced x₀ y₀ la lb lc ld).L
          ((balanced x₀ y₀ la lb lc ld).heightAB ω) ((balanced x₀ y₀ la lb lc ld).heightCD ω)
        else 0) := by
  have hn : (balanced x₀ y₀ la lb lc ld).nodeHeight {2, 3} = x₀ - y₀ := by
    simp +decide [nodeHeight]
  have hG := geneTree_balanced x₀ y₀ la lb lc ld ω
  have hT := balTerm_wellTimed hS hω
  have hl := balHTree_leafs x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
    (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)
  rw [balanced_scenarioIndicator hS hω, balanced_scenarioIndicator hS hω,
    balanced_scenarioIndicator hS hω, balanced_naiveW hS hω, HTree.weight_pow _ _ _ hm0,
    coalescesFirst01_of_term hG hT hl, coalescesFirst23_of_term hG hT hl]
  simp only [heightAB, heightCD, hn, balanced_mrcaHeight hS hω (insert_nonempty _ _)]
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
  have hsh := bal_displays_shallow (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
    (ω.pick3 2) (ω.pick4 2)
  have hdp := bal_displays_deep (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
    (ω.pick3 2) (ω.pick4 2)
  have hpx := bal_mrca01_pos (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
    (ω.pick3 2) (ω.pick4 2)
  have hpy := bal_mrca23_gt (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
    (ω.pick3 2) (ω.pick4 2)
  simp only [balTerm] at *
  have hc : ∀ x y : ℝ, (2 * x - balLeafHeight x₀ y₀ la lb lc ld 0 -
      balLeafHeight x₀ y₀ la lb lc ld 1) + (2 * y - balLeafHeight x₀ y₀ la lb lc ld 2 -
      balLeafHeight x₀ y₀ la lb lc ld 3) =
      2 * x + 2 * (y - (x₀ - y₀)) + (balanced x₀ y₀ la lb lc ld).L := by
    intro x y
    simp only [balLeafHeight, QuartetSpeciesTree.L]
    simp
    ring
  rw [hc]
  exact scenario_cases_balanced hsh hdp hpx (by linarith)

/-- **The symmetry of the third scenario of the balanced tree**: exchanging the first coalescing
pairs `ab ↔ cd` among four lineages above the root. -/
theorem bal_deep_symm {x₀ y₀ la lb lc ld : ℝ} (hS : (balanced x₀ y₀ la lb lc ld).IsValid)
    (κ L : ℝ) :
    ∫ ω, (if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {2, 3} ∧
        x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧
        y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω then
      expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ L ((balanced x₀ y₀ la lb lc ld).heightAB ω)
        ((balanced x₀ y₀ la lb lc ld).heightCD ω) else 0) ∂sourcesLaw =
    ∫ ω, (if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {0, 1} ∧
        x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧
        y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω then
      expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ L ((balanced x₀ y₀ la lb lc ld).heightAB ω)
        ((balanced x₀ y₀ la lb lc ld).heightCD ω) else 0) ∂sourcesLaw := by
  have hmp : MeasurePreserving (permPicksEquiv involutive_id_three involutive_rhoFour)
      sourcesLaw sourcesLaw :=
    measurePreserving_permPicks involutive_id_three involutive_rhoFour
  have hn : (balanced x₀ y₀ la lb lc ld).nodeHeight {2, 3} = x₀ - y₀ := by
    simp +decide [nodeHeight]
  have key : ∀ ω, PosClocks ω →
      (if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {2, 3} ∧
          x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧
          y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω then
        expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ L ((balanced x₀ y₀ la lb lc ld).heightAB ω)
          ((balanced x₀ y₀ la lb lc ld).heightCD ω) else 0) =
      (if (balTerm x₀ y₀ ω).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld) 2 3 0 1 ∧
        x₀ ≤ (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀) then
        (fun s => exp (-(κ * (2 * s - 2 * (x₀ - y₀) + L))))
          ((balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} +
          (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3}) else 0) ∧
      (if TimedTree.CoalescesFirst ((balanced x₀ y₀ la lb lc ld).geneTree ω) {0, 1} ∧
          x₀ ≤ (balanced x₀ y₀ la lb lc ld).heightAB ω ∧
          y₀ ≤ (balanced x₀ y₀ la lb lc ld).heightCD ω then
        expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ L ((balanced x₀ y₀ la lb lc ld).heightAB ω)
          ((balanced x₀ y₀ la lb lc ld).heightCD ω) else 0) =
      (if (balTerm x₀ y₀ ω).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld) 0 1 2 3 ∧
        x₀ ≤ (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀) then
        (fun s => exp (-(κ * (2 * s - 2 * (x₀ - y₀) + L))))
          ((balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} +
          (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3}) else 0) := by
    intro ω hω
    have hG := geneTree_balanced x₀ y₀ la lb lc ld ω
    have hT := balTerm_wellTimed hS hω
    have hl := balHTree_leafs x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
      (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)
    rw [coalescesFirst01_of_term hG hT hl, coalescesFirst23_of_term hG hT hl]
    simp only [heightAB, heightCD, hn, balanced_mrcaHeight hS hω (insert_nonempty _ _)]
    obtain ⟨hx, hy, -⟩ := hS
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
    have hpx := bal_mrca01_pos (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
      (ω.pick3 2) (ω.pick4 2)
    have hpy := bal_mrca23_gt (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
      (ω.pick3 2) (ω.pick4 2)
    simp only [balTerm] at *
    have hy' : 0 ≤ (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
          (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).mrca
        (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀) := by linarith
    unfold expH2
    simp only [hy', hpx.le, and_true]
    constructor
    · by_cases hA : (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
          (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).CoalFirst
          (balLeafHeight x₀ y₀ la lb lc ld) 2 3 0 1 ∧
        x₀ ≤ (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
          (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).mrca
          (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
          (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).mrca
          (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀)
      · simp only [hA, ite_true]
        congr 1
        ring_nf
      · simp only [hA, ite_false]
    · by_cases hA : (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
          (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).CoalFirst
          (balLeafHeight x₀ y₀ la lb lc ld) 0 1 2 3 ∧
        x₀ ≤ (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
          (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).mrca
          (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
          (ω.clock 2 2) (ω.pick3 2) (ω.pick4 2)).mrca
          (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀)
      · simp only [hA, ite_true]
        congr 1
        ring_nf
      · simp only [hA, ite_false]
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_posClocks.mono fun ω hω => ?_)
  beta_reduce
  rw [coe_permPicksEquiv, (key _ (posClocks_permPicks hω)).1, (key ω hω).2, balTerm_permPicks]
  obtain ⟨hx, hy, -⟩ := hS
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
  exact bal_rho (la := la) (lb := lb) (lc := lc) (ld := ld) hx hy h1 h2 h4 h5 h6
    (ω.pick3 2) (ω.pick4 2) (fun s => exp (-(κ * (2 * s - 2 * (x₀ - y₀) + L))))

/-- **The expectations of the balanced case** (`supp:prop2:integrals`, pp. 34-35), naive model,
balanced tree, with `L = la + lb + lc + ld` and `f = x₀ + y₀`:
* `E[δ₁ w] = e^{-λL}(1 - e^{-(1+2λ)x₀})/(1+2λ)²`;
* `E[δ₂ w] = e^{-λL}(1 - e^{-(1+2λ)y₀}) e^{-(1+2λ)x₀}/(1+2λ)²`;
* `E[δ₁ w²] = e^{-2λL}(1 - e^{-(1+4λ)x₀})/(1+4λ)²`,
  `E[δ₂ w²] = e^{-2λL} e^{-(1+4λ)x₀}(1 - e^{-(1+4λ)y₀})/(1+4λ)²` (the paper bounds them by
  `E[δ_i w] = O(f)`);
* `E[δ₃ w²] = e^{-(1+4λ)f - 2λL}/((3+4λ)(1+4λ))`. -/
theorem integrals_balanced {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ∂sourcesLaw =
        exp (-lam * S.L) * (1 - exp (-(1 + 2 * lam) * x₀)) / (1 + 2 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 2 ω * S.naiveW lam ω ∂sourcesLaw =
        exp (-lam * S.L) * (1 - exp (-(1 + 2 * lam) * y₀)) * exp (-(1 + 2 * lam) * x₀) /
          (1 + 2 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-2 * lam * S.L) * (1 - exp (-(1 + 4 * lam) * x₀)) / (1 + 4 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 2 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-2 * lam * S.L) * exp (-(1 + 4 * lam) * x₀) * (1 - exp (-(1 + 4 * lam) * y₀)) /
          (1 + 4 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-(1 + 4 * lam) * S.f - 2 * lam * S.L) / ((3 + 4 * lam) * (1 + 4 * lam)) := by
  subst hbal
  have hS' := hS
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS'
  have hL : 0 ≤ (balanced x₀ y₀ la lb lc ld).L := by
    simp only [QuartetSpeciesTree.L]; linarith
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  set S := balanced x₀ y₀ la lb lc ld with hSdef
  -- the shallow scenarios, as expectations against two exponential laws
  have hsh : ∀ (Q : ℝ → ℝ → Prop) [∀ x y, Decidable (Q x y)],
      MeasurableSet {p : ℝ × ℝ | Q p.1 p.2} → (∀ x y, Q x y → 0 ≤ x ∧ 0 ≤ y) →
      ∀ κ : ℝ, 0 ≤ κ →
      ∫ ω, (if S.heightAB ω < x₀ ∨ S.heightCD ω < y₀ then
        expH2 Q κ S.L (S.heightAB ω) (S.heightCD ω) else 0) ∂sourcesLaw =
      ∫ a, ∫ b, (if a < x₀ ∨ b < y₀ then expH2 Q κ S.L a b else 0) ∂expMeasure 1 ∂expMeasure 1 := by
    intro Q _ hQm hQ0 κ hκ
    rw [supp_fX_balanced_shallow S rfl hS _ (measurable_expH2 hQm κ S.L)
      ⟨1, abs_expH2_le hκ hL hQ0⟩, integral_density_balanced_shallow]
  -- the deep scenario
  have hdp : ∀ κ : ℝ, 0 ≤ κ →
      ∫ ω, (if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} ∧ x₀ ≤ S.heightAB ω ∧
          y₀ ≤ S.heightCD ω then
        expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ S.L (S.heightAB ω) (S.heightCD ω) else 0)
        ∂sourcesLaw =
      exp (-x₀) * exp (-y₀) * exp (-(κ * (2 * x₀ + 2 * y₀ + S.L))) /
        ((1 + 2 * κ) * (6 + 4 * κ)) := by
    intro κ hκ
    rw [supp_fX_balanced_deep S rfl hS _ (measurable_expH2 ((measurableSet_le measurable_const
      measurable_fst).inter (measurableSet_le measurable_const measurable_snd)) κ S.L)
      ⟨1, abs_expH2_le hκ hL (fun x y h => h)⟩, integral_density_balanced_deep]
    have : ∫ g, expAvg (deepH (expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ S.L) x₀ y₀) g ∂expMeasure 6 =
        exp (-(κ * (2 * x₀ + 2 * y₀ + S.L))) / (1 + 2 * κ) *
          ∫ g, exp (-(4 * κ * g)) ∂expMeasure 6 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_expMeasure 6] with g hg
      have : ∫ z, deepH (expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ S.L) x₀ y₀ g z ∂expMeasure 1 =
          ∫ z, exp (-(κ * (2 * x₀ + 2 * y₀ + S.L))) * exp (-(4 * κ * g)) * exp (-(2 * κ * z))
            ∂expMeasure 1 := by
        refine integral_congr_ae ?_
        filter_upwards [ae_nonneg_expMeasure 1] with z hz
        simp only [deepH, expH2]
        rw [ite_eq_left ⟨by linarith, by linarith⟩, ← exp_add, ← exp_add]
        ring_nf
      rw [expAvg, this, integral_const_mul, integral_exp_neg_mul_expMeasure one_pos (by linarith)]
      ring
    rw [this, integral_exp_neg_mul_expMeasure (by norm_num) (by linarith)]
    field_simp
  have hκ1 : (0 : ℝ) ≤ (1 : ℕ) * lam := by simp [hlam]
  have hκ2 : (0 : ℝ) ≤ (2 : ℕ) * lam := by positivity
  have mQ1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < x₀ ∧ 0 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst
      measurable_const).inter (measurableSet_le measurable_const measurable_snd))
  have mQ2 : MeasurableSet {p : ℝ × ℝ | x₀ ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < y₀} :=
    (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_le measurable_const
      measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))
  have pQ1 : ∀ x y : ℝ, 0 ≤ x ∧ x < x₀ ∧ 0 ≤ y → 0 ≤ x ∧ 0 ≤ y := fun x y h => ⟨h.1, h.2.2⟩
  have pQ2 : ∀ x y : ℝ, x₀ ≤ x ∧ 0 ≤ y ∧ y < y₀ → 0 ≤ x ∧ 0 ≤ y :=
    fun x y h => ⟨by linarith [h.1], h.2.1⟩
  -- the shallow expectations, computed
  have hQ1 : ∀ κ : ℝ, 0 ≤ κ →
      ∫ a, ∫ b, (if a < x₀ ∨ b < y₀ then expH2 (fun a b => 0 ≤ a ∧ a < x₀ ∧ 0 ≤ b) κ S.L a b
        else 0) ∂expMeasure 1 ∂expMeasure 1 =
      exp (-(κ * S.L)) * (1 - exp (-((1 + 2 * κ) * x₀))) / (1 + 2 * κ) ^ 2 := by
    intro κ hκ
    have : ∀ᵐ a ∂expMeasure 1, ∫ b, (if a < x₀ ∨ b < y₀ then
        expH2 (fun a b => 0 ≤ a ∧ a < x₀ ∧ 0 ≤ b) κ S.L a b else 0) ∂expMeasure 1 =
        exp (-(κ * S.L)) / (1 + 2 * κ) * (if a < x₀ then exp (-(2 * κ * a)) else 0) := by
      filter_upwards [ae_nonneg_expMeasure 1] with a ha
      by_cases hax : a < x₀
      · rw [ite_eq_left hax]
        have : ∫ b, (if a < x₀ ∨ b < y₀ then expH2 (fun a b => 0 ≤ a ∧ a < x₀ ∧ 0 ≤ b) κ S.L a b
            else 0) ∂expMeasure 1 = ∫ b, exp (-(κ * S.L)) * exp (-(2 * κ * a)) *
              exp (-(2 * κ * b)) ∂expMeasure 1 := by
          refine integral_congr_ae ?_
          filter_upwards [ae_nonneg_expMeasure 1] with b hb
          simp only [expH2, hax, true_or, ite_true, ha, hb, and_self]
          rw [← exp_add, ← exp_add]
          ring_nf
        rw [this, integral_const_mul, integral_exp_neg_mul_expMeasure one_pos (by linarith)]
        ring
      · rw [ite_eq_right hax, mul_zero]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b => ?_)
        simp only [expH2, Pi.zero_apply]
        split_ifs with h1 h2
        · exact absurd h2.2.1 hax
        · rfl
        · rfl
    rw [integral_congr_ae this, integral_const_mul,
      integral_expMeasure_ite_lt_exp one_pos (by linarith) hx]
    field_simp
  have hQ2 : ∀ κ : ℝ, 0 ≤ κ →
      ∫ a, ∫ b, (if a < x₀ ∨ b < y₀ then expH2 (fun a b => x₀ ≤ a ∧ 0 ≤ b ∧ b < y₀) κ S.L a b
        else 0) ∂expMeasure 1 ∂expMeasure 1 =
      exp (-(κ * S.L)) * (1 - exp (-((1 + 2 * κ) * y₀))) * exp (-((1 + 2 * κ) * x₀)) /
        (1 + 2 * κ) ^ 2 := by
    intro κ hκ
    have : ∀ a, ∫ b, (if a < x₀ ∨ b < y₀ then
        expH2 (fun a b => x₀ ≤ a ∧ 0 ≤ b ∧ b < y₀) κ S.L a b else 0) ∂expMeasure 1 =
        exp (-(κ * S.L)) * (1 / (1 + 2 * κ) * (1 - exp (-((1 + 2 * κ) * y₀)))) *
          (if x₀ ≤ a then exp (-(2 * κ * a)) else 0) := by
      intro a
      by_cases hax : x₀ ≤ a
      · rw [ite_eq_left hax]
        have : ∫ b, (if a < x₀ ∨ b < y₀ then expH2 (fun a b => x₀ ≤ a ∧ 0 ≤ b ∧ b < y₀) κ S.L a b
            else 0) ∂expMeasure 1 = ∫ b, exp (-(κ * S.L)) * exp (-(2 * κ * a)) *
              (if b < y₀ then exp (-(2 * κ * b)) else 0) ∂expMeasure 1 := by
          refine integral_congr_ae ?_
          filter_upwards [ae_nonneg_expMeasure 1] with b hb
          by_cases hby : b < y₀
          · simp only [expH2, hby, or_true, ite_true, hax, hb, and_self]
            rw [← exp_add, ← exp_add]
            ring_nf
          · have : ¬ a < x₀ := not_lt.2 hax
            simp [hby, this]
        rw [this, integral_const_mul, integral_expMeasure_ite_lt_exp one_pos (by linarith) hy]
        ring
      · rw [ite_eq_right hax, mul_zero]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b => ?_)
        simp only [expH2, Pi.zero_apply]
        split_ifs with h1 h2
        · exact absurd h2.1 hax
        · rfl
        · rfl
    simp_rw [this]
    rw [integral_const_mul, integral_expMeasure_ite_le_exp one_pos (by linarith) hx]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : ∀ ω, PosClocks ω → S.scenarioIndicator 1 ω * S.naiveW lam ω =
        (if S.heightAB ω < x₀ ∨ S.heightCD ω < y₀ then
          expH2 (fun a b => 0 ≤ a ∧ a < x₀ ∧ 0 ≤ b) ((1 : ℕ) * lam) S.L (S.heightAB ω)
            (S.heightCD ω) else 0) := fun ω hω => by
      rw [← (bal_scenario_mul_pow hS hω lam one_ne_zero).1, pow_one]
    rw [integral_congr_ae (ae_posClocks.mono e), hsh _ mQ1 pQ1 _ hκ1, hQ1 _ hκ1]
    push_cast
    ring_nf
  · have e : ∀ ω, PosClocks ω → S.scenarioIndicator 2 ω * S.naiveW lam ω =
        (if S.heightAB ω < x₀ ∨ S.heightCD ω < y₀ then
          expH2 (fun a b => x₀ ≤ a ∧ 0 ≤ b ∧ b < y₀) ((1 : ℕ) * lam) S.L (S.heightAB ω)
            (S.heightCD ω) else 0) := fun ω hω => by
      rw [← (bal_scenario_mul_pow hS hω lam one_ne_zero).2.1, pow_one]
    rw [integral_congr_ae (ae_posClocks.mono e), hsh _ mQ2 pQ2 _ hκ1, hQ2 _ hκ1]
    push_cast
    ring_nf
  · rw [integral_congr_ae (ae_posClocks.mono fun ω hω =>
      (bal_scenario_mul_pow hS hω lam two_ne_zero).1), hsh _ mQ1 pQ1 _ hκ2, hQ1 _ hκ2]
    push_cast
    ring_nf
  · rw [integral_congr_ae (ae_posClocks.mono fun ω hω =>
      (bal_scenario_mul_pow hS hω lam two_ne_zero).2.1), hsh _ mQ2 pQ2 _ hκ2, hQ2 _ hκ2]
    push_cast
    ring_nf
  · set A : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} ∧
        x₀ ≤ S.heightAB ω ∧ y₀ ≤ S.heightCD ω then
      expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) ((2 : ℕ) * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
    set B : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {2, 3} ∧
        x₀ ≤ S.heightAB ω ∧ y₀ ≤ S.heightCD ω then
      expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) ((2 : ℕ) * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
    have hsum : ∀ ω, PosClocks ω → S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 = A ω + B ω :=
      fun ω hω => (bal_scenario_mul_pow hS hω lam two_ne_zero).2.2
    have iA : Integrable A sourcesLaw := integrable_of_ae_abs_le
      (aestronglyMeasurable_bal_deep hS (measurable_expH2 ((measurableSet_le measurable_const
        measurable_fst).inter (measurableSet_le measurable_const measurable_snd)) _ _)) 1
      (Filter.Eventually.of_forall fun ω => by
        simp only [A]
        split_ifs
        · exact abs_expH2_le hκ2 hL (fun x y h => h) _ _
        · simp)
    have i3 : Integrable (fun ω => S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2) sourcesLaw :=
      (integrable_scenario_mul_naiveW hS hlam 0 0 1 2).congr
        (Filter.Eventually.of_forall fun ω => by simp)
    have iB : Integrable B sourcesLaw := (i3.sub iA).congr
      (ae_posClocks.mono fun ω hω => by simp only [Pi.sub_apply, hsum ω hω]; ring)
    rw [integral_congr_ae (ae_posClocks.mono hsum), integral_add iA iB]
    simp only [A, B]
    rw [bal_deep_symm hS, hdp _ hκ2]
    simp only [QuartetSpeciesTree.f]
    push_cast
    rw [show -(1 + 4 * lam) * (x₀ + y₀) - 2 * lam * S.L =
      -x₀ + -y₀ + -(2 * lam * (2 * x₀ + 2 * y₀ + S.L)) by ring, exp_add, exp_add]
    field_simp
    ring

/-- `E[X_G]` under the naive model, for both shapes:
`e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)² = e^{-λL} f/(1+2λ) + O(f²)`. -/
def naiveMean (lam L f : ℝ) : ℝ :=
  exp (-lam * L) * (1 - exp (-(1 + 2 * lam) * f)) / (1 + 2 * lam) ^ 2

/-- `E[X_G²]` under the naive model, for both shapes:
`e^{-2λL}((1 - e^{-(1+4λ)f})/(1+4λ)² + 2 e^{-(1+4λ)f}/((1+4λ)(3+4λ)))`, which tends to
`2 e^{-2λL}/((1+4λ)(3+4λ))` as `f → 0`. -/
def naiveSecondMoment (lam L f : ℝ) : ℝ :=
  exp (-2 * lam * L) * ((1 - exp (-(1 + 4 * lam) * f)) / (1 + 4 * lam) ^ 2 +
    2 * exp (-(1 + 4 * lam) * f) / ((1 + 4 * lam) * (3 + 4 * lam)))

/-- `X_G` is square integrable under the naive model. -/
theorem memLp_naiveX {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    MemLp (S.naiveX lam) 2 sourcesLaw := by
  refine MemLp.of_bound ((aestronglyMeasurable_naiveW hS lam).sub
    (aestronglyMeasurable_weight_acbd hS lam)) 2 ?_
  filter_upwards [ae_abs_naiveW_le hS hlam, ae_abs_weight_acbd_le hS hlam] with ω h1 h2
  rw [naiveX_eq, Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith)

/-- Linearity of the expectation of a combination of the scenario indicators times a power of the
length weight. -/
theorem integral_scenario_mul_naiveW {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) (c₁ c₂ c₃ : ℝ) (k : ℕ) :
    ∫ ω, (c₁ * S.scenarioIndicator 1 ω + c₂ * S.scenarioIndicator 2 ω +
        c₃ * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ k ∂sourcesLaw =
      c₁ * ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ^ k ∂sourcesLaw +
        c₂ * ∫ ω, S.scenarioIndicator 2 ω * S.naiveW lam ω ^ k ∂sourcesLaw +
        c₃ * ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ^ k ∂sourcesLaw := by
  have i : ∀ n : ℕ, n ∈ ({1, 2, 3} : Finset ℕ) →
      Integrable (fun ω => S.scenarioIndicator n ω * S.naiveW lam ω ^ k) sourcesLaw := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact (integrable_scenario_mul_naiveW hS hlam 1 0 0 k).congr
        (Filter.Eventually.of_forall fun ω => by simp)
    · exact (integrable_scenario_mul_naiveW hS hlam 0 1 0 k).congr
        (Filter.Eventually.of_forall fun ω => by simp)
    · exact (integrable_scenario_mul_naiveW hS hlam 0 0 1 k).congr
        (Filter.Eventually.of_forall fun ω => by simp)
  have h : ∀ ω, (c₁ * S.scenarioIndicator 1 ω + c₂ * S.scenarioIndicator 2 ω +
      c₃ * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ k =
      c₁ * (S.scenarioIndicator 1 ω * S.naiveW lam ω ^ k) +
        c₂ * (S.scenarioIndicator 2 ω * S.naiveW lam ω ^ k) +
        c₃ * (S.scenarioIndicator 3 ω * S.naiveW lam ω ^ k) := fun ω => by ring
  simp_rw [h]
  have i1 : Integrable (fun ω => c₁ * (S.scenarioIndicator 1 ω * S.naiveW lam ω ^ k))
      sourcesLaw := (i 1 (by simp)).const_mul c₁
  have i2 : Integrable (fun ω => c₂ * (S.scenarioIndicator 2 ω * S.naiveW lam ω ^ k))
      sourcesLaw := (i 2 (by simp)).const_mul c₂
  have i3 : Integrable (fun ω => c₃ * (S.scenarioIndicator 3 ω * S.naiveW lam ω ^ k))
      sourcesLaw := (i 3 (by simp)).const_mul c₃
  have i12 : Integrable (fun ω => c₁ * (S.scenarioIndicator 1 ω * S.naiveW lam ω ^ k) +
      c₂ * (S.scenarioIndicator 2 ω * S.naiveW lam ω ^ k)) sourcesLaw := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- **The mean of `X_G` under the naive model** (`prop:2`, the step of its proof that replaces the
closed forms of `supp:prop2:integrals` in (11) and (13)), for both shapes:
`E[X_G] = e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)²`. -/
theorem naive_mean (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ∂sourcesLaw = naiveMean lam S.L S.f := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    rw [eq11 _ rfl hS hlam, (integrals_caterpillar _ rfl hS hlam).1, naiveMean]
    rfl
  | balanced x₀ y₀ la lb lc ld =>
    have h := integral_scenario_mul_naiveW hS hlam 1 1 0 1
    simp only [one_mul, zero_mul, add_zero, pow_one] at h
    rw [eq13 _ rfl hS hlam, h, (integrals_balanced _ rfl hS hlam).1,
      (integrals_balanced _ rfl hS hlam).2.1, naiveMean]
    simp only [QuartetSpeciesTree.f]
    rw [show -(1 + 2 * lam) * (x₀ + y₀) = -(1 + 2 * lam) * x₀ + -(1 + 2 * lam) * y₀ by ring,
      exp_add]
    ring

/-- **The second moment of `X_G` under the naive model** (`prop:2`, the step of its proof that
replaces the closed forms of `supp:prop2:integrals` in (12) and (14)), for both shapes. -/
theorem naive_second_moment (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ^ 2 ∂sourcesLaw = naiveSecondMoment lam S.L S.f := by
  have hv := variance_eq_sub (memLp_naiveX hS hlam)
  simp only [Pi.pow_apply] at hv
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    have e := eq12 _ rfl hS hlam
    rw [hv] at e
    have h := integral_scenario_mul_naiveW hS hlam 1 2 2 2
    simp only [one_mul] at h
    obtain ⟨-, h1, h2, h3⟩ := integrals_caterpillar _ rfl hS hlam
    rw [h, h1, h2, h3, sub_left_inj] at e
    rw [e, naiveSecondMoment]
    simp only [QuartetSpeciesTree.f]
    rw [show -(1 + 4 * lam) * f - 2 * lam * (caterpillar f y₀ la lb lc ld).L =
        -(1 + 4 * lam) * f + -2 * lam * (caterpillar f y₀ la lb lc ld).L by ring,
      show -(1 + 4 * lam) * f - (3 + 4 * lam) * y₀ - 2 * lam * (caterpillar f y₀ la lb lc ld).L =
        -(1 + 4 * lam) * f + -(3 + 4 * lam) * y₀ + -2 * lam * (caterpillar f y₀ la lb lc ld).L by
        ring]
    simp only [exp_add]
    field_simp
    ring
  | balanced x₀ y₀ la lb lc ld =>
    have e := eq14 _ rfl hS hlam
    rw [hv] at e
    have h := integral_scenario_mul_naiveW hS hlam 1 1 2 2
    simp only [one_mul] at h
    obtain ⟨-, -, h1, h2, h3⟩ := integrals_balanced _ rfl hS hlam
    rw [h, h1, h2, h3, sub_left_inj] at e
    rw [e, naiveSecondMoment]
    simp only [QuartetSpeciesTree.f]
    rw [show -(1 + 4 * lam) * (x₀ + y₀) - 2 * lam * (balanced x₀ y₀ la lb lc ld).L =
        -(1 + 4 * lam) * x₀ + -(1 + 4 * lam) * y₀ + -2 * lam * (balanced x₀ y₀ la lb lc ld).L by
        ring, show -(1 + 4 * lam) * (x₀ + y₀) = -(1 + 4 * lam) * x₀ + -(1 + 4 * lam) * y₀ by ring]
    simp only [exp_add]
    field_simp
    ring

/-- **The variance of `X_G` under the naive model**, for both shapes:
`Var[X_G] = E[X_G²] - E[X_G]²` with the closed forms above. -/
theorem naive_variance (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    variance (S.naiveX lam) sourcesLaw =
      naiveSecondMoment lam S.L S.f - naiveMean lam S.L S.f ^ 2 := by
  rw [variance_eq_sub (memLp_naiveX hS hlam), ← naive_second_moment S hS hlam,
    ← naive_mean S hS hlam]
  rfl

/-! ### The expectations of the length weights for every multiplier -/

/-- The expectation of the density integrand of a power of the length weight, unbalanced case. -/
theorem cat_integral_coalescesFirst_expH {f y₀ la lb lc ld : ℝ}
    (hS : (caterpillar f y₀ la lb lc ld).IsValid) (P : ℝ → Prop) [DecidablePred P]
    (hPm : MeasurableSet {x | P x}) (hP0 : ∀ x, P x → 0 ≤ x) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ ω, (if TimedTree.CoalescesFirst ((caterpillar f y₀ la lb lc ld).geneTree ω) {0, 1} then
      expH P κ (caterpillar f y₀ la lb lc ld).L ((caterpillar f y₀ la lb lc ld).heightAB ω)
        ((caterpillar f y₀ la lb lc ld).heightCD ω) else 0) ∂sourcesLaw =
      ∫ a, (if a < f then expAvg (expH P κ (caterpillar f y₀ la lb lc ld).L) a else 0)
          ∂expMeasure 1 +
        exp (-f) * (1 / 3 * ∫ c, (if c < y₀ then
          expAvg (expH P κ (caterpillar f y₀ la lb lc ld).L) (f + c) else 0) ∂expMeasure 3) +
        exp (-f) * exp (-(3 * y₀)) * (1 / 6 * ∫ g, expAvg (shiftedH
          (expH P κ (caterpillar f y₀ la lb lc ld).L) (f + y₀)) g ∂expMeasure 6) := by
  have hS' := hS
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hS'
  have hL : 0 ≤ (caterpillar f y₀ la lb lc ld).L := by
    simp only [QuartetSpeciesTree.L]; linarith
  rw [supp_fX_caterpillar _ rfl hS _ (measurable_expH hPm) ⟨1, abs_expH_le hκ hL hP0⟩,
    integral_density_caterpillar_eq_normal (measurable_expH hPm) (abs_expH_le hκ hL hP0) hf hy]

/-- `E[δ₂ w^m]` for the caterpillar, for every multiplier. -/
theorem cat_integral_scenario_two {f y₀ la lb lc ld : ℝ}
    (hS : (caterpillar f y₀ la lb lc ld).IsValid) {lam : ℝ} (hlam : 0 ≤ lam) {m : ℕ}
    (hm0 : m ≠ 0) :
    ∫ ω, (caterpillar f y₀ la lb lc ld).scenarioIndicator 2 ω *
        (caterpillar f y₀ la lb lc ld).naiveW lam ω ^ m ∂sourcesLaw =
      (1 - exp (-((3 + 2 * (m * lam)) * y₀))) *
        exp (-((1 + 2 * (m * lam)) * f) - m * lam * (caterpillar f y₀ la lb lc ld).L) /
        ((1 + 2 * (m * lam)) * (3 + 2 * (m * lam))) := by
  have hS' := hS
  obtain ⟨hf, hy, -⟩ := hS'
  have hκ : (0 : ℝ) ≤ m * lam := by positivity
  rw [integral_congr_ae (ae_posClocks.mono fun ω hω =>
      (cat_scenario_mul_pow hS hω lam hm0).2.1),
    cat_integral_coalescesFirst_expH hS (fun x => f ≤ x ∧ x < f + y₀)
      (measurableSet_Ici.inter measurableSet_Iio) (fun x h => by linarith [h.1]) hκ,
    normal_expH_two hκ hy]

/-- `E[δ₃ w^m]` for the caterpillar, for every multiplier: twice the part where `a, b` coalesce
first. -/
theorem cat_integral_scenario_three {f y₀ la lb lc ld : ℝ}
    (hS : (caterpillar f y₀ la lb lc ld).IsValid) {lam : ℝ} (hlam : 0 ≤ lam) {m : ℕ}
    (hm0 : m ≠ 0) :
    ∫ ω, (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 ω *
        (caterpillar f y₀ la lb lc ld).naiveW lam ω ^ m ∂sourcesLaw =
      2 * (exp (-((1 + 2 * (m * lam)) * f) - (3 + 2 * (m * lam)) * y₀ -
        m * lam * (caterpillar f y₀ la lb lc ld).L) /
        ((1 + 2 * (m * lam)) * (6 + 4 * (m * lam)))) := by
  have hS' := hS
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hS'
  have hL : 0 ≤ (caterpillar f y₀ la lb lc ld).L := by
    simp only [QuartetSpeciesTree.L]; linarith
  have hκ : (0 : ℝ) ≤ m * lam := by positivity
  set S := caterpillar f y₀ la lb lc ld with hSdef
  set A : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} then
    expH (fun x => f + y₀ ≤ x) (m * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
  set B : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {2, 3} then
    expH (fun x => f + y₀ ≤ x) (m * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
  have hsum : ∀ ω, PosClocks ω → S.scenarioIndicator 3 ω * S.naiveW lam ω ^ m = A ω + B ω :=
    fun ω hω => (cat_scenario_mul_pow hS hω lam hm0).2.2
  have iA : Integrable A sourcesLaw := integrable_of_ae_abs_le
    (aestronglyMeasurable_cat_coalescesFirst hS (measurable_expH measurableSet_Ici)) 1
    (Filter.Eventually.of_forall fun ω => by
      simp only [A]
      split_ifs
      · exact abs_expH_le hκ hL (fun x h => by linarith) _ _
      · simp)
  have i3 : Integrable (fun ω => S.scenarioIndicator 3 ω * S.naiveW lam ω ^ m) sourcesLaw :=
    (integrable_scenario_mul_naiveW hS hlam 0 0 1 m).congr
      (Filter.Eventually.of_forall fun ω => by simp)
  have iB : Integrable B sourcesLaw := (i3.sub iA).congr
    (ae_posClocks.mono fun ω hω => by simp only [Pi.sub_apply, hsum ω hω]; ring)
  rw [integral_congr_ae (ae_posClocks.mono hsum), integral_add iA iB]
  simp only [A, B]
  rw [cat_deep_symm hS, cat_integral_coalescesFirst_expH hS (fun x => f + y₀ ≤ x)
    measurableSet_Ici (fun x h => by linarith) hκ, normal_expH_three hκ hy]
  ring

/-- `E[δ₃ w^m]` for the balanced tree, for every multiplier. -/
theorem bal_integral_scenario_three {x₀ y₀ la lb lc ld : ℝ}
    (hS : (balanced x₀ y₀ la lb lc ld).IsValid) {lam : ℝ} (hlam : 0 ≤ lam) {m : ℕ}
    (hm0 : m ≠ 0) :
    ∫ ω, (balanced x₀ y₀ la lb lc ld).scenarioIndicator 3 ω *
        (balanced x₀ y₀ la lb lc ld).naiveW lam ω ^ m ∂sourcesLaw =
      2 * (exp (-x₀) * exp (-y₀) *
        exp (-(m * lam * (2 * x₀ + 2 * y₀ + (balanced x₀ y₀ la lb lc ld).L))) /
        ((1 + 2 * (m * lam)) * (6 + 4 * (m * lam)))) := by
  have hS' := hS
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS'
  have hL : 0 ≤ (balanced x₀ y₀ la lb lc ld).L := by
    simp only [QuartetSpeciesTree.L]; linarith
  have hκ : (0 : ℝ) ≤ m * lam := by positivity
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have := isProbabilityMeasure_expMeasure (r := 6) (by norm_num)
  set S := balanced x₀ y₀ la lb lc ld with hSdef
  have hdp : ∀ κ : ℝ, 0 ≤ κ →
      ∫ ω, (if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} ∧ x₀ ≤ S.heightAB ω ∧
          y₀ ≤ S.heightCD ω then
        expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ S.L (S.heightAB ω) (S.heightCD ω) else 0)
        ∂sourcesLaw =
      exp (-x₀) * exp (-y₀) * exp (-(κ * (2 * x₀ + 2 * y₀ + S.L))) /
        ((1 + 2 * κ) * (6 + 4 * κ)) := by
    intro κ hκ
    rw [supp_fX_balanced_deep S rfl hS _ (measurable_expH2 ((measurableSet_le measurable_const
      measurable_fst).inter (measurableSet_le measurable_const measurable_snd)) κ S.L)
      ⟨1, abs_expH2_le hκ hL (fun x y h => h)⟩, integral_density_balanced_deep]
    have : ∫ g, expAvg (deepH (expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ S.L) x₀ y₀) g ∂expMeasure 6 =
        exp (-(κ * (2 * x₀ + 2 * y₀ + S.L))) / (1 + 2 * κ) *
          ∫ g, exp (-(4 * κ * g)) ∂expMeasure 6 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_expMeasure 6] with g hg
      have : ∫ z, deepH (expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) κ S.L) x₀ y₀ g z ∂expMeasure 1 =
          ∫ z, exp (-(κ * (2 * x₀ + 2 * y₀ + S.L))) * exp (-(4 * κ * g)) * exp (-(2 * κ * z))
            ∂expMeasure 1 := by
        refine integral_congr_ae ?_
        filter_upwards [ae_nonneg_expMeasure 1] with z hz
        simp only [deepH, expH2]
        rw [ite_eq_left ⟨by linarith, by linarith⟩, ← exp_add, ← exp_add]
        ring_nf
      rw [expAvg, this, integral_const_mul, integral_exp_neg_mul_expMeasure one_pos (by linarith)]
      ring
    rw [this, integral_exp_neg_mul_expMeasure (by norm_num) (by linarith)]
    field_simp
  set A : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} ∧
      x₀ ≤ S.heightAB ω ∧ y₀ ≤ S.heightCD ω then
    expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) (m * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
  set B : Sources → ℝ := fun ω => if TimedTree.CoalescesFirst (S.geneTree ω) {2, 3} ∧
      x₀ ≤ S.heightAB ω ∧ y₀ ≤ S.heightCD ω then
    expH2 (fun a b => 0 ≤ a ∧ 0 ≤ b) (m * lam) S.L (S.heightAB ω) (S.heightCD ω) else 0
  have hsum : ∀ ω, PosClocks ω → S.scenarioIndicator 3 ω * S.naiveW lam ω ^ m = A ω + B ω :=
    fun ω hω => (bal_scenario_mul_pow hS hω lam hm0).2.2
  have iA : Integrable A sourcesLaw := integrable_of_ae_abs_le
    (aestronglyMeasurable_bal_deep hS (measurable_expH2 ((measurableSet_le measurable_const
      measurable_fst).inter (measurableSet_le measurable_const measurable_snd)) _ _)) 1
    (Filter.Eventually.of_forall fun ω => by
      simp only [A]
      split_ifs
      · exact abs_expH2_le hκ hL (fun x y h => h) _ _
      · simp)
  have i3 : Integrable (fun ω => S.scenarioIndicator 3 ω * S.naiveW lam ω ^ m) sourcesLaw :=
    (integrable_scenario_mul_naiveW hS hlam 0 0 1 m).congr
      (Filter.Eventually.of_forall fun ω => by simp)
  have iB : Integrable B sourcesLaw := (i3.sub iA).congr
    (ae_posClocks.mono fun ω hω => by simp only [Pi.sub_apply, hsum ω hω]; ring)
  rw [integral_congr_ae (ae_posClocks.mono hsum), integral_add iA iB]
  simp only [A, B]
  rw [bal_deep_symm hS, hdp _ hκ]
  ring

/-- `G(λ) = e^{-(1+2λ)f - λL}/((1+2λ)(3+2λ))`: the expectation of the length weight of `ac|bd`
(and of `ad|bc`) under the naive model, for both shapes. -/
def naiveAltWeight (lam L f : ℝ) : ℝ :=
  exp (-((1 + 2 * lam) * f) - lam * L) / ((1 + 2 * lam) * (3 + 2 * lam))

/-- **The expectation of the length weight of `ac|bd`** under the naive model, for every
multiplier. -/
theorem integral_weight_acbd (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw =
      naiveAltWeight lam S.L S.f := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    rw [(supp_sym_caterpillar _ rfl hS).1]
    have h := integral_scenario_mul_naiveW hS hlam 0 1 1 1
    simp only [zero_mul, zero_add, one_mul, pow_one] at h
    rw [h]
    have h2 := cat_integral_scenario_two hS hlam one_ne_zero
    have h3 := cat_integral_scenario_three hS hlam one_ne_zero
    simp only [pow_one, Nat.cast_one, one_mul] at h2 h3
    rw [h2, h3, naiveAltWeight]
    simp only [QuartetSpeciesTree.f]
    rw [show -((1 + 2 * lam) * f) - (3 + 2 * lam) * y₀ - lam * (caterpillar f y₀ la lb lc ld).L =
      -((1 + 2 * lam) * f) - lam * (caterpillar f y₀ la lb lc ld).L + -((3 + 2 * lam) * y₀) by
      ring, exp_add]
    field_simp
    ring
  | balanced x₀ y₀ la lb lc ld =>
    rw [(supp_sym_balanced _ rfl hS).1]
    have h3 := bal_integral_scenario_three hS hlam one_ne_zero
    simp only [pow_one, Nat.cast_one, one_mul] at h3
    rw [h3, naiveAltWeight]
    simp only [QuartetSpeciesTree.f]
    rw [show -((1 + 2 * lam) * (x₀ + y₀)) - lam * (balanced x₀ y₀ la lb lc ld).L =
      -x₀ + -y₀ + -(lam * (2 * x₀ + 2 * y₀ + (balanced x₀ y₀ la lb lc ld).L)) by ring,
      exp_add, exp_add]
    field_simp
    ring

/-- **The expectation of the length weight of `ad|bc`** under the naive model, for every
multiplier: the same as that of `ac|bd` (`alternatives_identDistrib`). -/
theorem integral_weight_adbc (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetADBC ∂sourcesLaw =
      naiveAltWeight lam S.L S.f := by
  rw [← integral_weight_acbd S hS hlam]
  have := (alternatives_identDistrib (lam := lam) S hS).comp measurable_snd
  exact this.integral_eq.symm

/-- **The expectation of the length weight of `ab|cd`** under the naive model, for every
multiplier. -/
theorem integral_naiveW (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveW lam ω ∂sourcesLaw = naiveMean lam S.L S.f + naiveAltWeight lam S.L S.f := by
  rw [← naive_mean S hS hlam, ← integral_weight_acbd S hS hlam]
  simp only [naiveX_eq]
  rw [integral_sub (by simpa using integrable_naiveW_pow hS hlam 1)
    (by simpa using integrable_weight_acbd_pow hS hlam 1)]
  ring

/-! ### The moments of `Y_G` (`thm2:Y`) -/

/-- The number `δ_G(s)` is the length weight of `s` with all lengths multiplied by `0`. -/
theorem delta_eq_weightLength_scaleLength_zero (G : GeneTreeData (Fin 4))
    (s : QuartetTree (Fin 4)) : G.delta s = (G.scaleLength 0).weightLength s := by
  have : (G.scaleLength 0).cherryLength s = 0 := by
    simp [GeneTreeData.cherryLength, GeneTreeData.pairLength, GeneTreeData.scaleLength]
  rw [GeneTreeData.weightLength, this, neg_zero, Real.exp_zero, one_mul]
  rfl

/-- The expectation of `δ_G(ab|cd)` is the probability that the gene tree displays `ab|cd`. -/
theorem integral_delta_abcd {S : QuartetSpeciesTree} (hS : S.IsValid) :
    ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD ∂sourcesLaw =
      sourcesLaw.real {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetABCD} := by
  have hm : AEMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD)
      sourcesLaw :=
    (aestronglyMeasurable_naiveW hS 0).aemeasurable.congr (ae_of_all _ fun ω =>
      (delta_eq_weightLength_scaleLength_zero _ _).symm)
  have hs := hm.nullMeasurable (measurableSet_singleton (1 : ℝ))
  have hset : (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD) ⁻¹' {1} =
      {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetABCD} := by
    ext ω
    simp [GeneTreeData.delta]
  rw [hset] at hs
  have : (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD) =
      {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetABCD}.indicator 1 := by
    funext ω
    simp [GeneTreeData.delta, Set.indicator]
  rw [this, integral_indicator₀ hs]
  simp

/-- The expectation of `δ_G(ac|bd)` is the probability that the gene tree displays `ac|bd`. -/
theorem integral_delta_acbd {S : QuartetSpeciesTree} (hS : S.IsValid) :
    ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD ∂sourcesLaw =
      sourcesLaw.real {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetACBD} := by
  have hm : AEMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD)
      sourcesLaw :=
    (aestronglyMeasurable_weight_acbd hS 0).aemeasurable.congr (ae_of_all _ fun ω =>
      (delta_eq_weightLength_scaleLength_zero _ _).symm)
  have hs := hm.nullMeasurable (measurableSet_singleton (1 : ℝ))
  have hset : (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD) ⁻¹' {1} =
      {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetACBD} := by
    ext ω
    simp [GeneTreeData.delta]
  rw [hset] at hs
  have : (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD) =
      {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetACBD}.indicator 1 := by
    funext ω
    simp [GeneTreeData.delta, Set.indicator]
  rw [this, integral_indicator₀ hs]
  simp

theorem integrable_delta_abcd {S : QuartetSpeciesTree} (hS : S.IsValid) :
    Integrable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD)
      sourcesLaw := by
  simpa [naiveW, naiveGeneTree, ← delta_eq_weightLength_scaleLength_zero] using
    integrable_naiveW_pow hS le_rfl 1

theorem integrable_delta_acbd {S : QuartetSpeciesTree} (hS : S.IsValid) :
    Integrable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD)
      sourcesLaw := by
  simpa [naiveGeneTree, ← delta_eq_weightLength_scaleLength_zero] using
    integrable_weight_acbd_pow hS le_rfl 1

/-- **The mean of `Y_G`** (`thm2:Y`, proof of Theorem 2):
`E[Y_G] = E[δ_G(ab|cd) - δ_G(ac|bd)] = 1 - e^{-f}`. -/
theorem topoY_mean (S : QuartetSpeciesTree) (hS : S.IsValid) :
    ∫ ω, S.topoY ω ∂sourcesLaw = 1 - exp (-S.f) := by
  simp only [topoY, deltaGap]
  rw [integral_sub (integrable_delta_abcd hS) (integrable_delta_acbd hS), integral_delta_abcd hS,
    integral_delta_acbd hS, prob_displays_abcd S hS, prob_displays_acbd S hS]
  ring

/-- **The variance of `Y_G`** (`thm2:Y`, proof of Theorem 2):
`Var[Y_G] = (5/3) e^{-f} - e^{-2f}`. -/
theorem topoY_variance (S : QuartetSpeciesTree) (hS : S.IsValid) :
    variance S.topoY sourcesLaw = 5 / 3 * exp (-S.f) - exp (-2 * S.f) := by
  have hYm : AEStronglyMeasurable S.topoY sourcesLaw :=
    (integrable_delta_abcd hS).aestronglyMeasurable.sub
      (integrable_delta_acbd hS).aestronglyMeasurable
  have hY : MemLp S.topoY 2 sourcesLaw := by
    refine MemLp.of_bound hYm 2 (ae_of_all _ fun ω => ?_)
    simp only [topoY, deltaGap, GeneTreeData.delta, Real.norm_eq_abs]
    split_ifs <;> norm_num
  rw [variance_eq_sub hY]
  have h2 : ∫ ω, (S.topoY ^ 2) ω ∂sourcesLaw =
      ∫ ω, ((TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD +
        (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD) ∂sourcesLaw := by
    refine integral_congr_ae ((ae_naiveW_mul_weight_acbd hS 0).mono fun ω h => ?_)
    simp only [naiveW, naiveGeneTree, ← delta_eq_weightLength_scaleLength_zero] at h
    have ha : (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD ^ 2 =
        (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD := by
      simp only [GeneTreeData.delta]; split_ifs <;> norm_num
    have hc : (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD ^ 2 =
        (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD := by
      simp only [GeneTreeData.delta]; split_ifs <;> norm_num
    simp only [Pi.pow_apply, topoY, deltaGap]
    linear_combination ha + hc - 2 * h
  rw [h2, integral_add (integrable_delta_abcd hS) (integrable_delta_acbd hS),
    integral_delta_abcd hS, integral_delta_acbd hS, prob_displays_abcd S hS,
    prob_displays_acbd S hS]
  have hmean := topoY_mean S hS
  simp only [topoY, deltaGap] at hmean
  rw [show (∫ ω, S.topoY ω ∂sourcesLaw) = _ from hmean]
  rw [show -2 * S.f = -S.f + -S.f by ring, Real.exp_add]
  ring

/-- `E[Y]/sqrt(Var[Y]) = sqrt(3/2) f + O(f²)` as a real-analytic bound: for `0 < f < 1/2`,
`|(1 - e^{-f})/sqrt((5/3)e^{-f} - e^{-2f}) - sqrt(3/2) f| ≤ 6 f²`. -/
theorem abs_topo_ratio_sub_le {f : ℝ} (hf : 0 < f) (hf1 : f < 1 / 2) :
    |(1 - exp (-f)) / Real.sqrt (5 / 3 * exp (-f) - exp (-2 * f)) - Real.sqrt (3 / 2) * f| ≤
      6 * f ^ 2 := by
  set e := exp (-f) with he
  set u := 1 - e with hu
  have he2 : exp (-2 * f) = e ^ 2 := by rw [he, ← exp_natCast_mul]; ring_nf
  have hlow : 1 - f ≤ e := by have := Real.add_one_le_exp (-f); linarith
  have hhigh : e ≤ 1 - f + f ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -f) (by rw [abs_neg, abs_of_pos hf]; linarith)
    rw [abs_le] at this
    nlinarith [this.2]
  have hu0 : 0 ≤ u := by
    have : e ≤ 1 := by rw [he, exp_le_one_iff]; linarith
    linarith
  have huf : u ≤ f := by linarith
  have hfu : f - u ≤ f ^ 2 := by linarith
  set V := 5 / 3 * e - exp (-2 * f) with hV
  have hV' : V = 2 / 3 + u / 3 - u ^ 2 := by rw [hV, he2, hu]; ring
  have hVlow : 1 / 4 ≤ V := by rw [hV']; nlinarith
  set D := Real.sqrt V with hD
  have hDhalf : 1 / 2 ≤ D := by
    rw [hD, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hVlow
  have hDpos : 0 < D := by linarith
  set E := Real.sqrt (3 / 2) * D with hE
  have hE0 : 0 ≤ E := by positivity
  have hE2 : E ^ 2 = 3 / 2 * V := by
    rw [hE, mul_pow, Real.sq_sqrt (by norm_num), hD, Real.sq_sqrt (by linarith)]
  have hE1 : |E - 1| ≤ 2 * u := by
    have h1 : |E ^ 2 - 1| ≤ 2 * u := by
      rw [hE2, hV', abs_le]
      constructor <;> nlinarith
    have h2 : |E - 1| ≤ |E ^ 2 - 1| := by
      rw [show E ^ 2 - 1 = (E - 1) * (E + 1) by ring, abs_mul]
      have : 1 ≤ |E + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith [abs_nonneg (E - 1)]
    linarith
  have hnum : |u - f * E| ≤ 3 * f ^ 2 := by
    have : u - f * E = (u - f) + f * (1 - E) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hf, abs_sub_comm 1 E, abs_sub_comm u f, abs_of_nonneg (by linarith)]
    nlinarith
  show |u / D - Real.sqrt (3 / 2) * f| ≤ 6 * f ^ 2
  have : u / D - Real.sqrt (3 / 2) * f = (u - f * E) / D := by
    rw [hE]
    field_simp
  rw [this, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  nlinarith [abs_nonneg (u - f * E)]

/-- **Equation (16)** (`thm2:Y`): `E[Y_G]/sqrt(Var[Y_G]) = sqrt(3/2) f + O(f²)` as `f → 0`,
uniformly over the species trees. -/
theorem topoY_standardizedMean :
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → 0 < S.f → S.f < f₀ →
      |standardizedMean S.topoY sourcesLaw - Real.sqrt (3 / 2) * S.f| ≤ C * S.f ^ 2 := by
  refine ⟨6, by norm_num, 1 / 2, by norm_num, fun S hS hf hf1 => ?_⟩
  rw [standardizedMean, topoY_mean S hS, topoY_variance S hS]
  exact abs_topo_ratio_sub_le hf hf1

/-! ### Matching gene trees have shorter terminal branches (`length:shorter`) -/

theorem hasDerivAt_naiveMean (L f : ℝ) :
    HasDerivAt (fun lam => naiveMean lam L f)
      (-L * (1 - exp (-f)) + 2 * f * exp (-f) - 4 * (1 - exp (-f))) 0 := by
  unfold naiveMean
  have h1 : HasDerivAt (fun lam : ℝ => exp (-lam * L)) (-L) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).neg.mul_const L).exp
    convert this using 1
    simp
  have h2 : HasDerivAt (fun lam : ℝ => 1 - exp (-(1 + 2 * lam) * f)) (2 * f * exp (-f)) 0 := by
    have := ((((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).neg).mul_const f).exp
      ).const_sub 1
    convert this using 1
    simp; ring
  have h3 : HasDerivAt (fun lam : ℝ => (1 + 2 * lam) ^ 2) 4 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).pow 2
    convert this using 1
    simp; ring
  have := (h1.mul h2).div h3 (by norm_num)
  convert this using 1
  simp
  ring

theorem hasDerivAt_naiveAltWeight (L f : ℝ) :
    HasDerivAt (fun lam => naiveAltWeight lam L f)
      (exp (-f) / 3 * (-2 * f - L - 8 / 3)) 0 := by
  unfold naiveAltWeight
  have h1 : HasDerivAt (fun lam : ℝ => exp (-((1 + 2 * lam) * f) - lam * L))
      ((-2 * f - L) * exp (-f)) 0 := by
    have := ((((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).mul_const f).neg).sub
      ((hasDerivAt_id' (0 : ℝ)).mul_const L)).exp
    convert this using 1
    simp; ring
  have h2 : HasDerivAt (fun lam : ℝ => (1 + 2 * lam) * (3 + 2 * lam)) 8 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).mul
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 3)
    convert this using 1
    simp; ring
  have := h1.div h2 (by norm_num)
  convert this using 1
  simp
  ring



theorem cherryLength_scaleLength (G : GeneTreeData (Fin 4)) (t : ℝ) (s : QuartetTree (Fin 4)) :
    (G.scaleLength t).cherryLength s = t * G.cherryLength s := by
  simp only [GeneTreeData.cherryLength, GeneTreeData.pairLength, GeneTreeData.scaleLength,
    GeneTreeData.edges, Finset.mul_sum]

theorem weightLength_scaleLength (G : GeneTreeData (Fin 4)) (t : ℝ) (s : QuartetTree (Fin 4)) :
    (G.scaleLength t).weightLength s = exp (-(t * G.cherryLength s)) * G.delta s := by
  rw [GeneTreeData.weightLength, cherryLength_scaleLength]
  rfl

/-- The CU cherry lengths of the true gene tree are almost surely nonnegative. -/
theorem ae_cherryLength_nonneg {S : QuartetSpeciesTree} (hS : S.IsValid)
    (s : QuartetTree (Fin 4)) :
    ∀ᵐ ω ∂sourcesLaw, 0 ≤ (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength s := by
  filter_upwards [(S.geneTree_isValid hS).2] with ω hω
  refine Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun C hC => ?_
  exact hω.len_nonneg C (Finset.mem_filter.1 hC).1

theorem aestronglyMeasurable_cherryLength {S : QuartetSpeciesTree} (hS : S.IsValid)
    {s : QuartetTree (Fin 4)} {a b c d : Fin 4} (hs : s.val = {{a, b}, {c, d}}) (hab : a ≠ b)
    (hcd : c ≠ d) (hne : ({a, b} : Finset (Fin 4)) ≠ {c, d}) :
    AEStronglyMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength s)
      sourcesLaw := by
  refine ((measurable_term (Ψ := fun T => (2 * T.mrca S.leafH {a, b} - S.leafH a - S.leafH b) +
    (2 * T.mrca S.leafH {c, d} - S.leafH c - S.leafH d)) (fun hF =>
      ((((hF.measurable_mrca _ _).const_mul 2).sub_const _).sub_const _).add
        ((((hF.measurable_mrca _ _).const_mul 2).sub_const _).sub_const _)) S
    ).aestronglyMeasurable).congr (ae_posClocks.mono fun ω hω => ?_)
  beta_reduce
  rw [S.geneTree_eq_term ω, (term_wellTimed hS hω).cherryLength (S.term_leafs ω) hs hab hcd hne]

/-- The expectation against the law conditioned on a null measurable set. -/
theorem integral_cond_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    (hs : NullMeasurableSet s μ) (g : Ω → ℝ) :
    ∫ x, g x ∂(ProbabilityTheory.cond μ s) = (μ.real s)⁻¹ * ∫ x, g x * s.indicator 1 x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← integral_indicator₀ hs]
  congr 2
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

/-- **The expectation of the CU cherry length on the event that the gene tree displays a quartet
tree**, from the derivative at `0` of the expectation of its length weight as a function of the
multiplier. -/
theorem integral_cherryLength_mul_delta {S : QuartetSpeciesTree} (hS : S.IsValid)
    {s : QuartetTree (Fin 4)} {a b c d : Fin 4} (hs : s.val = {{a, b}, {c, d}}) (hab : a ≠ b)
    (hcd : c ≠ d) (hne : ({a, b} : Finset (Fin 4)) ≠ {c, d})
    (hDm : AEStronglyMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta s)
      sourcesLaw)
    {Φ : ℝ → ℝ} {Φ' : ℝ}
    (hΦ : ∀ t, 0 ≤ t → ∫ ω, (S.naiveGeneTree t ω).weightLength s ∂sourcesLaw = Φ t)
    (hd : HasDerivAt Φ Φ' 0) :
    ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength s *
      (TimedTree.toGeneTreeData (S.geneTree ω)).delta s ∂sourcesLaw = -Φ' := by
  refine (integral_mul_eq_neg_deriv (aestronglyMeasurable_cherryLength hS hs hab hcd hne) hDm
    (ae_cherryLength_nonneg hS s) (Filter.Eventually.of_forall fun ω => ?_)
    (Filter.Eventually.of_forall fun ω => ?_) (fun t ht => ?_) hd).2
  · simp only [GeneTreeData.delta]; split_ifs <;> norm_num
  · simp only [GeneTreeData.delta]; split_ifs <;> norm_num
  · rw [← hΦ t ht]
    simp only [naiveGeneTree, weightLength_scaleLength]

/-- The conditional expectation of the CU cherry length given that the gene tree displays a
quartet tree. -/
theorem integral_cherryLength_cond {S : QuartetSpeciesTree} (hS : S.IsValid)
    {s : QuartetTree (Fin 4)} {a b c d : Fin 4} (hs : s.val = {{a, b}, {c, d}}) (hab : a ≠ b)
    (hcd : c ≠ d) (hne : ({a, b} : Finset (Fin 4)) ≠ {c, d})
    (hDm : AEStronglyMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta s)
      sourcesLaw)
    {Φ : ℝ → ℝ} {Φ' : ℝ}
    (hΦ : ∀ t, 0 ≤ t → ∫ ω, (S.naiveGeneTree t ω).weightLength s ∂sourcesLaw = Φ t)
    (hd : HasDerivAt Φ Φ' 0) :
    ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength s
        ∂(ProbabilityTheory.cond sourcesLaw
          {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays s}) =
      (Φ 0)⁻¹ * -Φ' := by
  have hs' : NullMeasurableSet {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays s}
      sourcesLaw := by
    have h := hDm.aemeasurable.nullMeasurable (measurableSet_singleton (1 : ℝ))
    have hset : (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta s) ⁻¹' {1} =
        {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays s} := by
      ext ω
      simp [GeneTreeData.delta]
    rwa [hset] at h
  have hind : ∀ ω, {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays s}.indicator 1 ω =
      (TimedTree.toGeneTreeData (S.geneTree ω)).delta s := fun ω => by
    simp [Set.indicator, GeneTreeData.delta]
  have hP : sourcesLaw.real {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays s} = Φ 0 := by
    rw [← hΦ 0 le_rfl]
    have : ∫ ω, (S.naiveGeneTree 0 ω).weightLength s ∂sourcesLaw =
        ∫ ω, {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays s}.indicator 1 ω
          ∂sourcesLaw := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [naiveGeneTree, weightLength_scaleLength, zero_mul, neg_zero, exp_zero, one_mul]
      exact (hind ω).symm
    rw [this, integral_indicator₀ hs']
    simp
  rw [integral_cond_eq hs', hP]
  simp_rw [hind]
  rw [integral_cherryLength_mul_delta hS hs hab hcd hne hDm hΦ hd]

/-- **Gene trees that match the species tree have shorter CU terminal branch lengths on average**
(`length:shorter`, "Weighting by length"). In coalescent units, the expected total length
`l_G(a,b) + l_G(c,d)` of the terminal branches of a true gene tree with topology `ab|cd` (the
species tree's) is smaller than the expected total length `l_G(a,c) + l_G(b,d)` of one with
topology `ac|bd`, and than `l_G(a,d) + l_G(b,c)` of one with topology `ad|bc`, when `f > 0`. -/
theorem length_shorter (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f) :
    ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength quartetABCD
        ∂(cond sourcesLaw {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetABCD}) <
      ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength quartetACBD
        ∂(cond sourcesLaw {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetACBD}) ∧
    ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength quartetABCD
        ∂(cond sourcesLaw {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetABCD}) <
      ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength quartetADBC
        ∂(cond sourcesLaw
          {ω | (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetADBC}) := by
  -- the numbers `δ_G(s)`, as length weights for the multiplier `0`
  have hDab :
      AEStronglyMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD)
        sourcesLaw :=
    (aestronglyMeasurable_naiveW hS 0).congr (ae_of_all _ fun ω =>
      (delta_eq_weightLength_scaleLength_zero _ _).symm)
  have hDac :
      AEStronglyMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD)
        sourcesLaw :=
    (aestronglyMeasurable_weight_acbd hS 0).congr (ae_of_all _ fun ω =>
      (delta_eq_weightLength_scaleLength_zero _ _).symm)
  have hDad :
      AEStronglyMeasurable (fun ω => (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetADBC)
        sourcesLaw :=
    (aestronglyMeasurable_weight_adbc hS 0).congr (ae_of_all _ fun ω =>
      (delta_eq_weightLength_scaleLength_zero _ _).symm)
  -- the conditional expectations, from the expectations of the length weights
  have eab := integral_cherryLength_cond hS quartetABCD_val (by decide) (by decide) (by decide)
    hDab (Φ := fun t => naiveMean t S.L S.f + naiveAltWeight t S.L S.f)
    (fun t ht => integral_naiveW S hS ht)
    ((hasDerivAt_naiveMean S.L S.f).add (hasDerivAt_naiveAltWeight S.L S.f))
  have eac := integral_cherryLength_cond hS quartetACBD_val (by decide) (by decide) (by decide)
    hDac (Φ := fun t => naiveAltWeight t S.L S.f) (fun t ht => integral_weight_acbd S hS ht)
    (hasDerivAt_naiveAltWeight S.L S.f)
  have ead := integral_cherryLength_cond hS quartetADBC_val (by decide) (by decide) (by decide)
    hDad (Φ := fun t => naiveAltWeight t S.L S.f) (fun t ht => integral_weight_adbc S hS ht)
    (hasDerivAt_naiveAltWeight S.L S.f)
  rw [eab, eac, ead]
  simp only [naiveMean, naiveAltWeight, mul_zero, zero_mul, neg_zero, exp_zero, one_mul,
    add_zero, sub_zero, one_pow, div_one, neg_mul]
  -- the comparison: `1 - e^{-f} < f`
  set e := exp (-S.f) with he
  have he0 : 0 < e := exp_pos _
  have ha : 1 - e < S.f := by
    have := add_one_lt_exp (x := -S.f) (by linarith)
    linarith
  have ha0 : 0 < 1 - e := by
    have : e < 1 := by rw [he, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith
  have key : (1 - e + e / 3)⁻¹ * -(-(S.L * (1 - e)) + 2 * S.f * e - 4 * (1 - e) +
      e / 3 * (-(2 * S.f) - S.L - 8 / 3)) < (e / 3)⁻¹ * -(e / 3 * (-(2 * S.f) - S.L - 8 / 3)) := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos he0 ha0, mul_pos he0 (sub_pos.2 ha)]
  exact ⟨key, key⟩

end Wastral
