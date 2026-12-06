module

public import Wastral.External.Degnan2013.FourTaxa
public import Wastral.Basic.Probability.ConcentratedIcc
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The MSC+Error+Support model: Tables 1 and 2, Lemma 1, Proposition 1

Zhang, Mirarab 2022, Material and Methods, "Weighting by Support" and "MSC+Error+Support Model";
the supplement, "Proofs", pp. 28-29.

## The model

Fix a quartet `Q = {a, b, c, d}` whose topology in the species tree is `ab|cd`, and a gene `G`. The
three topologies of `Q` are indexed by `Fin 3`: `0` is the species tree's `ab|cd`, `1` is `ac|bd`,
`2` is `ad|bc`.

* The true gene tree `G*` has the topology `t` with probability `mscProb θ t`, the law of the
  multispecies coalescent on four taxa, `((1 + 2θ)/3, (1 - θ)/3, (1 - θ)/3)` with `θ = 1 - e^{-d}`
  (`mscProb_eq_displayCF`).
* A quality `α = α_{G,Q} ∈ [0, 1]` is drawn independently of `t`, from a law `μ` with mean `ᾱ_Q`
  and variance `σ_α²`.
* Given `α` and `t`, the estimated topology is `e` with probability `estProb p α t e`: the true
  topology with probability `α`, otherwise topology `i` with probability `p i`. The gene's bias
  vector `p` satisfies `|3 p i - 1| ≤ β` (`IsBiasBounded p β`; `β_Q` is the largest such bias
  over the genes). The paper assumes that the support of the estimated topology `e`, hence its
  weight under equation (3), is this same probability `estProb p α t e`.

The joint law of `(α, t, e)` is `supportModel μ θ p`, a measure on `ℝ × Fin 3 × Fin 3`.
Random quantities are functions of `(α, t, e)`: `deltaTrue i` is `δ_{G*}(i)`, `deltaEst j` is
`δ_G(j)`, `weightEst p j` is `w_G(j)`. The conditional expectation of `f` given `α` is the finite
sum `condExp θ p f α`, and `integral_supportModel` integrates it against `μ`.

## Main statements

* `table1`: Table 1, the exact joint probabilities and weights in the worst case `worstP β`.
* `table2_delta`, `table2_weight`: Table 2, the bounds for every bias vector;
  `table2_delta_alt`, `table2_weight_alt`: its bounds for the column `ad|bc`, by the symmetry
  exchanging the two alternatives (`condExp_swap`).
* `lemma1_unweighted`, `lemma1_weighted`: Lemma 1 of the supplement, by the paper's argument: split
  by the true topology (`condExp_sub_eq_sum_deltaTrue`) and bound each cell by Table 2.
* `prop1_unweighted`, `prop1_weighted`: Proposition 1.
* `estLaw_one`, `estLaw_zero_of_unbiased`, `estLaw_worst`: the marginal law of the estimated
  topology at `α = 1`, at `α = β = 0`, and in the worst case.
* `unbiased_gap`, `unbiased_gap_pos_iff`: with no bias the expected gap of unweighted ASTRAL is
  `θ ᾱ`.

The weighted bounds of Table 2, Lemma 1 and Proposition 1 need `β ≤ 1`: the paper's `β_Q` ranges
in `[0, 2]`, and for `β_Q > 1` they are false (`table2_weight_false`, `lemma1_weighted_false`,
`prop1_weighted_false`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open MeasureTheory hiding condExp
open ProbabilityTheory
open scoped ENNReal

namespace Wastral

/-! ### The model -/

/-- The law of the true quartet topology under the multispecies coalescent, `P(δ_{G*}(t) = 1)`:
`(1 + 2θ)/3` for the species tree's topology `t = 0`, `(1 - θ)/3` for each of the others. -/
def mscProb (θ : ℝ) : Fin 3 → ℝ := ![(1 + 2 * θ) / 3, (1 - θ) / 3, (1 - θ) / 3]

/-- The probability that the estimated topology is `e` given the quality `α` and the true topology
`t`: `α [e = t] + (1 - α) p_e`. By the paper's assumption it is also the support of the estimated
topology `e`, hence its weight under equation (3): `α + (1 - α) p_e` if `e = t`, `(1 - α) p_e`
otherwise. -/
def estProb (p : Fin 3 → ℝ) (α : ℝ) (t e : Fin 3) : ℝ :=
  α * (if e = t then 1 else 0) + (1 - α) * p e

/-- `p` is a probability vector on the three topologies with bias at most `β`:
`|3 p_i - 1| ≤ β` for every `i`. The paper's `β_Q` is the largest of these biases over all genes,
so the bias vector of each gene satisfies this. -/
structure IsBiasBounded (p : Fin 3 → ℝ) (β : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1
  abs_le : ∀ i, |3 * p i - 1| ≤ β

/-- The worst case of Table 1: `3 p_1 = 1 - β`, `3 p_2 = 1 + β`, `3 p_3 = 1`, all the bias against
the species tree's topology and toward `ac|bd`. -/
def worstP (β : ℝ) : Fin 3 → ℝ := ![(1 - β) / 3, (1 + β) / 3, 1 / 3]

/-- The conditional expectation `E[f | α]` of a random quantity `f(α, t, e)` given the quality `α`:
the true topology `t` has law `mscProb θ` (independent of `α`) and the estimated topology `e` has
law `estProb p α t`. -/
def condExp (θ : ℝ) (p : Fin 3 → ℝ) (f : ℝ → Fin 3 → Fin 3 → ℝ) (α : ℝ) : ℝ :=
  ∑ t, ∑ e, mscProb θ t * estProb p α t e * f α t e

/-- `δ_{G*}(i)`: the true topology is `i`. -/
def deltaTrue (i : Fin 3) : ℝ → Fin 3 → Fin 3 → ℝ := fun _ t _ => if t = i then 1 else 0

/-- `δ_G(j)`: the estimated topology is `j`. -/
def deltaEst (j : Fin 3) : ℝ → Fin 3 → Fin 3 → ℝ := fun _ _ e => if e = j then 1 else 0

/-- `w_G(j)`, the weight of the topology `j` in the estimated gene tree under equation (3): its
support `estProb p α t j` if the estimated topology is `j`, and `0` otherwise. -/
def weightEst (p : Fin 3 → ℝ) (j : Fin 3) : ℝ → Fin 3 → Fin 3 → ℝ :=
  fun α t e => if e = j then estProb p α t e else 0

/-- A random quantity `f(α, t, e)` as a function on the sample space `ℝ × Fin 3 × Fin 3`. -/
def onSample (f : ℝ → Fin 3 → Fin 3 → ℝ) (x : ℝ × Fin 3 × Fin 3) : ℝ := f x.1 x.2.1 x.2.2

/-- **The MSC+Error+Support model** (`model:support`) for one quartet and one gene: the joint law of
the quality `α`, the true topology `t` and the estimated topology `e`. The quality has law `μ`;
given `α`, the pair `(t, e)` has probability `mscProb θ t * estProb p α t e`. -/
def supportModel (μ : Measure ℝ) (θ : ℝ) (p : Fin 3 → ℝ) : Measure (ℝ × Fin 3 × Fin 3) :=
  ∑ t : Fin 3, ∑ e : Fin 3,
    (μ.withDensity fun α => ENNReal.ofReal (mscProb θ t * estProb p α t e)).map
      fun α => (α, t, e)

/-- The law of the estimated topology given the quality `α`: `P(δ_G(e) = 1 | α)`. -/
def estLaw (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (e : Fin 3) : ℝ := condExp θ p (deltaEst e) α

/-! ### The model is the multispecies coalescent with errors -/

/-- **The quartet probabilities of the multispecies coalescent** (`msc-quartet`, Degnan 2013).
For a binary species tree `σ` on four taxa whose internal edge has the side `B` (of coalescent
length `t = σ.unrootedLength B`), label the three quartet trees `q 0, q 1, q 2` with `q 0` the one
with cherry `B` (the species tree's). The probability that the unrooted gene tree displays `q i` is
`mscProb θ i` with `θ = 1 - e^{-t}`. -/
theorem mscProb_eq_displayCF {X : Type*} [Fintype X] [DecidableEq X] (hX : Fintype.card X = 4)
    (σ : SpeciesTree X) (hσ : σ.IsBinary) {B : Finset X} (hB : B ∈ unroot σ.clusters)
    (q : Fin 3 → QuartetTree X) (hq : Function.Injective q) (hq0 : B ∈ (q 0).val) (i : Fin 3) :
    displayCF (σ.rootedDist id) unroot (q i) =
      mscProb (External.Degnan2013.theta (σ.unrootedLength B)) i := by
  have htaxa : ∀ k, (q k).taxa = univ := fun k =>
    eq_univ_of_card _ (by rw [(q k).card_taxa, hX])
  have hT : IsUnrootedTree (unroot σ.clusters) := ⟨σ.clusters, σ.isHierarchy, rfl⟩
  have hd0 : Displays (unroot σ.clusters) (q 0) :=
    ⟨B, hB, by rw [htaxa, inter_univ]; exact hq0⟩
  have hnd : ∀ k, k ≠ 0 → ¬ Displays (unroot σ.clusters) (q k) := fun k hk hd =>
    hk (hq (hT.displays_unique hd hd0 (by rw [htaxa, htaxa])))
  fin_cases i
  · simpa [mscProb] using External.Degnan2013.displayCF_matching hX σ hσ hq0 hB
  · simpa [mscProb] using
      External.Degnan2013.displayCF_other hX σ hσ hB ((q 0).card_of_mem hq0) (hnd 1 (by decide))
  · simpa [mscProb] using
      External.Degnan2013.displayCF_other hX σ hσ hB ((q 0).card_of_mem hq0) (hnd 2 (by decide))

/-! ### The support model is a probability law -/

/-- The MSC probabilities are nonnegative for `θ ∈ [0, 1]`. -/
theorem mscProb_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (t : Fin 3) : 0 ≤ mscProb θ t := by
  obtain ⟨h0, h1⟩ := hθ
  fin_cases t <;> simp [mscProb] <;> linarith

/-- The MSC probabilities are at most `1` for `θ ∈ [0, 1]`. -/
theorem mscProb_le_one {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (t : Fin 3) : mscProb θ t ≤ 1 := by
  obtain ⟨h0, h1⟩ := hθ
  fin_cases t <;> simp [mscProb] <;> linarith

/-- The MSC probabilities of the three topologies sum to `1`. -/
theorem sum_mscProb (θ : ℝ) : ∑ t, mscProb θ t = 1 := by
  simp [mscProb, Fin.sum_univ_three]
  ring

/-- The error probabilities are at most `1`. -/
theorem IsBiasBounded.le_one {p : Fin 3 → ℝ} {β : ℝ} (hp : IsBiasBounded p β) (i : Fin 3) :
    p i ≤ 1 := by
  have h := hp.sum_eq_one
  have hn := hp.nonneg
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp <;> linarith [hn 0, hn 1, hn 2]

/-- The probability of an estimated topology is nonnegative for a quality in `[0, 1]`. -/
theorem estProb_nonneg {p : Fin 3 → ℝ} {β α : ℝ} (hp : IsBiasBounded p β)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (t e : Fin 3) : 0 ≤ estProb p α t e := by
  have := hp.nonneg e
  unfold estProb
  split_ifs <;> nlinarith [hα.1, hα.2]

/-- The probability of an estimated topology is at most `1` for a quality in `[0, 1]`. -/
theorem estProb_le_one {p : Fin 3 → ℝ} {β α : ℝ} (hp : IsBiasBounded p β)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (t e : Fin 3) : estProb p α t e ≤ 1 := by
  have := hp.le_one e
  unfold estProb
  split_ifs <;> nlinarith [hα.1, hα.2, hp.nonneg e]

/-- Given the quality and the true topology, the estimated topology has total probability `1`. -/
theorem sum_estProb {p : Fin 3 → ℝ} (hp : ∑ i, p i = 1) (α : ℝ) (t : Fin 3) :
    ∑ e, estProb p α t e = 1 := by
  simp [estProb, Finset.sum_add_distrib, ← Finset.mul_sum, hp]

/-- The probability of an estimated topology is continuous in the quality. -/
theorem continuous_estProb (p : Fin 3 → ℝ) (t e : Fin 3) :
    Continuous fun α => estProb p α t e := by
  unfold estProb
  fun_prop

/-- The density of the component `(t, e)` of the support model is measurable in `α`. -/
theorem measurable_supportDensity (θ : ℝ) (p : Fin 3 → ℝ) (t e : Fin 3) :
    Measurable fun α => ENNReal.ofReal (mscProb θ t * estProb p α t e) :=
  ((continuous_const.mul (continuous_estProb p t e)).measurable).ennreal_ofReal

/-- The support model gives to `{α ∈ A, t ∈ S}` the mass `μ(A) ∑_{t ∈ S} P(t)`. -/
theorem supportModel_apply_inter {μ : Measure ℝ} (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) {A : Set ℝ}
    (hA : MeasurableSet A) (S : Set (Fin 3)) :
    supportModel μ θ p ((fun x => x.1) ⁻¹' A ∩ (fun x => x.2.1) ⁻¹' S) =
      μ A * ∑ t, S.indicator (fun t => ENNReal.ofReal (mscProb θ t)) t := by
  have hE : MeasurableSet ((fun x : ℝ × Fin 3 × Fin 3 => x.1) ⁻¹' A ∩ (fun x => x.2.1) ⁻¹' S) :=
    (measurable_fst hA).inter (measurable_snd.fst MeasurableSet.of_discrete)
  have hae := ae_mem_Icc_of_measure_compl_Icc_eq_zero hμ
  simp only [supportModel, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [Measure.map_apply measurable_prodMk_right hE]
  by_cases ht : t ∈ S
  · have hpre : ∀ e : Fin 3, (fun α : ℝ => (α, t, e)) ⁻¹'
        ((fun x : ℝ × Fin 3 × Fin 3 => x.1) ⁻¹' A ∩ (fun x => x.2.1) ⁻¹' S) = A := by
      intro e
      ext α
      simp [ht]
    simp_rw [hpre, withDensity_apply _ hA]
    rw [← lintegral_finsetSum _ fun e _ => measurable_supportDensity θ p t e,
      Set.indicator_of_mem ht,
      setLIntegral_congr_fun_ae hA (g := fun _ => ENNReal.ofReal (mscProb θ t)) ?_]
    · rw [setLIntegral_const, mul_comm]
    · filter_upwards [hae] with α hα _
      rw [← ENNReal.ofReal_sum_of_nonneg fun e _ =>
        mul_nonneg (mscProb_nonneg hθ t) (estProb_nonneg hp hα t e),
        ← Finset.mul_sum, sum_estProb hp.sum_eq_one, mul_one]
  · have hpre : ∀ e : Fin 3, (fun α : ℝ => (α, t, e)) ⁻¹'
        ((fun x : ℝ × Fin 3 × Fin 3 => x.1) ⁻¹' A ∩ (fun x => x.2.1) ⁻¹' S) = ∅ := by
      intro e
      ext α
      simp [ht]
    simp [hpre, Set.indicator_of_notMem ht]

/-- The MSC probabilities, in `ℝ≥0∞`, sum to `1`. -/
theorem sum_indicator_univ_mscProb {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t, (Set.univ : Set (Fin 3)).indicator (fun t => ENNReal.ofReal (mscProb θ t)) t = 1 := by
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mscProb_nonneg hθ t, sum_mscProb,
    ENNReal.ofReal_one]

/-- The support model is a probability measure. -/
theorem isProbabilityMeasure_supportModel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) : IsProbabilityMeasure (supportModel μ θ p) := by
  constructor
  have h := supportModel_apply_inter hμ hθ hp MeasurableSet.univ Set.univ
  rw [Set.preimage_univ, Set.preimage_univ, Set.inter_univ, measure_univ (μ := μ), one_mul,
    sum_indicator_univ_mscProb hθ] at h
  exact h

/-- Under the support model the quality lies in `[0, 1]` almost surely. -/
theorem ae_supportModel_mem_Icc {μ : Measure ℝ} (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) :
    ∀ᵐ x ∂supportModel μ θ p, x.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have h := supportModel_apply_inter hμ hθ hp
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).compl Set.univ
  rw [Set.preimage_univ, Set.inter_univ, hμ, zero_mul] at h
  exact h

/-- The expectation under the support model of a measurable random quantity, bounded for
qualities in `[0, 1]`, is the expectation over `α ~ μ` of its conditional expectation given
`α`. -/
theorem integral_supportModel_of_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) {F : ℝ × Fin 3 × Fin 3 → ℝ} (hF : Measurable F)
    (hFb : ∃ C, ∀ x : ℝ × Fin 3 × Fin 3, x.1 ∈ Set.Icc (0 : ℝ) 1 → |F x| ≤ C) :
    ∫ x, F x ∂supportModel μ θ p = ∫ α, condExp θ p (fun α t e => F (α, t, e)) α ∂μ := by
  have := isProbabilityMeasure_supportModel hμ hθ hp
  obtain ⟨C, hC⟩ := hFb
  have hae := ae_mem_Icc_of_measure_compl_Icc_eq_zero hμ
  have hFi : Integrable F (supportModel μ θ p) := by
    refine Integrable.of_bound hF.aestronglyMeasurable C ?_
    filter_upwards [ae_supportModel_mem_Icc hμ hθ hp] with x hx
    rw [Real.norm_eq_abs]
    exact hC x hx
  unfold supportModel at hFi
  have hFte := fun t e =>
    integrable_finsetSum_measure.1 (integrable_finsetSum_measure.1 hFi t (mem_univ t)) e
      (mem_univ e)
  have hterm : ∀ t e, Integrable (fun α => mscProb θ t * estProb p α t e * F (α, t, e)) μ := by
    intro t e
    refine Integrable.of_bound ?_ C ?_
    · exact ((continuous_const.mul (continuous_estProb p t e)).measurable.mul
        (hF.comp measurable_prodMk_right)).aestronglyMeasurable
    · filter_upwards [hae] with α hα
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mscProb_nonneg hθ t),
        abs_of_nonneg (estProb_nonneg hp hα t e)]
      have h3 : |F (α, t, e)| ≤ C := hC _ hα
      have h5 : mscProb θ t * estProb p α t e ≤ 1 := by
        nlinarith [mscProb_nonneg hθ t, estProb_nonneg hp hα t e, mscProb_le_one hθ t,
          estProb_le_one hp hα t e]
      calc mscProb θ t * estProb p α t e * |F (α, t, e)| ≤ 1 * |F (α, t, e)| :=
            mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
        _ ≤ C := by linarith
  unfold supportModel condExp
  rw [integral_finsetSum_measure fun t _ => integrable_finsetSum_measure.2 fun e _ => hFte t e,
    integral_finsetSum _ fun t _ => integrable_finsetSum _ fun e _ => hterm t e]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum_measure fun e _ => hFte t e, integral_finsetSum _ fun e _ => hterm t e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_map measurable_prodMk_right.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_supportDensity θ p t e)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hae] with α hα
  rw [ENNReal.toReal_ofReal (mul_nonneg (mscProb_nonneg hθ t) (estProb_nonneg hp hα t e)),
    smul_eq_mul]

/-- The expectation of a bounded random quantity under the support model is the expectation over
`α ~ μ` of its conditional expectation given `α`. -/
theorem integral_supportModel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) {F : ℝ × Fin 3 × Fin 3 → ℝ} (hF : Measurable F)
    (hFb : ∃ C, ∀ x, |F x| ≤ C) :
    ∫ x, F x ∂supportModel μ θ p = ∫ α, condExp θ p (fun α t e => F (α, t, e)) α ∂μ := by
  obtain ⟨C, hC⟩ := hFb
  exact integral_supportModel_of_bound hμ hθ hp hF ⟨C, fun x _ => hC x⟩

/-- In the support model the quality `α` is independent of the true topology `t`, as the paper
assumes ("`α_{G,Q}` is independently drawn from the topology of `G*`"). -/
theorem indepFun_supportModel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) :
    IndepFun (fun x : ℝ × Fin 3 × Fin 3 => x.1) (fun x => x.2.1) (supportModel μ θ p) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A S hA _
  have h1 := supportModel_apply_inter hμ hθ hp hA Set.univ
  have h2 := supportModel_apply_inter hμ hθ hp MeasurableSet.univ S
  rw [Set.preimage_univ, Set.inter_univ, sum_indicator_univ_mscProb hθ, mul_one] at h1
  rw [Set.preimage_univ, Set.univ_inter, measure_univ (μ := μ), one_mul] at h2
  rw [supportModel_apply_inter hμ hθ hp hA S, h1, h2]

/-- A random quantity continuous in the quality, as a function on the sample space, is
continuous. -/
theorem continuous_onSample {f : ℝ → Fin 3 → Fin 3 → ℝ}
    (hf : ∀ t e, Continuous fun α => f α t e) : Continuous (onSample f) :=
  continuous_prod_of_discrete_right.2 fun y => hf y.1 y.2

/-- The conditional expectation of a random quantity continuous in the quality is continuous in
the quality. -/
theorem continuous_condExp (θ : ℝ) (p : Fin 3 → ℝ) {f : ℝ → Fin 3 → Fin 3 → ℝ}
    (hf : ∀ t e, Continuous fun α => f α t e) : Continuous (condExp θ p f) := by
  unfold condExp
  exact continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun e _ =>
    (continuous_const.mul (continuous_estProb p t e)).mul (hf t e)

/-- The expectation under the support model of a random quantity continuous in the quality is the
expectation over `α ~ μ` of its conditional expectation given `α`. -/
theorem integral_onSample_supportModel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) {f : ℝ → Fin 3 → Fin 3 → ℝ}
    (hf : ∀ t e, Continuous fun α => f α t e) :
    ∫ x, onSample f x ∂supportModel μ θ p = ∫ α, condExp θ p f α ∂μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ :
    IsCompact (Set.univ : Set (Fin 3 × Fin 3)))).exists_bound_of_continuousOn
      (continuous_onSample hf).continuousOn
  exact integral_supportModel_of_bound hμ hθ hp (continuous_onSample hf).measurable
    ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x ⟨hx, Set.mem_univ _⟩⟩

/-- `δ_G(j)` is continuous (constant) in the quality. -/
theorem continuous_deltaEst (j t e : Fin 3) : Continuous fun α => deltaEst j α t e :=
  continuous_const

/-- `w_G(j)` is continuous in the quality. -/
theorem continuous_weightEst (p : Fin 3 → ℝ) (j t e : Fin 3) :
    Continuous fun α => weightEst p j α t e := by
  unfold weightEst
  split_ifs
  · exact continuous_estProb p t e
  · exact continuous_const

/-! ### Splitting by the true topology, and the symmetry of the alternatives -/

/-- **Splitting by the true topology**: `E[f - g | α] = E[(f - g)(δ_{G*}(ab|cd) + δ_{G*}(ac|bd) +
δ_{G*}(ad|bc)) | α]`, the sum over the true topology `t` of
`E[δ_{G*}(t) f | α] - E[δ_{G*}(t) g | α]`. -/
theorem condExp_sub_eq_sum_deltaTrue (θ : ℝ) (p : Fin 3 → ℝ) (f g : ℝ → Fin 3 → Fin 3 → ℝ)
    (α : ℝ) :
    condExp θ p (f - g) α =
      ∑ t, (condExp θ p (deltaTrue t * f) α - condExp θ p (deltaTrue t * g) α) := by
  simp only [condExp, deltaTrue, Fin.sum_univ_three, Pi.sub_apply, Pi.mul_apply]
  simp
  ring

/-- Exchanging the error probabilities of `ac|bd` and `ad|bc` keeps the bias bound. -/
theorem IsBiasBounded.comp_swap {p : Fin 3 → ℝ} {β : ℝ} (hp : IsBiasBounded p β) :
    IsBiasBounded (p ∘ Equiv.swap 1 2) β :=
  ⟨fun _ => hp.nonneg _, (Equiv.sum_comp (Equiv.swap 1 2) p).trans hp.sum_eq_one,
    fun _ => hp.abs_le _⟩

/-- **The symmetry of the alternatives**: exchanging `ac|bd` and `ad|bc`, in the bias vector and in
the random quantity, leaves the conditional expectation unchanged, since the multispecies coalescent
gives the two alternatives the same probability. -/
theorem condExp_swap (θ : ℝ) (p : Fin 3 → ℝ) (f : ℝ → Fin 3 → Fin 3 → ℝ) (α : ℝ) :
    condExp θ (p ∘ Equiv.swap 1 2) (fun α t e => f α (Equiv.swap 1 2 t) (Equiv.swap 1 2 e)) α =
      condExp θ p f α := by
  simp [condExp, Fin.sum_univ_three, estProb, mscProb, Equiv.swap_apply_def]
  ring

/-! ### The law of the estimated topology -/

/-- **The estimated topology at `α = 1`** (`model:alpha1`, first part): "The estimated gene tree
distribution matches the MSC model when `α_{G,Q} = 1`". -/
theorem estLaw_one (θ : ℝ) (p : Fin 3 → ℝ) : estLaw θ p 1 = mscProb θ := by
  funext e
  fin_cases e <;> simp [estLaw, condExp, deltaEst, estProb, mscProb]

/-- **The estimated topology at `α = β = 0`** (`model:alpha1`, second part): the estimated gene
tree distribution "is uniformly random when `α_{G,Q} = β_Q = 0`". -/
theorem estLaw_zero_of_unbiased (θ : ℝ) {p : Fin 3 → ℝ} (hp : IsBiasBounded p 0) :
    estLaw θ p 0 = fun _ => 1 / 3 := by
  funext e
  have h := hp.abs_le e
  have he : p e = 1 / 3 := by
    have : |3 * p e - 1| = 0 := le_antisymm h (abs_nonneg _)
    rw [abs_eq_zero] at this
    linarith
  simp only [estLaw, condExp, deltaEst, estProb, Fin.sum_univ_three]
  fin_cases e <;> simp_all [mscProb] <;> ring

/-- **The estimated topology in the worst case** (`model:worst`). With `3 p_1 = 1 - β`,
`3 p_2 = 1 + β`, `3 p_3 = 1`, the law of the estimated topology is
`α (1/3)(1 + 2θ, 1 - θ, 1 - θ) + (1/3)(1 - α)(1 - β, 1 + β, 1)`. -/
theorem estLaw_worst (θ α β : ℝ) :
    estLaw θ (worstP β) α =
      fun e => α * (1 / 3 * ![1 + 2 * θ, 1 - θ, 1 - θ] e) +
        1 / 3 * (1 - α) * ![1 - β, 1 + β, 1] e := by
  funext e
  fin_cases e <;>
    simp [estLaw, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three] <;> ring

/-! ### Table 1 -/

/-- The `δ` half of Table 1: the entry in row `e` (estimated topology) and column `t` (true
topology) is `E[δ_{G*}(t) δ_G(e) | α]` in the worst case. -/
def table1Delta (θ α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3 * (1 + 2 * θ) * (α + 1 / 3 * (1 - α) * (1 - β)),
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β)),
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β));
    1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α) * (1 + β)),
      1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α) * (1 + β)),
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 + β));
    1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α)),
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α)),
      1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α))]

/-- The `w` half of Table 1: the entry in row `e` and column `t` is `E[δ_{G*}(t) w_G(e) | α]` in
the worst case. -/
def table1Weight (θ α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3 * (1 + 2 * θ) * (α + 1 / 3 * (1 - α) * (1 - β)) ^ 2,
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β)) ^ 2,
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β)) ^ 2;
    1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α) * (1 + β)) ^ 2,
      1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α) * (1 + β)) ^ 2,
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 + β)) ^ 2;
    1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α)) ^ 2,
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α)) ^ 2,
      1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α)) ^ 2]

/-- **Table 1** (`tab:1`). In the worst case `3 p_1 = 1 - β`, `3 p_2 = 1 + β`, `3 p_3 = 1`, the
joint probabilities `E[δ_{G*}(t) δ_G(e) | α]` and the expected weights `E[δ_{G*}(t) w_G(e) | α]` are
the entries of `table1Delta` and `table1Weight`. -/
theorem table1 (θ α β : ℝ) (e t : Fin 3) :
    condExp θ (worstP β) (deltaTrue t * deltaEst e) α = table1Delta θ α β e t ∧
      condExp θ (worstP β) (deltaTrue t * weightEst (worstP β) e) α =
        table1Weight θ α β e t := by
  fin_cases e <;> fin_cases t <;>
    simp [condExp, deltaTrue, deltaEst, weightEst, estProb, mscProb, worstP, table1Delta,
      table1Weight] <;> constructor <;> ring

/-! ### Table 2 -/

/-- **Table 2, joint probabilities** (`tab:2`, the `δ` half). For every bias vector with bias at
most `β`, the entries `E[δ_{G*}(i) δ_G(j) | α]` for the true topology `i` (rows `ab|cd`, `ac|bd`,
`ad|bc`) and the estimated topologies `j = ab|cd`, `ac|bd` (columns) satisfy, in the order
`(ab|cd, ab|cd)`, `(ab|cd, ac|bd)`, `(ac|bd, ab|cd)`, `(ac|bd, ac|bd)`, `(ad|bc, ab|cd)`,
`(ad|bc, ac|bd)`, the inequalities of the paper's table. -/
theorem table2_delta {θ α β : ℝ} {p : Fin 3 → ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hp : IsBiasBounded p β) :
    1 / 3 * (1 + 2 * θ) * (α + 1 / 3 * (1 - α) * (1 - β)) ≤
        condExp θ p (deltaTrue 0 * deltaEst 0) α ∧
      condExp θ p (deltaTrue 0 * deltaEst 1) α ≤
        1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α) * (1 + β)) ∧
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β)) ≤
        condExp θ p (deltaTrue 1 * deltaEst 0) α ∧
      condExp θ p (deltaTrue 1 * deltaEst 1) α ≤
        1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α) * (1 + β)) ∧
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β)) ≤
        condExp θ p (deltaTrue 2 * deltaEst 0) α ∧
      condExp θ p (deltaTrue 2 * deltaEst 1) α ≤
        1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 + β)) := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h0 := abs_le.1 (hp.abs_le 0)
  have h1 := abs_le.1 (hp.abs_le 1)
  have a0 : 0 ≤ (1 - α) * (p 0 - (1 - β) / 3) := mul_nonneg (by linarith) (by linarith)
  have a1 : 0 ≤ (1 - α) * ((1 + β) / 3 - p 1) := mul_nonneg (by linarith) (by linarith)
  have m0 : 0 ≤ (1 + 2 * θ) / 3 := by linarith
  have m1 : 0 ≤ (1 - θ) / 3 := by linarith
  simp [condExp, deltaTrue, deltaEst, estProb, mscProb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg m0 a0, mul_nonneg m0 a1, mul_nonneg m1 a0, mul_nonneg m1 a1]

/-- **Table 2, expected weights** (`tab:2`, the `w` half). For every bias vector with bias at most
`β ≤ 1`, the entries `E[δ_{G*}(i) w_G(j) | α]`, in the order of `table2_delta`, satisfy the
inequalities of the paper's table. The printed table allows `β_Q ∈ [0, 2]`; its lower bounds (the
column `w_G(ab|cd)`) are false for `β_Q > 1` (`table2_weight_false`). -/
theorem table2_weight {θ α β : ℝ} {p : Fin 3 → ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hp : IsBiasBounded p β) (hβ : β ≤ 1) :
    1 / 3 * (1 + 2 * θ) * (α + 1 / 3 * (1 - α) * (1 - β)) ^ 2 ≤
        condExp θ p (deltaTrue 0 * weightEst p 0) α ∧
      condExp θ p (deltaTrue 0 * weightEst p 1) α ≤
        1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α) * (1 + β)) ^ 2 ∧
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β)) ^ 2 ≤
        condExp θ p (deltaTrue 1 * weightEst p 0) α ∧
      condExp θ p (deltaTrue 1 * weightEst p 1) α ≤
        1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α) * (1 + β)) ^ 2 ∧
      1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 - β)) ^ 2 ≤
        condExp θ p (deltaTrue 2 * weightEst p 0) α ∧
      condExp θ p (deltaTrue 2 * weightEst p 1) α ≤
        1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 + β)) ^ 2 := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h0 := abs_le.1 (hp.abs_le 0)
  have h1 := abs_le.1 (hp.abs_le 1)
  have m0 : 0 ≤ (1 + 2 * θ) / 3 := by linarith
  have m1 : 0 ≤ (1 - θ) / 3 := by linarith
  have L00 : α + 1 / 3 * (1 - α) * (1 - β) ≤ α + (1 - α) * p 0 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - α by linarith) (show 0 ≤ p 0 - (1 - β) / 3 by linarith)]
  have L00' : 0 ≤ α + 1 / 3 * (1 - α) * (1 - β) := by nlinarith
  have L0 : 1 / 3 * (1 - α) * (1 - β) ≤ (1 - α) * p 0 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - α by linarith) (show 0 ≤ p 0 - (1 - β) / 3 by linarith)]
  have L0' : 0 ≤ 1 / 3 * (1 - α) * (1 - β) := by
    have : 0 ≤ (1 - α) * (1 - β) := mul_nonneg (by linarith) (by linarith)
    linarith
  have U1 : (1 - α) * p 1 ≤ 1 / 3 * (1 - α) * (1 + β) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - α by linarith) (show 0 ≤ (1 + β) / 3 - p 1 by linarith)]
  have U1' : 0 ≤ (1 - α) * p 1 := mul_nonneg (by linarith) (hp.nonneg 1)
  have U11 : α + (1 - α) * p 1 ≤ α + 1 / 3 * (1 - α) * (1 + β) := by linarith
  have sq1 := pow_le_pow_left₀ L00' L00 2
  have sq2 := pow_le_pow_left₀ L0' L0 2
  have sq3 := pow_le_pow_left₀ U1' U1 2
  have sq4 := pow_le_pow_left₀ (by linarith) U11 2
  have e : ∀ i j : Fin 3, condExp θ p (deltaTrue i * weightEst p j) α =
      mscProb θ i * (α * (if j = i then 1 else 0) + (1 - α) * p j) ^ 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [condExp, deltaTrue, weightEst, estProb, mscProb] <;> ring
  simp only [e, mscProb]
  simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left sq1 m0]
  · nlinarith [mul_le_mul_of_nonneg_left sq3 m0]
  · nlinarith [mul_le_mul_of_nonneg_left sq2 m1]
  · nlinarith [mul_le_mul_of_nonneg_left sq4 m1]
  · nlinarith [mul_le_mul_of_nonneg_left sq2 m1]
  · nlinarith [mul_le_mul_of_nonneg_left sq3 m1]

/-- The `w` lower bounds of Table 2 are false for `β_Q > 1`: with `p = (0, 1, 0)`, whose bias is
`2`, and `α = 0`, the entry `E[δ_{G*}(ab|cd) w_G(ab|cd) | α]` is `0`, below the printed bound
`(1/3)(1 + 2θ)(1/9)`. -/
theorem table2_weight_false (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsBiasBounded ![0, 1, 0] 2 ∧
      condExp θ ![0, 1, 0] (deltaTrue 0 * weightEst ![0, 1, 0] 0) 0 <
        1 / 3 * (1 + 2 * θ) * (0 + 1 / 3 * (1 - 0) * (1 - 2)) ^ 2 := by
  refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three],
    fun i => by fin_cases i <;> norm_num [abs_le]⟩, ?_⟩
  simp [condExp, deltaTrue, weightEst, estProb, mscProb]
  nlinarith [hθ.1]

/-- **Table 2 for the column `ad|bc`, joint probabilities** (`tab:2`, `prop:1:alt`). Table 2's upper
bounds for the estimated topology `ad|bc`: for every bias vector with bias at most `β`, the entries
`E[δ_{G*}(i) δ_G(ad|bc) | α]` for the true topologies `i = ab|cd`, `ac|bd`, `ad|bc` are at most the
bounds of the column `δ_G(ac|bd)` in the rows `ab|cd`, `ad|bc`, `ac|bd`, by the symmetry exchanging
the two alternatives. -/
theorem table2_delta_alt {θ α β : ℝ} {p : Fin 3 → ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hp : IsBiasBounded p β) :
    condExp θ p (deltaTrue 0 * deltaEst 2) α ≤
        1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α) * (1 + β)) ∧
      condExp θ p (deltaTrue 1 * deltaEst 2) α ≤
        1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 + β)) ∧
      condExp θ p (deltaTrue 2 * deltaEst 2) α ≤
        1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α) * (1 + β)) := by
  have hc : ∀ t, condExp θ p (deltaTrue t * deltaEst 2) α =
      condExp θ (p ∘ Equiv.swap 1 2) (deltaTrue (Equiv.swap 1 2 t) * deltaEst 1) α := fun t => by
    rw [← condExp_swap θ p]
    congr 1
    funext a t' e'
    simp [deltaTrue, deltaEst, Equiv.swap_apply_eq_iff]
  obtain ⟨-, h01, -, h11, -, h21⟩ := table2_delta hθ hα hp.comp_swap
  rw [hc, hc, hc, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact ⟨h01, h21, h11⟩

/-- **Table 2 for the column `ad|bc`, expected weights** (`tab:2`, `prop:1:alt`). Table 2's upper
bounds for the weight of `ad|bc`: for every bias vector with bias at most `β ≤ 1`, the entries
`E[δ_{G*}(i) w_G(ad|bc) | α]` for `i = ab|cd`, `ac|bd`, `ad|bc` are at most the bounds of the
column `w_G(ac|bd)` in the rows `ab|cd`, `ad|bc`, `ac|bd`, by the symmetry exchanging the two
alternatives. -/
theorem table2_weight_alt {θ α β : ℝ} {p : Fin 3 → ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hp : IsBiasBounded p β) (hβ : β ≤ 1) :
    condExp θ p (deltaTrue 0 * weightEst p 2) α ≤
        1 / 3 * (1 + 2 * θ) * (1 / 3 * (1 - α) * (1 + β)) ^ 2 ∧
      condExp θ p (deltaTrue 1 * weightEst p 2) α ≤
        1 / 3 * (1 - θ) * (1 / 3 * (1 - α) * (1 + β)) ^ 2 ∧
      condExp θ p (deltaTrue 2 * weightEst p 2) α ≤
        1 / 3 * (1 - θ) * (α + 1 / 3 * (1 - α) * (1 + β)) ^ 2 := by
  have hc : ∀ t, condExp θ p (deltaTrue t * weightEst p 2) α =
      condExp θ (p ∘ Equiv.swap 1 2)
        (deltaTrue (Equiv.swap 1 2 t) * weightEst (p ∘ Equiv.swap 1 2) 1) α := fun t => by
    rw [← condExp_swap θ p]
    congr 1
    funext a t' e'
    simp [deltaTrue, weightEst, estProb, Equiv.swap_apply_eq_iff]
  obtain ⟨-, h01, -, h11, -, h21⟩ := table2_weight hθ hα hp.comp_swap hβ
  rw [hc, hc, hc, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact ⟨h01, h21, h11⟩

/-! ### Lemma 1 -/

/-- The unweighted gap `E[δ_G(ab|cd) - δ_G(j) | α]` at `θ` is its value at `θ = 0` plus `θ α`. -/
theorem condExp_deltaGap_eq {j : Fin 3} (hj : j ≠ 0) (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) :
    condExp θ p (deltaEst 0 - deltaEst j) α =
      condExp 0 p (deltaEst 0 - deltaEst j) α + θ * α := by
  obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  all_goals simp [condExp, deltaEst, estProb, mscProb, Fin.sum_univ_three]; ring

/-- **Lemma 1, unweighted** (`supp:lem1`, first inequality; `prop:1:alt` for `j = 2`). For each
estimated gene tree with a given quality `α`, and each alternative topology `j` (`ac|bd` or
`ad|bc`), `E[δ_G(ab|cd) - δ_G(j) | α] ≥ θ α - (2/3)(1 - α) β`. It holds for every `θ`. -/
theorem lemma1_unweighted {θ α β : ℝ} {p : Fin 3 → ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp : IsBiasBounded p β) {j : Fin 3} (hj : j ≠ 0) :
    θ * α - 2 / 3 * (1 - α) * β ≤ condExp θ p (deltaEst 0 - deltaEst j) α := by
  -- for `θ ∈ [0, 1]`: split by the true topology and bound each cell by Table 2
  have key : ∀ θ' ∈ Set.Icc (0 : ℝ) 1,
      θ' * α - 2 / 3 * (1 - α) * β ≤ condExp θ' p (deltaEst 0 - deltaEst j) α := by
    intro θ' hθ'
    rw [condExp_sub_eq_sum_deltaTrue, Fin.sum_univ_three]
    obtain ⟨h00, h01, h10, h11, h20, h21⟩ := table2_delta hθ' hα hp
    obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    · linarith
    · obtain ⟨h02, h12, h22⟩ := table2_delta_alt hθ' hα hp
      linarith
  -- for any other `θ`, the gap is its value at `θ = 0` plus `θ α`
  by_cases hθ : θ ∈ Set.Icc (0 : ℝ) 1
  · exact key θ hθ
  · rw [condExp_deltaGap_eq hj]
    linarith [key 0 ⟨le_rfl, zero_le_one⟩]

/-- **Lemma 1, weighted** (`supp:lem1`, second inequality; `prop:1:alt` for `j = 2`). For each
estimated gene tree with a given quality `α`, and each alternative topology `j`,
`E[w_G(ab|cd) - w_G(j) | α] ≥ (1/9)(3α - 2β + 2αβ + 6) θ α - (4/9)(1 - α) β`, for a bias
`β ≤ 1`. The bound is attained in the worst case `worstP β` for `j = 1`. The printed lemma allows
`β_Q ∈ [0, 2]`; for `β_Q > 1` it is false (`lemma1_weighted_false`). -/
theorem lemma1_weighted {θ α β : ℝ} {p : Fin 3 → ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hp : IsBiasBounded p β) (hβ : β ≤ 1) {j : Fin 3}
    (hj : j ≠ 0) :
    1 / 9 * (3 * α - 2 * β + 2 * α * β + 6) * θ * α - 4 / 9 * (1 - α) * β ≤
      condExp θ p (weightEst p 0 - weightEst p j) α := by
  -- split by the true topology and bound each cell by Table 2
  rw [condExp_sub_eq_sum_deltaTrue, Fin.sum_univ_three]
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := table2_weight hθ hα hp hβ
  obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  · linarith
  · obtain ⟨h02, h12, h22⟩ := table2_weight_alt hθ hα hp hβ
    linarith

/-- The weighted inequality of Lemma 1 is false for every `β ∈ (1, 2]`: the bias vector
`p = (0, (1 + β)/3, (2 - β)/3)` has bias `β`, and at `α = 0` the expected gap is
`-(1 + β)²/9 < -(4/9) β`. -/
theorem lemma1_weighted_false {θ β : ℝ} (hβ : 1 < β) (hβ2 : β ≤ 2) :
    IsBiasBounded ![0, (1 + β) / 3, (2 - β) / 3] β ∧
      condExp θ ![0, (1 + β) / 3, (2 - β) / 3]
          (weightEst ![0, (1 + β) / 3, (2 - β) / 3] 0 -
            weightEst ![0, (1 + β) / 3, (2 - β) / 3] 1) 0 <
        1 / 9 * (3 * 0 - 2 * β + 2 * 0 * β + 6) * θ * 0 - 4 / 9 * (1 - 0) * β := by
  refine ⟨⟨fun i => ?_, ?_, fun i => ?_⟩, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · fin_cases i <;> simp [abs_le] <;> (try constructor) <;> linarith
  · simp [condExp, weightEst, estProb, mscProb, Fin.sum_univ_three]
    nlinarith [sq_pos_of_pos (sub_pos.2 hβ)]

/-! ### Proposition 1 -/

/-- **Proposition 1, unweighted** (`prop:1`, first inequality; `prop:1:alt` for `j = 2`). For each
estimated gene tree, with `ᾱ = ∫ α dμ` the mean quality,
`E[δ_G(ab|cd) - δ_G(j)] ≥ θ ᾱ - (2/3)(1 - ᾱ) β` for each alternative topology `j`. -/
theorem prop1_unweighted {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) {j : Fin 3}
    (hj : j ≠ 0) :
    θ * (∫ α, α ∂μ) - 2 / 3 * (1 - ∫ α, α ∂μ) * β ≤
      ∫ x, onSample (deltaEst 0 - deltaEst j) x ∂supportModel μ θ p := by
  rw [integral_onSample_supportModel (f := deltaEst 0 - deltaEst j) hμ hθ hp fun t e =>
    (continuous_deltaEst 0 t e).sub (continuous_deltaEst j t e)]
  calc θ * (∫ α, α ∂μ) - 2 / 3 * (1 - ∫ α, α ∂μ) * β
      = ∫ α, (0 * α ^ 2 + (θ + 2 / 3 * β) * α + -(2 / 3 * β)) ∂μ := by
        rw [integral_quadratic_of_measure_compl_Icc_eq_zero hμ]
        ring
    _ ≤ ∫ α, condExp θ p (deltaEst 0 - deltaEst j) α ∂μ := by
        refine integral_mono_ae
          (Continuous.integrable_of_measure_compl_Icc_eq_zero hμ (by fun_prop))
          (Continuous.integrable_of_measure_compl_Icc_eq_zero hμ
            (continuous_condExp θ p (f := deltaEst 0 - deltaEst j) fun t e =>
              (continuous_deltaEst 0 t e).sub (continuous_deltaEst j t e))) ?_
        filter_upwards [ae_mem_Icc_of_measure_compl_Icc_eq_zero hμ] with α hα
        have := lemma1_unweighted (θ := θ) hα hp hj
        linarith

/-- **Proposition 1, weighted** (`prop:1`, second inequality; `prop:1:alt` for `j = 2`). For each
estimated gene tree, with `ᾱ = ∫ α dμ` and `σ_α² = Var_μ(α)`,
`E[w_G(ab|cd) - w_G(j)] ≥ (1/9) θ (3 + 2β)(ᾱ² + σ_α²) + (2/9)(3 - β) θ ᾱ - (4/9)(1 - ᾱ) β` for
each alternative topology `j`, for a bias `β ≤ 1`. The printed proposition allows
`β_Q ∈ [0, 2]`; for `β_Q > 1` it is false (`prop1_weighted_false`). -/
theorem prop1_weighted {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) (hβ : β ≤ 1)
    {j : Fin 3} (hj : j ≠ 0) :
    1 / 9 * θ * (3 + 2 * β) * ((∫ α, α ∂μ) ^ 2 + variance id μ) +
        2 / 9 * (3 - β) * θ * (∫ α, α ∂μ) - 4 / 9 * (1 - ∫ α, α ∂μ) * β ≤
      ∫ x, onSample (weightEst p 0 - weightEst p j) x ∂supportModel μ θ p := by
  rw [integral_onSample_supportModel (f := weightEst p 0 - weightEst p j) hμ hθ hp fun t e =>
    (continuous_weightEst p 0 t e).sub (continuous_weightEst p j t e),
    ← integral_sq_eq_sq_integral_add_variance hμ]
  calc 1 / 9 * θ * (3 + 2 * β) * (∫ α, α ^ 2 ∂μ) +
        2 / 9 * (3 - β) * θ * (∫ α, α ∂μ) - 4 / 9 * (1 - ∫ α, α ∂μ) * β
      = ∫ α, (1 / 9 * θ * (3 + 2 * β) * α ^ 2 + (2 / 9 * (3 - β) * θ + 4 / 9 * β) * α +
          -(4 / 9 * β)) ∂μ := by
        rw [integral_quadratic_of_measure_compl_Icc_eq_zero hμ]
        ring
    _ ≤ ∫ α, condExp θ p (weightEst p 0 - weightEst p j) α ∂μ := by
        refine integral_mono_ae
          (Continuous.integrable_of_measure_compl_Icc_eq_zero hμ (by fun_prop))
          (Continuous.integrable_of_measure_compl_Icc_eq_zero hμ
            (continuous_condExp θ p (f := weightEst p 0 - weightEst p j) fun t e =>
              (continuous_weightEst p 0 t e).sub (continuous_weightEst p j t e))) ?_
        filter_upwards [ae_mem_Icc_of_measure_compl_Icc_eq_zero hμ] with α hα
        have := lemma1_weighted hθ hα hp hβ hj
        linarith

/-- The weighted inequality of Proposition 1 is false for every `β ∈ (1, 2]`: with the quality
`α = 0` almost surely (`ᾱ = 0`, `σ_α² = 0`) and the bias vector of `lemma1_weighted_false`, the
expected gap is `-(1 + β)²/9`, below the bound `-(4/9) β`. -/
theorem prop1_weighted_false {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hβ : 1 < β)
    (hβ2 : β ≤ 2) :
    IsBiasBounded ![0, (1 + β) / 3, (2 - β) / 3] β ∧
      ∫ x, onSample (weightEst ![0, (1 + β) / 3, (2 - β) / 3] 0 -
            weightEst ![0, (1 + β) / 3, (2 - β) / 3] 1) x
          ∂supportModel (Measure.dirac 0) θ ![0, (1 + β) / 3, (2 - β) / 3] <
        1 / 9 * θ * (3 + 2 * β) * ((∫ α, α ∂(Measure.dirac (0 : ℝ))) ^ 2 +
            variance id (Measure.dirac (0 : ℝ))) +
          2 / 9 * (3 - β) * θ * (∫ α, α ∂(Measure.dirac (0 : ℝ))) -
          4 / 9 * (1 - ∫ α, α ∂(Measure.dirac (0 : ℝ))) * β := by
  obtain ⟨hpb, hlt⟩ := lemma1_weighted_false (θ := θ) hβ hβ2
  refine ⟨hpb, ?_⟩
  have hμ : Measure.dirac (0 : ℝ) (Set.Icc 0 1)ᶜ = 0 := by simp
  rw [integral_onSample_supportModel
    (f := weightEst ![0, (1 + β) / 3, (2 - β) / 3] 0 - weightEst ![0, (1 + β) / 3, (2 - β) / 3] 1)
    hμ hθ hpb fun t e => (continuous_weightEst _ 0 t e).sub (continuous_weightEst _ 1 t e),
    integral_dirac, integral_dirac, variance_dirac]
  convert hlt using 1
  ring

/-! ### No bias -/

/-- **No bias** (`model:unbiased`). When the three error probabilities are equal (`p_i = 1/3`, no
bias), the expected gap of unweighted ASTRAL between the species tree's topology and each
alternative is exactly `θ ᾱ`. -/
theorem unbiased_gap {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {j : Fin 3} (hj : j ≠ 0) :
    ∫ x, onSample (deltaEst 0 - deltaEst j) x ∂supportModel μ θ (fun _ => 1 / 3) =
      θ * ∫ α, α ∂μ := by
  have hp : IsBiasBounded (fun _ => (1 : ℝ) / 3) 0 :=
    ⟨fun _ => by norm_num, by simp, fun _ => by norm_num⟩
  rw [integral_onSample_supportModel (f := deltaEst 0 - deltaEst j) hμ hθ hp fun t e =>
    (continuous_deltaEst 0 t e).sub (continuous_deltaEst j t e), ← integral_const_mul]
  congr 1
  funext α
  fin_cases j
  · exact absurd rfl hj
  all_goals simp [condExp, deltaEst, estProb, mscProb, Fin.sum_univ_three]; ring

/-- **No bias** (`model:unbiased`, E5). The paper says that with no bias "unweighted ASTRAL
remains consistent (easy to prove)"; the expected gap is positive exactly when `θ ᾱ > 0`, so the
claim needs `θ > 0` and `ᾱ > 0` (E5): when `θ ᾱ = 0` the three topologies have equal expected
scores. -/
theorem unbiased_gap_pos_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {j : Fin 3} (hj : j ≠ 0) :
    0 < ∫ x, onSample (deltaEst 0 - deltaEst j) x ∂supportModel μ θ (fun _ => 1 / 3) ↔
      0 < θ * ∫ α, α ∂μ := by
  rw [unbiased_gap hμ hθ hj]

end Wastral
