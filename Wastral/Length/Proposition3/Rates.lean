module

public import Wastral.Length.Proposition3.Measurable
public import Wastral.Basic.Probability.Moments.IntegralOfField
public import Wastral.Basic.Probability.Moments.ExpNeg

/-!
# The substitution-unit lengths of the cherry paths under a random rate field

For a fixed true gene tree `T` and a quartet tree `q` it displays, the SU length of the paths
within the two cherries of `q` in the input gene tree of the variable-rate model is the
integral of the rate field against a finite measure on (cherry, edge, height), whose total mass
is the CU length `ℓ` of these paths (`cherryMeasure`). When the rate at every point has mean `λ`
and variance at most `ε²`, this SU length has mean `λ ℓ` and variance at most `ε² ℓ²`
(`cherryLength_moments`), so the length weight `e^{-s}` satisfies `E[e^{-s}] ≥ e^{-λℓ}`
(Jensen) and `E[e^{-2s}] ≤ e^{-2λℓ} + ε²/λ²` (`ProbabilityTheory.exp_neg_le_of_mean_var`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped Classical

namespace Wastral

namespace QuartetSpeciesTree

/-- The edges of `T` on the paths within the two cherries of `q`, each with its cherry: the pairs
`(P, C)` of a cherry `P` of `q` and an edge `C` whose cluster contains one taxon of `P`. -/
def cherryEdges (T : TimedTree (Fin 4)) (q : QuartetTree (Fin 4)) :
    Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  (q.val ×ˢ (T.tree.clusters.erase T.tree.leafSet)).filter fun x => (x.2 ∩ x.1).card = 1

/-- The SU length of the cherry paths of `q` as a sum over `cherryEdges`. -/
theorem cherryLength_suGeneTree (S : QuartetSpeciesTree) (r : RateField) (T : TimedTree (Fin 4))
    (q : QuartetTree (Fin 4)) :
    (S.suGeneTree r T).cherryLength q = ∑ x ∈ cherryEdges T q,
      ∫ h in T.height x.2..T.parentHeight x.2, r (S.branchAt x.2 h) h := by
  unfold GeneTreeData.cherryLength GeneTreeData.pairLength cherryEdges
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_filter]
  rfl

/-- The CU length of the cherry paths of `q` as a sum over `cherryEdges`. -/
theorem cherryLength_toGeneTreeData (T : TimedTree (Fin 4)) (q : QuartetTree (Fin 4)) :
    (TimedTree.toGeneTreeData T).cherryLength q =
      ∑ x ∈ cherryEdges T q, (T.parentHeight x.2 - T.height x.2) := by
  unfold GeneTreeData.cherryLength GeneTreeData.pairLength cherryEdges
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_filter]
  rfl

/-- The finite measure of the cherry paths of `q` in `T`: on each edge of `cherryEdges T q`, the
Lebesgue measure of the heights between its node and its parent. -/
def cherryMeasure (T : TimedTree (Fin 4)) (q : QuartetTree (Fin 4)) :
    Measure ((Finset (Fin 4) × Finset (Fin 4)) × ℝ) :=
  ∑ x ∈ cherryEdges T q,
    (Measure.dirac x).prod (volume.restrict (Set.Ioc (T.height x.2) (T.parentHeight x.2)))

instance (T : TimedTree (Fin 4)) (q : QuartetTree (Fin 4)) :
    IsFiniteMeasure (cherryMeasure T q) := by
  unfold cherryMeasure; infer_instance

/-- Integrals against `cherryMeasure T q` are sums of interval integrals along the cherry
paths, when the heights increase along the edges. -/
theorem integral_cherryMeasure (T : TimedTree (Fin 4)) (q : QuartetTree (Fin 4))
    (hT : ∀ x ∈ cherryEdges T q, T.height x.2 ≤ T.parentHeight x.2)
    {f : (Finset (Fin 4) × Finset (Fin 4)) × ℝ → ℝ} (hf : Integrable f (cherryMeasure T q)) :
    ∫ y, f y ∂(cherryMeasure T q) =
      ∑ x ∈ cherryEdges T q, ∫ h in T.height x.2..T.parentHeight x.2, f (x, h) := by
  unfold cherryMeasure at hf ⊢
  rw [integrable_finsetSum_measure] at hf
  rw [integral_finsetSum_measure hf]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left x).integral_map,
    intervalIntegral.integral_of_le (hT x hx)]

/-- The total mass of `cherryMeasure T q` is the CU length of the cherry paths. -/
theorem cherryMeasure_real_univ (T : TimedTree (Fin 4)) (q : QuartetTree (Fin 4))
    (hT : ∀ x ∈ cherryEdges T q, T.height x.2 ≤ T.parentHeight x.2) :
    (cherryMeasure T q).real Set.univ = (TimedTree.toGeneTreeData T).cherryLength q := by
  have h1 : Integrable (fun _ : (Finset (Fin 4) × Finset (Fin 4)) × ℝ => (1 : ℝ))
      (cherryMeasure T q) := integrable_const 1
  have := integral_cherryMeasure T q hT h1
  rw [integral_const, smul_eq_mul, mul_one] at this
  rw [this, cherryLength_toGeneTreeData]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

section Moments

variable (S : QuartetSpeciesTree) {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {ρ : Ω' → RateField} {lam ε : ℝ}

/-- The rate field along the cherry paths, as a random field on (cherry, edge, height). -/
def cherryField (ρ : Ω' → RateField) (ω' : Ω') (y : (Finset (Fin 4) × Finset (Fin 4)) × ℝ) :
    ℝ :=
  ρ ω' (S.branchAt y.1.2 y.2) y.2

omit [IsProbabilityMeasure ν] in
/-- The rate field along the cherry paths is jointly measurable. -/
theorem measurable_cherryField (hρ : IsRateLaw ν ρ lam ε) :
    Measurable (Function.uncurry (S.cherryField ρ)) := by
  have hN : ∀ D, MeasurableSet
      {p : Ω' × ((Finset (Fin 4) × Finset (Fin 4)) × ℝ) | S.branchAt p.2.1.2 p.2.2 = D} := by
    intro D
    have hset : MeasurableSet {z : Finset (Fin 4) × ℝ | S.branchAt z.1 z.2 = D} := by
      have e : {z : Finset (Fin 4) × ℝ | S.branchAt z.1 z.2 = D} =
          ⋃ C : Finset (Fin 4), ({C} : Set (Finset (Fin 4))) ×ˢ {h | S.branchAt C h = D} := by
        ext z; simp
      rw [e]
      exact .iUnion fun C => (measurableSet_singleton C).prod (S.measurableSet_branchAt_eq C D)
    exact (by fun_prop : Measurable fun p : Ω' × ((Finset (Fin 4) × Finset (Fin 4)) × ℝ) =>
      (p.2.1.2, p.2.2)) hset
  exact measurable_of_countable_fibers hN (g := fun D p => ρ p.1 D p.2.2) fun D =>
    (hρ.measurable D).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

/-- **The SU length of the cherry paths under a random rate field.** For a fixed gene tree `T`
whose heights increase along the edges, the SU length `s` of the cherry paths of `q` is
nonnegative, square integrable, of mean `λ ℓ` and of variance at most `ε² ℓ²`, where `ℓ` is their
CU length. -/
theorem cherryLength_moments (hρ : IsRateLaw ν ρ lam ε) (T : TimedTree (Fin 4))
    (q : QuartetTree (Fin 4)) (hT : ∀ x ∈ cherryEdges T q, T.height x.2 ≤ T.parentHeight x.2) :
    (0 ≤ᵐ[ν] fun ω' => (S.suGeneTree (ρ ω') T).cherryLength q) ∧
      MemLp (fun ω' => (S.suGeneTree (ρ ω') T).cherryLength q) 2 ν ∧
      ∫ ω', (S.suGeneTree (ρ ω') T).cherryLength q ∂ν =
        lam * (TimedTree.toGeneTreeData T).cherryLength q ∧
      variance (fun ω' => (S.suGeneTree (ρ ω') T).cherryLength q) ν ≤
        ε ^ 2 * (TimedTree.toGeneTreeData T).cherryLength q ^ 2 := by
  set m := cherryMeasure T q
  have hφ := S.measurable_cherryField hρ
  have h0 : ∀ y, ∀ᵐ ω' ∂ν, 0 ≤ S.cherryField ρ ω' y := fun y => by
    filter_upwards [hρ.nonneg] with ω' h
    exact h _ _
  have hL2 : ∀ y, MemLp (fun ω' => S.cherryField ρ ω' y) 2 ν := fun y => hρ.memLp _ _
  have hmean : ∀ y, ∫ ω', S.cherryField ρ ω' y ∂ν = lam := fun y => hρ.mean _ _
  have hvar : ∀ y, variance (fun ω' => S.cherryField ρ ω' y) ν ≤ ε ^ 2 := fun y =>
    hρ.variance_le _ _
  have hint := integrable_uncurry_of_field (m := m) hφ h0 hL2 hmean
  have hmass := cherryMeasure_real_univ T q hT
  -- the SU length is the integral of the field, almost surely
  have hae : (fun ω' => (S.suGeneTree (ρ ω') T).cherryLength q) =ᵐ[ν]
      fun ω' => ∫ y, S.cherryField ρ ω' y ∂m := by
    filter_upwards [hint.prod_right_ae] with ω' hω'
    have hω' : Integrable (S.cherryField ρ ω') m := hω'
    rw [integral_cherryMeasure T q hT hω', cherryLength_suGeneTree]
    rfl
  obtain ⟨hmem, hvarS⟩ := memLp_variance_integral_field (m := m) hφ h0 hL2 hmean hvar
  refine ⟨?_, hmem.ae_eq hae.symm, ?_, ?_⟩
  · filter_upwards [hae, hρ.nonneg] with ω' h1 h2
    rw [h1]
    exact integral_nonneg fun y => h2 _ _
  · rw [integral_congr_ae hae, integral_integral_field hφ h0 hL2 hmean, hmass]
  · rw [variance_congr hae, ← hmass]
    exact hvarS

/-- **Jensen's inequality for the length weight**: `E[e^{-c s}] ≥ e^{-c λ ℓ}` for `c ≥ 0`, where
`s` is the SU length and `ℓ` the CU length of the cherry paths. -/
theorem exp_neg_le_integral_cherry (hρ : IsRateLaw ν ρ lam ε) (T : TimedTree (Fin 4))
    (q : QuartetTree (Fin 4)) (hT : ∀ x ∈ cherryEdges T q, T.height x.2 ≤ T.parentHeight x.2)
    {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-(c * (lam * (TimedTree.toGeneTreeData T).cherryLength q))) ≤
      ∫ ω', Real.exp (-(c * (S.suGeneTree (ρ ω') T).cherryLength q)) ∂ν := by
  obtain ⟨h0, hmem, hmean, -⟩ := S.cherryLength_moments hρ T q hT
  have hY : Integrable (fun ω' => c * (S.suGeneTree (ρ ω') T).cherryLength q) ν :=
    (hmem.integrable one_le_two).const_mul c
  have hexp : Integrable (fun ω' => Real.exp (-(c * (S.suGeneTree (ρ ω') T).cherryLength q)))
      ν := by
    refine Integrable.of_bound (C := 1)
      (Real.continuous_exp.comp_aestronglyMeasurable hY.1.neg) ?_
    filter_upwards [h0] with ω' hω'
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ c * (S.suGeneTree (ρ ω') T).cherryLength q := mul_nonneg hc hω'
    linarith
  have := exp_neg_integral_le hY hexp
  rwa [integral_const_mul, hmean] at this

/-- **The second moment of the length weight**: `E[e^{-2s}] ≤ e^{-2λℓ} + ε²/λ²` for `λ > 0`, where
`s` is the SU length and `ℓ` the CU length of the cherry paths. -/
theorem integral_exp_neg_two_cherry_le (hρ : IsRateLaw ν ρ lam ε) (hlam : 0 < lam)
    (T : TimedTree (Fin 4)) (q : QuartetTree (Fin 4))
    (hT : ∀ x ∈ cherryEdges T q, T.height x.2 ≤ T.parentHeight x.2)
    (hℓ : 0 ≤ (TimedTree.toGeneTreeData T).cherryLength q) :
    ∫ ω', Real.exp (-(2 * (S.suGeneTree (ρ ω') T).cherryLength q)) ∂ν ≤
      Real.exp (-(2 * (lam * (TimedTree.toGeneTreeData T).cherryLength q))) + ε ^ 2 / lam ^ 2 := by
  obtain ⟨h0, hmem, hmean, hvar⟩ := S.cherryLength_moments hρ T q hT
  set ℓ := (TimedTree.toGeneTreeData T).cherryLength q
  set s := fun ω' => (S.suGeneTree (ρ ω') T).cherryLength q
  rcases hℓ.eq_or_lt with hℓ0 | hℓ0
  · -- `ℓ = 0`: the SU length vanishes almost surely
    have hv0 : variance s ν = 0 := le_antisymm (by rw [← hℓ0] at hvar; simpa using hvar)
      (variance_nonneg _ _)
    have hs0 : ∀ᵐ ω' ∂ν, s ω' = 0 := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hmem hv0] with ω' hω'
      rw [hω', hmean, ← hℓ0, mul_zero]
    have : ∫ ω', Real.exp (-(2 * s ω')) ∂ν = 1 := by
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by
        filter_upwards [hs0] with ω' hω'; simp [hω'])]
      simp
    rw [this, ← hℓ0]
    simp only [mul_zero, neg_zero, Real.exp_zero, le_add_iff_nonneg_right]
    positivity
  · have hY : MemLp (fun ω' => 2 * s ω') 2 ν := hmem.const_mul 2
    have hY0 : 0 ≤ᵐ[ν] fun ω' => 2 * s ω' := by
      filter_upwards [h0] with ω' hω'
      simp only [Pi.zero_apply] at hω' ⊢
      linarith
    have hmY : ∫ ω', 2 * s ω' ∂ν = 2 * (lam * ℓ) := by rw [integral_const_mul, hmean]
    have hpos : 0 < ∫ ω', 2 * s ω' ∂ν := by rw [hmY]; positivity
    have := exp_neg_le_of_mean_var hY hY0 hpos
    rw [hmY] at this
    refine this.trans (add_le_add le_rfl ?_)
    have hv2 : variance (fun ω' => 2 * s ω') ν = 4 * variance s ν := by
      have := variance_const_mul 2 s ν
      norm_num at this
      exact this
    rw [hv2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 4 * variance s ν ≤ 4 * (ε ^ 2 * ℓ ^ 2) := by linarith
    nlinarith [sq_nonneg lam, sq_nonneg ℓ, sq_nonneg ε]

end Moments

end QuartetSpeciesTree

end Wastral
