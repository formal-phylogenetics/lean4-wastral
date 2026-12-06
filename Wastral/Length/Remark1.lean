module

public import Wastral.Length.Theorem2
public import Wastral.Length.Proposition3.Measurable
public import Wastral.Support.Consistency
public import Wastral.Algorithm.Consistency
public import Mathlib.Probability.ProductMeasure

/-!
# Remarks 1 and 2 for weighting by length, on four taxa

Zhang, Mirarab 2022, Remark 1: "for a binary true species tree `S*`, as `k → ∞`, `S*` satisfies the
condition of Theorem 4 with an arbitrarily high probability ... for wASTRAL-bl under the
assumptions of Theorem 2. ... Thus, by Theorem 4, Algorithm S2 is a statistically consistent
estimator of the species tree", and Remark 2, the same for Algorithm S3. The assumptions of
Theorem 2 are those of Propositions 2 and 3, the naive and the variable-rate models, which the
paper states on a quartet species tree; here they are taken on the four taxa `a, b, c, d` with
the species tree `ab|cd` (`speciesTree4`). On any number of taxa the two remarks are
`remark1_mscNaive`, `remark2_mscNaive`, `remark1_mscVariable` and `remark2_mscVariable`
(`Wastral.Length.MSCTimes.Remark1`), which reach each quartet through the marginalization of the
coalescent with coalescence times (`marginal_quartet`).

The genes are independent: the sources of gene `g` are the `g`-th coordinate of a point of
`ℕ → Sources` under the product of copies of `sourcesLaw` (and, for the variable-rate model, of
the law `ν` of the rate field). The algorithms weight by length through the hybrid weights of the
gene trees with all supports set to `1` (`GeneTreeData.withSupportOne`, `hybrid:special`).

The proof: under each model the expected weight of `ab|cd` exceeds that of each alternative
(`naive_mean`, `prop3_mean_ge`, `alternatives_identDistrib`, `alternatives_identDistrib_variable`),
so condition (6) holds with probability tending to `1` (`consistent_of_gap`), and Theorems 4 and 6
conclude (`naivePlacement_consistent`, `twoStepPlacement_consistent`). The first step is
`tendsto_geneCondition6_weightLength`, for any law of the gene trees whose length weights are
measurable and almost surely at most `1` (`QuartetSpeciesTree.measurable_naiveWeight`,
`QuartetSpeciesTree.measurable_variableWeight`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology MeasureTheory ProbabilityTheory

namespace Wastral

/-! ### Condition (6) from the expected gaps of the length weights -/

/-- The quartet tree `quartet4 0` is `ab|cd`. -/
theorem quartet4_zero : quartet4 0 = quartetABCD := rfl

/-- The quartet tree `quartet4 1` is `ac|bd`. -/
theorem quartet4_one : quartet4 1 = quartetACBD := rfl

/-- The quartet tree `quartet4 2` is `ad|bc`. -/
theorem quartet4_two : quartet4 2 = quartetADBC := rfl

/-- The length weights of a gene tree on four taxa are nonnegative. -/
theorem GeneTreeData.weightLength_nonneg (G : GeneTreeData (Fin 4)) (q : QuartetTree (Fin 4)) :
    0 ≤ G.weightLength q :=
  mul_nonneg (Real.exp_pos _).le (delta_nonneg_le_one G q).1

/-- **Condition (6) for `ab|cd` holds with probability tending to `1`** (`rem:1`, by `eq:9`). Let
the genes be independent with the law `μ` of a random gene tree `G e` whose length weights are
measurable and almost surely at most `1`, with `E[X_G] > 0` and with `w_G(ac|bd)` and `w_G(ad|bc)`
of the same mean. Then the probability that the first `k` genes satisfy condition (6) for `ab|cd`
tends to `1`. -/
theorem tendsto_geneCondition6_weightLength {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (G : E → GeneTreeData (Fin 4))
    (hm : ∀ q, Measurable fun e => (G e).weightLength q)
    (hle : ∀ q, ∀ᵐ e ∂μ, (G e).weightLength q ≤ 1) (hX : 0 < ∫ e, lengthGap (G e) ∂μ)
    (hsym : ∫ e, (G e).weightLength quartetACBD ∂μ = ∫ e, (G e).weightLength quartetADBC ∂μ) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => μ)
        {ω | GeneCondition6 GeneTreeData.weightLength (fun g : Fin k => G (ω g)) speciesTree4})
      atTop (𝓝 1) := by
  set P := Measure.infinitePi fun _ : ℕ => μ with hP
  -- the expected gaps
  have hint : ∀ q, Integrable (fun e => (G e).weightLength q) μ := fun q =>
    Integrable.of_bound (hm q).aestronglyMeasurable 1 ((hle q).mono fun e he => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((G e).weightLength_nonneg q)]
      exact he)
  have hgap₁ : ∫ e, (G e).weightLength quartetACBD ∂μ < ∫ e, (G e).weightLength quartetABCD ∂μ := by
    have h := integral_sub (hint quartetABCD) (hint quartetACBD)
    unfold lengthGap at hX
    linarith
  -- the weights of the genes, clamped at `1` (they are at most `1` almost surely)
  let c : E → QuartetTree (Fin 4) → ℝ := fun e q => min ((G e).weightLength q) 1
  have hcq : ∀ q, Measurable fun e => c e q := fun q => (hm q).min measurable_const
  have hc : Measurable c := Measurable.of_eval hcq
  have hid : ∀ i, IdentDistrib (fun ω : ℕ → E => ω i) (fun ω => ω 0) P P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hP, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hw : IsIIDWeightSample P (fun i ω => c (ω i)) :=
    { measurable := fun i => hc.comp (measurable_pi_apply i)
      indep := iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ => c) fun _ => hc
      ident := fun i => (hid i).comp hc
      bounded := fun i ω q => abs_le.2
        ⟨le_min (by linarith [(G (ω i)).weightLength_nonneg q]) (by norm_num),
          min_le_right _ _⟩ }
  have hmean : ∀ q, ∫ ω, c (ω 0) q ∂P = ∫ e, (G e).weightLength q ∂μ := fun q => by
    have h := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      (hcq q).aestronglyMeasurable
    rw [hP, Measure.infinitePi_map_eval] at h
    rw [← h]
    exact integral_congr_ae ((hle q).mono fun e he => min_eq_left he)
  have hgap : ∀ s, Displays speciesTree4 s → ∀ r ∈ s.alternatives,
      ∫ ω, c (ω 0) r ∂P < ∫ ω, c (ω 0) s ∂P := by
    intro s hs r hr
    rw [displays_speciesTree4_iff.1 hs, alternatives_quartet4, mem_insert, mem_singleton] at hr
    rw [displays_speciesTree4_iff.1 hs, hmean, hmean, quartet4_zero]
    rcases hr with rfl | rfl
    · rw [quartet4_one]
      exact hgap₁
    · rw [quartet4_two, ← hsym]
      exact hgap₁
  -- the clamped weights are the weights almost surely
  have hae : ∀ᵐ ω ∂P, ∀ i, c (ω i) = fun q => (G (ω i)).weightLength q := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i)
      |>.quasiMeasurePreserving.ae (ae_all_iff.2 hle)] with ω hω
    funext q
    exact min_eq_left (hω q)
  have h6 := (consistent_of_gap hw isBinaryTree_speciesTree4 hgap).2
  have hk : ∀ k, P {ω | Condition6 (sampleScore (fun i ω => c (ω i)) k ω) speciesTree4} =
      P {ω | GeneCondition6 GeneTreeData.weightLength (fun g : Fin k => G (ω g))
        speciesTree4} := by
    intro k
    have hcongr := measure_sampleScore_congr (P := P) (w := fun i (ω : ℕ → E) => c (ω i))
      (w' := fun i (ω : ℕ → E) q => (G (ω i)).weightLength q) hae
      (fun c => Condition6 c speciesTree4) k
    have heq : ∀ ω : ℕ → E, sampleScore (fun i ω q => (G (ω i)).weightLength q) k ω =
        fun s => ∑ g : Fin k, (G (ω g)).weightLength s := fun ω => funext fun s =>
      (Fin.sum_univ_eq_sum_range (fun i => (G (ω i)).weightLength s) k).symm
    refine hcongr.trans (congrArg P (Set.ext fun ω => ?_))
    show Condition6 _ speciesTree4 ↔ Condition6 _ speciesTree4
    rw [heq]
  exact h6.congr hk

/-- Under the naive model, condition (6) for `ab|cd` holds with probability tending to `1`. -/
theorem tendsto_geneCondition6_naive {lam : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree)
    (hS : S.IsValid) (hf : 0 < S.f) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => S.naiveGeneTree lam (ω g)) speciesTree4}) atTop (𝓝 1) := by
  refine tendsto_geneCondition6_weightLength sourcesLaw (S.naiveGeneTree lam)
    (fun q => S.measurable_naiveWeight lam q) (fun q => ?_) ?_
    ((alternatives_identDistrib S hS).comp measurable_snd).integral_eq
  · filter_upwards [(S.geneTree_isValid hS).2] with ω hω
    exact (weightLength_nonneg_le_one (S.naiveGeneTree lam ω)
      (fun C hC => mul_nonneg hlam (hω.len_nonneg C hC)) q).2
  · show 0 < ∫ ω, S.naiveX lam ω ∂sourcesLaw
    rw [naive_mean S hS hlam]
    exact naiveMean_pos hlam hf

/-- **Remark 1 for wASTRAL-bl under the naive model** (`rem:1`). Let `S` be a valid quartet species
tree with internal branch `f > 0` and `λ ≥ 0`, and the genes independent with the law of the naive
model. As the number `k` of genes grows, the probability that their length weights satisfy
condition (6) for `ab|cd` tends to `1`, and so does the probability that Algorithm S2, weighting by
length, returns `ab|cd` for every number of rounds and all shuffles. -/
theorem remark1_naive {lam : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hf : 0 < S.f) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => S.naiveGeneTree lam (ω g)) speciesTree4}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List (Fin 4),
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (naivePlacement (fun g : Fin k => (S.naiveGeneTree lam (ω g)).withSupportOne)
              univ r π).1 = speciesTree4}) atTop (𝓝 1) := by
  have hG : ∀ (ω : ℕ → Sources) (g : ℕ), (S.naiveGeneTree lam (ω g)).tree.leaves.Nodup :=
    fun ω g => ((S.geneTree_isValid hS).1 (ω g)).2
  have h6 := tendsto_geneCondition6_naive hlam S hS hf
  have h := naivePlacement_consistent (Measure.infinitePi fun _ : ℕ => sourcesLaw)
    (fun ω g => S.naiveGeneTree lam (ω g)) hG
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩) isBinaryTree_speciesTree4 (by simp) h6
  exact ⟨h6, h⟩

/-- **Remark 2 for wASTRAL-bl under the naive model** (`rem:2`). Under the hypotheses of
`remark1_naive`, the probability that Algorithm S3, weighting by length, returns `ab|cd` for every
number of rounds, all subsamples with at least four species and all shuffles, tends to `1`. -/
theorem remark2_naive {lam : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hf : 0 < S.f) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset (Fin 4), (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List (Fin 4), (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (twoStepPlacement
              (fun g : Fin k => (S.naiveGeneTree lam (ω g)).withSupportOne) univ r Ti π).1 =
              speciesTree4}) atTop (𝓝 1) := by
  have hG : ∀ (ω : ℕ → Sources) (g : ℕ), (S.naiveGeneTree lam (ω g)).tree.leaves.Nodup :=
    fun ω g => ((S.geneTree_isValid hS).1 (ω g)).2
  have h := twoStepPlacement_consistent (Measure.infinitePi fun _ : ℕ => sourcesLaw)
    (fun ω g => S.naiveGeneTree lam (ω g)) hG
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩) isBinaryTree_speciesTree4
    (tendsto_geneCondition6_naive hlam S hS hf)
  exact h

/-- **Remark 1 for wASTRAL-bl under the variable-rate model** (`rem:1`). Let `S` be a valid quartet
species tree with internal branch `f > 0`, `λ ≥ 0`, and the genes independent, each with its own
coalescent sources and its own rate field drawn from a law `ν` with mean `λ` and variances at most
`ε²`. As the number of genes grows, condition (6) for `ab|cd` holds with probability tending to `1`,
and Algorithm S2, weighting by length, returns `ab|cd` with probability tending to `1`. The paper
assumes the hypotheses of Theorem 2, which bound `ε` (Proposition 3); consistency needs only the
positive mean gap, which holds for every `ε` (`prop3_mean_ge`). -/
theorem remark1_variable {lam ε : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hf : 0 < S.f) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (ρ : Ω' → RateField) (hρ : IsRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw.prod ν)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => S.variableGeneTree ρ (ω g)) speciesTree4}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw.prod ν)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List (Fin 4),
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (naivePlacement
              (fun g : Fin k => (S.variableGeneTree ρ (ω g)).withSupportOne) univ r π).1 =
              speciesTree4}) atTop (𝓝 1) := by
  -- the mean gap is at least that of the naive model whatever the bound on the variances
  have h6 := tendsto_geneCondition6_weightLength (sourcesLaw.prod ν) (S.variableGeneTree ρ)
    (fun q => S.measurable_variableWeight q hρ.measurable)
    (fun q => by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S.geneTree_isValid hS).2,
        Measure.quasiMeasurePreserving_snd.ae hρ.nonneg] with p hp1 hp2
      refine (weightLength_nonneg_le_one (S.variableGeneTree ρ p) (fun C hC => ?_) q).2
      have hl := hp1.len_nonneg C hC
      simp only [TimedTree.toGeneTreeData, sub_nonneg] at hl
      exact intervalIntegral.integral_nonneg hl fun u _ => hp2 _ _)
    ((naiveMean_pos hlam hf).trans_le (prop3_mean_ge S hS hlam hρ))
    ((alternatives_identDistrib_variable S hS hρ).comp measurable_snd).integral_eq
  have hG : ∀ (ω : ℕ → Sources × Ω') (g : ℕ),
      (S.variableGeneTree ρ (ω g)).tree.leaves.Nodup :=
    fun ω g => ((S.geneTree_isValid hS).1 (ω g).1).2
  have h := naivePlacement_consistent (Measure.infinitePi fun _ : ℕ => sourcesLaw.prod ν)
    (fun ω g => S.variableGeneTree ρ (ω g)) hG
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩) isBinaryTree_speciesTree4 (by simp) h6
  exact ⟨h6, h⟩

/-- **Remark 2 for wASTRAL-bl under the variable-rate model** (`rem:2`). Under the hypotheses of
`remark1_variable`, the probability that Algorithm S3, weighting by length, returns `ab|cd` for
every number of rounds, all subsamples with at least four species and all shuffles, tends to `1`. -/
theorem remark2_variable {lam ε : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hf : 0 < S.f) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (ρ : Ω' → RateField) (hρ : IsRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw.prod ν)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset (Fin 4), (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List (Fin 4), (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (twoStepPlacement
              (fun g : Fin k => (S.variableGeneTree ρ (ω g)).withSupportOne) univ r Ti π).1 =
              speciesTree4}) atTop (𝓝 1) := by
  have hG : ∀ (ω : ℕ → Sources × Ω') (g : ℕ),
      (S.variableGeneTree ρ (ω g)).tree.leaves.Nodup :=
    fun ω g => ((S.geneTree_isValid hS).1 (ω g).1).2
  have h := twoStepPlacement_consistent (Measure.infinitePi fun _ : ℕ => sourcesLaw.prod ν)
    (fun ω g => S.variableGeneTree ρ (ω g)) hG
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩) isBinaryTree_speciesTree4
    (remark1_variable hlam S hS hf ν ρ hρ).1
  exact h

end Wastral
