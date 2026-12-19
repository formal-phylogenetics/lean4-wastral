module

public import Wastral.Length.MSCTimes.Naive
public import Wastral.Length.MSCTimes.VariableLaw

/-!
# Remarks 1 and 2 for weighting by length, on `n` taxa

Zhang, Mirarab 2022, Remark 1: "For a binary true species tree `S*`, as `k → ∞`, `S*` satisfies the
condition of Theorem 4 with an arbitrarily high probability ... for wASTRAL-bl under the
assumptions of Theorem 2 ... Thus, by Theorem 4, Algorithm S2 is a statistically consistent
estimator of the species tree", and Remark 2, the same for Algorithm S3, on a binary species tree
`S*` on any finite set `X` of taxa: a `Phylogenetics.SpeciesTree X`, whose branches all have
positive lengths, with unrooted tree `unroot σ.clusters`.

The genes are independent: the sources of gene `g` are the `g`-th coordinate of a point of
`ℕ → MSCSources X` under the product of copies of `mscSourcesLaw X` (and, for the variable-rate
model, of the law `ν` of the rate field). The algorithms weight by
length through the hybrid weights of the gene trees with all supports set to `1`
(`GeneTreeData.withSupportOne`, `hybrid:special`).

The proof is the paper's: for every quartet tree displayed by `S*` and each of its alternatives,
the expected length weight of the displayed one is larger (per-quartet consistency, from the
four-taxon results through the marginalization of the coalescent, `integral_mscNaiveWeight_lt`,
`integral_mscVariableWeight_lt`),
so condition (6) holds with probability tending to `1` (`consistent_of_gap`, which takes the
union over the finitely many quartets), and Theorems 4 and 6 conclude
(`naivePlacement_consistent`, `twoStepPlacement_consistent`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology MeasureTheory ProbabilityTheory

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The length weights (4) are nonnegative. -/
theorem GeneTreeData.weightLength_nonneg' (G : GeneTreeData X) (q : QuartetTree X) :
    0 ≤ G.weightLength q :=
  mul_nonneg (Real.exp_pos _).le (G.delta_mem_unit q).1

/-- The unrooted tree of a binary species tree is a binary tree. -/
@[deprecated (since := "2026-12-14")] alias SpeciesTree.isBinaryTree_unroot :=
  Phylogenetics.SpeciesTree.isBinaryTree_unroot

/-- **Condition (6) holds with probability tending to `1`** (`rem:1`, by `eq:9`). Let the genes be
independent with the law `μ` of a random gene tree `G e` whose length weights are measurable and
almost surely at most `1`, and suppose that every quartet tree displayed by the binary tree `S`
has a larger expected length weight than each of its alternatives. Then the probability that the
first `k` genes satisfy condition (6) for `S` tends to `1`. -/
theorem tendsto_geneCondition6_weightLength_of_gap {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (G : E → GeneTreeData X)
    (hm : ∀ q, Measurable fun e => (G e).weightLength q)
    (hle : ∀ q, ∀ᵐ e ∂μ, (G e).weightLength q ≤ 1) {S : Finset (Finset X)}
    (hS : IsBinaryTree S)
    (hgap : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
      ∫ e, (G e).weightLength r ∂μ < ∫ e, (G e).weightLength s ∂μ) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => μ)
        {ω | GeneCondition6 GeneTreeData.weightLength (fun g : Fin k => G (ω g)) S})
      atTop (𝓝 1) := by
  set P := Measure.infinitePi fun _ : ℕ => μ with hP
  -- the weights of the genes, clamped at `1` (they are at most `1` almost surely)
  let c : E → QuartetTree X → ℝ := fun e q => min ((G e).weightLength q) 1
  have hcq : ∀ q, Measurable fun e => c e q := fun q => (hm q).min measurable_const
  have hc : Measurable c := measurable_pi_iff.2 hcq
  have hid : ∀ i, IdentDistrib (fun ω : ℕ → E => ω i) (fun ω => ω 0) P P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hP, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hw : IsIIDWeightSample P (fun i ω => c (ω i)) :=
    { measurable := fun i => hc.comp (measurable_pi_apply i)
      indep := iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ => c) fun _ => hc
      ident := fun i => (hid i).comp hc
      bounded := fun i ω q => abs_le.2
        ⟨le_min (by linarith [(G (ω i)).weightLength_nonneg' q]) (by norm_num),
          min_le_right _ _⟩ }
  have hmean : ∀ q, ∫ ω, c (ω 0) q ∂P = ∫ e, (G e).weightLength q ∂μ := fun q => by
    have h := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      (hcq q).aestronglyMeasurable
    rw [hP, Measure.infinitePi_map_eval] at h
    rw [← h]
    exact integral_congr_ae ((hle q).mono fun e he => min_eq_left he)
  have hgap' : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
      ∫ ω, c (ω 0) r ∂P < ∫ ω, c (ω 0) s ∂P := fun s hs r hr => by
    rw [hmean, hmean]
    exact hgap s hs r hr
  -- the clamped weights are the weights almost surely
  have hae : ∀ᵐ ω ∂P, ∀ i, c (ω i) = fun q => (G (ω i)).weightLength q := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i)
      |>.quasiMeasurePreserving.ae (ae_all_iff.2 hle)] with ω hω
    funext q
    exact min_eq_left (hω q)
  have h6 := (consistent_of_gap hw hS hgap').2
  have hk : ∀ k, P {ω | Condition6 (sampleScore (fun i ω => c (ω i)) k ω) S} =
      P {ω | GeneCondition6 GeneTreeData.weightLength (fun g : Fin k => G (ω g)) S} := by
    intro k
    have hcongr := measure_sampleScore_congr (P := P) (w := fun i (ω : ℕ → E) => c (ω i))
      (w' := fun i (ω : ℕ → E) q => (G (ω i)).weightLength q) hae
      (fun c => Condition6 c S) k
    have heq : ∀ ω : ℕ → E, sampleScore (fun i ω q => (G (ω i)).weightLength q) k ω =
        fun s => ∑ g : Fin k, (G (ω g)).weightLength s := fun ω => funext fun s =>
      (Fin.sum_univ_eq_sum_range (fun i => (G (ω i)).weightLength s) k).symm
    refine hcongr.trans (congrArg P (Set.ext fun ω => ?_))
    show Condition6 _ S ↔ Condition6 _ S
    rw [heq]
  exact h6.congr hk

/-! ### The naive model -/

/-- Under the naive model on a binary species tree `σ` with `λ ≥ 0`, condition (6) for the
unrooted species tree holds with probability tending to `1`. -/
theorem tendsto_geneCondition6_mscNaive {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => mscNaiveGeneTree lam σ (ω g)) (unroot σ.clusters)})
      atTop (𝓝 1) :=
  tendsto_geneCondition6_weightLength_of_gap (mscSourcesLaw X) (mscNaiveGeneTree lam σ)
    (measurable_mscNaiveWeight lam σ)
    (fun q => (ae_mscNaiveWeight_mem_unit hlam σ q).mono fun _ h => h.2)
    (Phylogenetics.SpeciesTree.isBinaryTree_unroot hσ)
    fun _ hs _ hr => integral_mscNaiveWeight_lt hlam σ hσ hs hr

/-- **Remark 1 for wASTRAL-bl under the naive model, on `n` taxa** (`rem:1`). Let `σ` be a binary
species tree on at least four taxa, `λ ≥ 0`, and the genes independent with the law of the naive
model on `σ`. As the number `k` of genes grows, the probability that their length weights satisfy
condition (6) for the unrooted species tree tends to `1`, and so does the probability that
Algorithm S2, weighting by length, returns the unrooted species tree for every number of rounds
and all shuffles. -/
theorem remark1_mscNaive {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    (hX : 4 ≤ Fintype.card X) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => mscNaiveGeneTree lam σ (ω g)) (unroot σ.clusters)})
        atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (naivePlacement
              (fun g : Fin k => (mscNaiveGeneTree lam σ (ω g)).withSupportOne) univ r π).1 =
              unroot σ.clusters}) atTop (𝓝 1) := by
  have h6 := tendsto_geneCondition6_mscNaive hlam σ hσ
  exact ⟨h6, naivePlacement_consistent (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
    (fun ω g => mscNaiveGeneTree lam σ (ω g)) (fun ω g => mscNaiveGeneTree_nodup lam σ (ω g))
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩)
    (Phylogenetics.SpeciesTree.isBinaryTree_unroot hσ) hX h6⟩

/-- **Remark 2 for wASTRAL-bl under the naive model, on `n` taxa** (`rem:2`). Under the hypotheses
of `remark1_mscNaive` (without the bound on the number of taxa), the probability that Algorithm
S3, weighting by length, returns the unrooted species tree for every number of rounds, all
subsamples with at least four species and all shuffles, tends to `1`. -/
theorem remark2_mscNaive {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (twoStepPlacement
              (fun g : Fin k => (mscNaiveGeneTree lam σ (ω g)).withSupportOne) univ r Ti π).1 =
              unroot σ.clusters}) atTop (𝓝 1) :=
  twoStepPlacement_consistent (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
    (fun ω g => mscNaiveGeneTree lam σ (ω g)) (fun ω g => mscNaiveGeneTree_nodup lam σ (ω g))
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩)
    (Phylogenetics.SpeciesTree.isBinaryTree_unroot hσ)
    (tendsto_geneCondition6_mscNaive hlam σ hσ)

/-! ### The variable-rate model -/

section Variable

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ρ : Ω' → MSCRateField X} {lam ε : ℝ}

/-- Under the variable-rate model on a binary species tree `σ` with rate fields of mean `λ ≥ 0`,
condition (6) for the unrooted species tree holds with probability tending to `1`. -/
theorem tendsto_geneCondition6_mscVariable (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) (hρ : IsMSCRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => mscVariableGeneTree σ ρ (ω g)) (unroot σ.clusters)})
      atTop (𝓝 1) :=
  tendsto_geneCondition6_weightLength_of_gap ((mscSourcesLaw X).prod ν)
    (mscVariableGeneTree σ ρ) (fun q => measurable_mscVariableWeight σ q hρ.measurable)
    (fun q => (ae_mscVariableWeight_mem_unit σ hρ.nonneg q).mono fun _ h => h.2)
    (Phylogenetics.SpeciesTree.isBinaryTree_unroot hσ)
    fun _ hs _ hr => integral_mscVariableWeight_lt hlam σ hσ hρ hs hr

omit [MeasurableSpace Ω'] [IsProbabilityMeasure ν] in
/-- The gene trees of the variable-rate model have every taxon at one leaf. -/
theorem mscVariableGeneTree_nodup (σ : SpeciesTree X) (p : MSCSources X × Ω') :
    (mscVariableGeneTree σ ρ p).tree.leaves.Nodup :=
  (mscGeneTree_leaves σ p.1).1

/-- **Remark 1 for wASTRAL-bl under the variable-rate model, on `n` taxa** (`rem:1`). Let `σ` be a
binary species tree on at least four taxa, and the genes independent, each with its own
coalescent sources and its own rate field drawn from a law `ν` with mean `λ ≥ 0` and variances at
most `ε²` (the segment model of the paper is an instance, `IsMSCSegmentLaw.isMSCRateLaw`). As the
number of genes grows, condition (6) for the unrooted species tree holds with probability tending
to `1`, and Algorithm S2, weighting by length, returns the unrooted species tree with probability
tending to `1`. The paper assumes the hypotheses of Theorem 2, which bound `ε` (Proposition 3);
consistency needs only the positive expected gaps, which hold for every `ε` (`prop3_mean_ge`). -/
theorem remark1_mscVariable (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hρ : IsMSCRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => mscVariableGeneTree σ ρ (ω g)) (unroot σ.clusters)})
        atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (naivePlacement
              (fun g : Fin k => (mscVariableGeneTree σ ρ (ω g)).withSupportOne) univ r π).1 =
              unroot σ.clusters}) atTop (𝓝 1) := by
  have h6 := tendsto_geneCondition6_mscVariable hlam σ hσ hρ
  exact ⟨h6, naivePlacement_consistent (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
    (fun ω g => mscVariableGeneTree σ ρ (ω g)) (fun ω g => mscVariableGeneTree_nodup σ (ω g))
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩)
    (Phylogenetics.SpeciesTree.isBinaryTree_unroot hσ) hX h6⟩

/-- **Remark 2 for wASTRAL-bl under the variable-rate model, on `n` taxa** (`rem:2`). Under the
hypotheses of `remark1_mscVariable` (without the bound on the number of taxa), the probability
that Algorithm S3, weighting by length, returns the unrooted species tree for every number of
rounds, all subsamples with at least four species and all shuffles, tends to `1`. -/
theorem remark2_mscVariable (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    (hρ : IsMSCRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (twoStepPlacement
              (fun g : Fin k => (mscVariableGeneTree σ ρ (ω g)).withSupportOne) univ r Ti π).1 =
              unroot σ.clusters}) atTop (𝓝 1) :=
  twoStepPlacement_consistent (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
    (fun ω g => mscVariableGeneTree σ ρ (ω g)) (fun ω g => mscVariableGeneTree_nodup σ (ω g))
    GeneTreeData.weightLength GeneTreeData.withSupportOne
    (fun G => ⟨G.weightHybrid_withSupportOne, rfl⟩)
    (Phylogenetics.SpeciesTree.isBinaryTree_unroot hσ)
    (tendsto_geneCondition6_mscVariable hlam σ hσ hρ)

end Variable

end Wastral
