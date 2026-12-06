module

public import Wastral.Support.Consistency
public import Wastral.Algorithm.Consistency

/-!
# Remarks 1 and 2 for weighting by support

Zhang, Mirarab 2022, Remark 1: "For a binary true species tree `S*`, as `k → ∞`, `S*` satisfies the
condition of Theorem 4 with an arbitrarily high probability for wASTRAL-s under the assumptions of
Theorem 1 ... Thus, by Theorem 4, Algorithm S2 is a statistically consistent estimator of the
species tree", and Remark 2: "Under assumptions of Theorem 1 for wASTRAL-s ..., Algorithm S3 gives
a statistically consistent estimator of the species trees".

The assumptions of Theorem 1 are read as in `consistent_of_DStrict`, on any number of taxa: the
support weights (3) of the gene trees are independent, identically distributed, and follow the
MSC+Error+Support model on every quartet of `S*` with parameters in the strict `D` (the paper's `D`
has `≥`; consistency needs the strict inequalities). The algorithms weight by support through the
hybrid weights of the gene trees with all lengths set to `0` (`GeneTreeData.withLengthZero`,
`hybrid:special`).

The proof: the support weights satisfy condition (6) with probability tending to `1`
(`consistent_of_DStrict`), and Theorems 4 and 6 conclude (`naivePlacement_consistent`,
`twoStepPlacement_consistent`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology MeasureTheory

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]

/-- **Condition (6) for wASTRAL-s holds with probability tending to `1`** (`rem:1`). If the support
weights of the random gene trees `𝒢 ω g` are independent, identically distributed and follow the
support model on every quartet of the binary tree `S*` with parameters in the strict `D`, then the
probability that the support weights of the first `k` gene trees satisfy condition (6) tends to
`1`. -/
theorem tendsto_geneCondition6_weightSupport {P : Measure Ω} [IsProbabilityMeasure P]
    (𝒢 : Ω → ℕ → GeneTreeData X) {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (hw : IsIIDWeightSample P fun i ω => (𝒢 ω i).weightSupport)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : FollowsSupportModel P (fun i ω => (𝒢 ω i).weightSupport) S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DStrict _) :
    Tendsto (fun k => P {ω | GeneCondition6 GeneTreeData.weightSupport
      (fun g : Fin k => 𝒢 ω g) S}) atTop (𝓝 1) := by
  refine (consistent_of_DStrict hS hw hmodel hD).2.congr fun k =>
    congrArg P (Set.ext fun ω => ?_)
  show Condition6 _ S ↔ Condition6 _ S
  have h : sampleScore (fun i ω => (𝒢 ω i).weightSupport) k ω =
      fun s => ∑ g : Fin k, (𝒢 ω g).weightSupport s :=
    funext fun s => (Fin.sum_univ_eq_sum_range (fun i => (𝒢 ω i).weightSupport s) k).symm
  rw [h]

/-- **Remark 1 for wASTRAL-s** (`rem:1`). Let `S*` be a binary tree on any number (at least four) of
taxa, and let the random gene trees `𝒢 ω g` have distinct leaf labels and support weights (3) that
are independent, identically distributed and follow the support model on every quartet of `S*`
with parameters in the strict `D`: the assumptions of Theorem 1, with the strict inequalities that
consistency needs. As the number `k` of genes grows, the probability that the support weights of
the first `k` gene trees satisfy condition (6) tends to `1`, and so does the probability that
Algorithm S2, run on these gene trees with lengths set to `0` (whose hybrid weights are the support
weights), returns `S*` for every number of rounds and all shuffles. -/
theorem remark1_support {P : Measure Ω} [IsProbabilityMeasure P]
    (𝒢 : Ω → ℕ → GeneTreeData X) (hG : ∀ ω g, (𝒢 ω g).tree.leaves.Nodup)
    {S : Finset (Finset X)} (hS : IsBinaryTree S) (hX : 4 ≤ Fintype.card X)
    (hw : IsIIDWeightSample P fun i ω => (𝒢 ω i).weightSupport)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : FollowsSupportModel P (fun i ω => (𝒢 ω i).weightSupport) S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DStrict _) :
    Tendsto (fun k => P {ω | GeneCondition6 GeneTreeData.weightSupport
        (fun g : Fin k => 𝒢 ω g) S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
        (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
          unroot (naivePlacement (fun g : Fin k => (𝒢 ω g).withLengthZero) univ r π).1 = S})
        atTop (𝓝 1) := by
  have h6 := tendsto_geneCondition6_weightSupport 𝒢 hS hw hmodel hD
  exact ⟨h6, naivePlacement_consistent P 𝒢 hG GeneTreeData.weightSupport
    GeneTreeData.withLengthZero (fun G => ⟨G.weightHybrid_withLengthZero, rfl⟩) hS hX h6⟩

/-- **Remark 2 for wASTRAL-s** (`rem:2`). Under the hypotheses of `remark1_support` (the
assumptions of Theorem 1 with the strict `D`, on any number of taxa), the probability that
Algorithm S3, run on the gene trees with lengths set to `0`, returns `S*` for every number of
rounds, all subsamples with at least four species and all shuffles, tends to `1`. -/
theorem remark2_support {P : Measure Ω} [IsProbabilityMeasure P]
    (𝒢 : Ω → ℕ → GeneTreeData X) (hG : ∀ ω g, (𝒢 ω g).tree.leaves.Nodup)
    {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (hw : IsIIDWeightSample P fun i ω => (𝒢 ω i).weightSupport)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : FollowsSupportModel P (fun i ω => (𝒢 ω i).weightSupport) S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DStrict _) :
    Tendsto (fun k => P {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
      ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
        unroot (twoStepPlacement (fun g : Fin k => (𝒢 ω g).withLengthZero) univ r Ti π).1 = S})
      atTop (𝓝 1) :=
  twoStepPlacement_consistent P 𝒢 hG GeneTreeData.weightSupport GeneTreeData.withLengthZero
    (fun G => ⟨G.weightHybrid_withLengthZero, rfl⟩) hS
    (tendsto_geneCondition6_weightSupport 𝒢 hS hw hmodel hD)

end Wastral
