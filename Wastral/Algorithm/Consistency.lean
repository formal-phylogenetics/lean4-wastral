module

public import Wastral.Algorithm.DAC
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Statistical consistency of Algorithms S2 and S3 (Remarks 1 and 2)

Zhang, Mirarab 2022, Methods "Dynamic Programming" (Remark 1) and "DAC Algorithm" (Remark 2).

Remark 1: "For a binary true species tree `S*`, as `k → ∞`, `S*` satisfies the condition of Theorem
4 with an arbitrarily high probability for wASTRAL-s under the assumptions of Theorem 1 and for
wASTRAL-bl under the assumptions of Theorem 2. ... Thus, by Theorem 4, Algorithm S2 is a
statistically consistent estimator of the species tree under the assumptions of Theorems 1 and 2."
Remark 2: the same for Algorithm S3, by Theorem 6.

Here the probability that (6) holds tending to `1` is a hypothesis (`h6`). For the support model of
Theorem 1, on any number of taxa, it is `Wastral.consistent_of_DStrict` and
`Wastral.theorem1_consistency` (`Wastral/Support/Consistency.lean`), and the two remarks for
wASTRAL-s are `Wastral.remark1_support` and `Wastral.remark2_support`
(`Wastral/Support/Remark1.lean`). For the length models of Theorem 2, the two remarks for wASTRAL-bl
are `Wastral.remark1_naive` and `Wastral.remark1_variable` (with their Remark 2) on four taxa
(`Wastral/Length/Remark1.lean`), and `Wastral.remark1_mscNaive`, `Wastral.remark2_mscNaive`,
`Wastral.remark1_mscVariable` and `Wastral.remark2_mscVariable` on any number of taxa
(`Wastral/Length/MSCTimes/Remark1.lean`). The gene trees are random, `𝒢 ω g` for `g ∈ ℕ`, the first
`k` of them forming the input; the weighting `w` is computed by the algorithm on the gene trees
`φ G` (`GeneTreeData.withLengthZero` for wASTRAL-s, `GeneTreeData.withSupportOne` for wASTRAL-bl,
the identity for wASTRAL-h), whose hybrid weights are `w` (`hybrid:special`).

For Algorithm S3 the subsamples `T_i` are drawn independently of the gene trees, and Theorem 6 needs
every `T_i` to have at least four species; on a fixed set of species the event that some `T_i` is
smaller has a fixed positive probability (`subsampleProb_card_lt_four_pos`), so Remark 2 holds on
the event that every `T_i` has at least four species.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology MeasureTheory
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Remark 1** (`rem:1`): Algorithm S2 is statistically consistent. If the probability that the
first `k` gene trees satisfy (6) for the weighting `w` tends to `1` as `k → ∞`, then the probability
that `NaivePlacement` (on the gene trees `φ G`, for every `r ≥ 1` and all shuffles) outputs `S*`
tends to `1`. -/
theorem naivePlacement_consistent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (𝒢 : Ω → ℕ → GeneTreeData X)
    (hG : ∀ ω g, (𝒢 ω g).tree.leaves.Nodup) (w : GeneTreeData X → QuartetTree X → ℝ)
    (φ : GeneTreeData X → GeneTreeData X)
    (hφ : ∀ G, (φ G).weightHybrid = w G ∧ (φ G).tree = G.tree) {Sstar : Finset (Finset X)}
    (hS : IsBinaryTree Sstar) (hX : 4 ≤ Fintype.card X)
    (h6 : Tendsto (fun k => μ {ω | GeneCondition6 w (fun g : Fin k => 𝒢 ω g) Sstar}) atTop (𝓝 1)) :
    Tendsto (fun k => μ {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
      (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
        unroot (naivePlacement (fun g : Fin k => φ (𝒢 ω g)) univ r π).1 = Sstar}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds
    (fun k => measure_mono fun ω hω => ?_) fun k => prob_le_one
  intro r hr π hπ
  exact naivePlacement_eq_of_weighting w φ hφ (fun g => hG ω g) hS hω hX hr π hπ

/-- **Remark 2** (`rem:2`): Algorithm S3 is statistically consistent, on the event that every
subsample has at least four species. If the probability that the first `k` gene trees satisfy (6)
for the weighting `w` tends to `1`, then the probability that `TwoStepPlacement` (on the gene trees
`φ G`) outputs `S*` for every `r ≥ 1`, all subsamples of at least four species and all shuffles,
tends to `1`. -/
theorem twoStepPlacement_consistent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (𝒢 : Ω → ℕ → GeneTreeData X)
    (hG : ∀ ω g, (𝒢 ω g).tree.leaves.Nodup) (w : GeneTreeData X → QuartetTree X → ℝ)
    (φ : GeneTreeData X → GeneTreeData X)
    (hφ : ∀ G, (φ G).weightHybrid = w G ∧ (φ G).tree = G.tree) {Sstar : Finset (Finset X)}
    (hS : IsBinaryTree Sstar)
    (h6 : Tendsto (fun k => μ {ω | GeneCondition6 w (fun g : Fin k => 𝒢 ω g) Sstar}) atTop (𝓝 1)) :
    Tendsto (fun k => μ {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
      ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
        unroot (twoStepPlacement (fun g : Fin k => φ (𝒢 ω g)) univ r Ti π).1 = Sstar})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds
    (fun k => measure_mono fun ω hω => ?_) fun k => prob_le_one
  intro r hr Ti hTi π hπ
  refine twoStepPlacement_eq (fun g => (hφ (𝒢 ω g)).2 ▸ hG ω g) hS (fun s hs t ht => ?_) hr Ti hTi
    π hπ
  simp only [(hφ _).1]
  exact hω s hs t ht

end Wastral
