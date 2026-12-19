module

public import Wastral.Algorithm.Place
public import PhyloAstral.NodeDP

/-!
# Theorem 3 and the final dynamic program in the vocabulary of ASTRAL-Pro 2

wASTRAL's placement step (Supplementary Algorithm S1, `Place`) and its final step (Supplementary
Algorithm S2, `OptimalTreeDP`) run ASTRAL's recursion over rooted nodes. The program, Theorem 3
(`thm:3`: the placement step returns an optimal placement) and the correctness of the final dynamic
program (`dp:correct`), for any quartet weights `w : QuartetTree X → ℝ`, are in the library
lean4-phylo-astral, which the methods built on ASTRAL share (`PhyloAstral/NodeDP.lean`, namespace
`PhyloAstral`): the program over allowed rooted nodes (`PhyloAstral.rootedNodes`,
`PhyloAstral.IsNodeTree`, `PhyloAstral.nodeValue`, `PhyloAstral.nodeTrace`), the output of `Place`
(`PhyloAstral.placementNodes`, `PhyloAstral.placeBest`), the final step
(`PhyloAstral.finalNodes`, `PhyloAstral.finalTree`, `PhyloAstral.NodesIn`), the two statements
(`PhyloAstral.Theorem3`, `PhyloAstral.DynamicProgram`) and their proofs (`PhyloAstral.theorem3`,
`PhyloAstral.dynamicProgram`, with `PhyloAstral.nodeTrace_spec` and
`PhyloAstral.isNodeTree_placementNodes_iff`). The names of the namespace `Wastral.AstralPro2` are
deprecated aliases of them.

`placeSpecies_score_eq_placeBest` relates the output of Algorithm S1 (`Wastral.placeSpecies`, which
computes the tripartition weights from the gene trees) to `PhyloAstral.placeBest`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics PhyloAstral
open scoped Classical

namespace Wastral.AstralPro2

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The program over rooted nodes, in lean4-phylo-astral -/

@[deprecated (since := "2026-12-14")] alias rootedNodes := PhyloAstral.rootedNodes
@[deprecated (since := "2026-12-14")] alias IsNodeTree := PhyloAstral.IsNodeTree
@[deprecated (since := "2026-12-14")] alias nodeSplits := PhyloAstral.nodeSplits
@[deprecated (since := "2026-12-14")] alias card_lt_of_mem_nodeSplits :=
  PhyloAstral.card_lt_of_mem_nodeSplits
@[deprecated (since := "2026-12-14")] alias card_sdiff_lt_of_mem_nodeSplits :=
  PhyloAstral.card_sdiff_lt_of_mem_nodeSplits
@[deprecated (since := "2026-12-14")] alias nodeValue := PhyloAstral.nodeValue
@[deprecated (since := "2026-12-14")] alias nodeOptimalSplits := PhyloAstral.nodeOptimalSplits
@[deprecated (since := "2026-12-14")] alias nodeTrace := PhyloAstral.nodeTrace
@[deprecated (since := "2026-12-14")] alias placementNodes := PhyloAstral.placementNodes
@[deprecated (since := "2026-12-14")] alias placeBest := PhyloAstral.placeBest
@[deprecated (since := "2026-12-14")] alias Theorem3 := PhyloAstral.Theorem3
@[deprecated (since := "2026-12-14")] alias finalNodes := PhyloAstral.finalNodes
@[deprecated (since := "2026-12-14")] alias finalTree := PhyloAstral.finalTree
@[deprecated (since := "2026-12-14")] alias NodesIn := PhyloAstral.NodesIn
@[deprecated (since := "2026-12-14")] alias DynamicProgram := PhyloAstral.DynamicProgram

@[deprecated (since := "2026-12-14")] alias mem_rootedNodes := PhyloAstral.mem_rootedNodes
@[deprecated (since := "2026-12-14")] alias IsNodeTree.isBinaryClusterTree :=
  PhyloAstral.IsNodeTree.isBinaryClusterTree
@[deprecated (since := "2026-12-14")] alias IsNodeTree.mono := PhyloAstral.IsNodeTree.mono
@[deprecated (since := "2026-12-14")] alias IsNodeTree.mem_of_mem_childClusters :=
  PhyloAstral.IsNodeTree.mem_of_mem_childClusters
@[deprecated (since := "2026-12-14")] alias IsBinaryClusterTree.isNodeTree_rootedNodes :=
  PhyloAstral.IsBinaryClusterTree.isNodeTree_rootedNodes
@[deprecated (since := "2026-12-14")] alias nodeValue_of_card_eq_one :=
  PhyloAstral.nodeValue_of_card_eq_one
@[deprecated (since := "2026-12-14")] alias nodeValue_of_card_ne_one :=
  PhyloAstral.nodeValue_of_card_ne_one
@[deprecated (since := "2026-12-14")] alias IsNodeTree.coe_treeWeight_le :=
  PhyloAstral.IsNodeTree.coe_treeWeight_le
@[deprecated (since := "2026-12-14")] alias nodeTrace_spec_of_ne_bot :=
  PhyloAstral.nodeTrace_spec_of_ne_bot
@[deprecated (since := "2026-12-14")] alias isBinaryClusterTree_rootedAt :=
  PhyloAstral.isBinaryClusterTree_rootedAt
@[deprecated (since := "2026-12-14")] alias childClusters_rootedAt_univ :=
  PhyloAstral.childClusters_rootedAt_univ
@[deprecated (since := "2026-12-14")] alias eq_insert_childClusters_of_isVertexPartition :=
  PhyloAstral.eq_insert_childClusters_of_isVertexPartition
@[deprecated (since := "2026-12-14")] alias isNodeTree_placementNodes_iff :=
  PhyloAstral.isNodeTree_placementNodes_iff
@[deprecated (since := "2026-12-14")] alias nodeTrace_spec := PhyloAstral.nodeTrace_spec
@[deprecated (since := "2026-12-14")] alias theorem3 := PhyloAstral.theorem3
@[deprecated (since := "2026-12-14")] alias dynamicProgram := PhyloAstral.dynamicProgram

/-! ### Algorithm S1 -/

/-- The output of Algorithm S1 (`Wastral.placeSpecies`, from the gene trees) has the score of
`PhyloAstral.placeBest` for the total hybrid weights: both are optimal placements (Theorem 3). -/
theorem placeSpecies_score_eq_placeBest {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {R : Finset (Finset X)} {LS : Finset X} {i : X}
    (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) :
    quartetSupport (restrictWeight (insert i LS) fun s => ∑ g, (𝒢 g).weightHybrid s)
        (placeSpecies 𝒢 R LS i).tree =
      quartetSupport (restrictWeight (insert i LS) fun s => ∑ g, (𝒢 g).weightHybrid s)
        (PhyloAstral.placeBest (fun s => ∑ g, (𝒢 g).weightHybrid s) R LS i) := by
  obtain ⟨hmem, -, hopt⟩ := placeSpecies_optimal hG hR hi hcov
  obtain ⟨hmem', hopt'⟩ := (PhyloAstral.theorem3 : PhyloAstral.Theorem3 X)
    (fun s => ∑ g, (𝒢 g).weightHybrid s) univ LS R i hR hi
  have hL : insert i LS = LS ∪ {i} := (union_singleton_eq_insert (i := i) LS).symm
  have h1 := hopt _ hmem'
  have h2 := hopt' _ hmem
  rw [treeScore_eq_quartetSupport, treeScore_eq_quartetSupport, ← hL] at h1
  linarith

end Wastral.AstralPro2
