module

public import Wastral.Length.MSCTimes.Sources

/-!
# The multispecies coalescent with coalescence times on a species tree on `n` taxa

Zhang, Mirarab 2022, Supplementary Material, equation (10): the true gene tree `G*` of one gene,
with the heights of its nodes in coalescent units (CU), under the multispecies coalescent on a
rooted species tree on any finite set `X` of taxa, one lineage sampled per taxon.

The species tree is the collection's `Phylogenetics.SpeciesTree X`: a hierarchy of clusters on `X`
with a positive CU length on the branch above each cluster other than the root. Its nodes need not
be at the same height (pendant branches have their own lengths). `speciesHeight σ S` is the height
of the most recent common ancestor of `S` in `σ`, with the root at height `0`: minus the total
length of the branches above the clusters that contain `S`. The population of a cluster `A` is the
branch above its node, from `speciesHeight σ A` to the node of its parent (`populationTop σ A`,
`⊤` for the root, whose population lasts forever).

`mscLineages σ ω A`: the lineages leaving the population of `A`. A leaf `{x}` holds the lineage
of `x`, sampled at the height of the leaf; an internal cluster holds the lineages leaving its
children. In each population, Kingman's coalescent (`coalescePopulation`) runs from the bottom of
the branch to its top, reading the waiting times and the pairs of `ω` for that population. The
populations are run from the leaves up, so this is the construction of the four-taxon gene tree
(`QuartetSpeciesTree.geneTree`) on any species tree. `mscGeneTree σ ω`: the first (and, above the
root, the only) lineage leaving the root population.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The height, in CU, of the most recent common ancestor of the taxa `S` in the species tree
`σ`, with the root at height `0`: minus the total length of the branches above the clusters of `σ`
that contain `S`. -/
def speciesHeight (σ : SpeciesTree X) (S : Finset X) : ℝ :=
  -∑ B ∈ σ.clusters with S ⊆ B ∧ B ≠ univ, σ.length B

/-- The top of the population of the cluster `A`: the height of the parent of its node, `⊤` for
the root. -/
def populationTop (σ : SpeciesTree X) (A : Finset X) : WithTop ℝ :=
  if A = univ then ⊤ else ((speciesHeight σ A + σ.length A : ℝ) : WithTop ℝ)

/-- The lineages leaving the population of the cluster `A` of the species tree `σ`, for the
sources `ω`: the lineages entering it (the lineage of `x`, sampled at the height of the leaf, for
`A = {x}`; the lineages leaving its children otherwise) run Kingman's coalescent from the bottom
of its branch to its top. -/
def mscLineages (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) : List (TimedTree X) :=
  coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A) (speciesHeight σ A)
    ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
      (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1)
termination_by A.card
decreasing_by
  rename_i B
  exact Finset.card_lt_card (mem_childClusters.1 (Finset.mem_toList.1 B.2)).2.1

/-- **The true gene tree `G*`** of one gene under the multispecies coalescent on the species tree
`σ`, with the heights of its nodes, as a function of the sources: the lineage leaving the root
population (`eq:10`). -/
def mscGeneTree (σ : SpeciesTree X) (ω : MSCSources X) : TimedTree X :=
  (mscLineages σ ω univ).headD (.leaf (σ.nonempty_of_mem univ σ.univ_mem).choose 0)

end Wastral
