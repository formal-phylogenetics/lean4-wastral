module

public import Wastral.Length.Proposition3.Measurable
public import Phylogenetics.MSC.Times.Defs
public import Phylogenetics.Tree.GeneTree.TimedInduce

/-!
# The quartets of the coalescent with coalescence times: restriction and marginalization

Zhang, Mirarab 2022, Remark 1 ("as `k → ∞`, `S*` satisfies the condition of Theorem 4 with an
arbitrarily high probability ... for wASTRAL-bl under the assumptions of Theorem 2"). The
assumptions of Theorem 2 (Propositions 2 and 3) are stated on a quartet species tree; on a species
tree `S*` on `n` taxa they apply to each quartet `{a, b, c, d}` through the gene tree that the
true gene tree induces on it, whose law is that of the multispecies coalescent on the species tree
that `S*` induces on the quartet.

The timed trees are those of lean4-phylogenetics (`Phylogenetics.TimedTree`), with
`TimedTree.lower T c`, the timed tree `T` with its heights measured from the height `c`;
`TimedTree.induce T g`, the timed tree that `T` induces on the taxa labelled by the partial
relabelling `g : X → Option Y`, relabelled by `g` (the rooted tree induced on these taxa, the nodes
left with one child suppressed, each node at the height of the most recent common ancestor in `T`
of the taxa of `Y` below it); and `TimedTree.profile T`, the shape of `T` with the heights of its
clusters (`0` on the other sets), what the branch lengths and the length weights (4) of `T` are
computed from (`Phylogenetics.Tree.GeneTree.Timed`, `Phylogenetics.Tree.GeneTree.TimedInduce`).

* `TimedTree.restrictQuartet T e c`: the timed tree induced on the quartet `e 0, e 1, e 2, e 3`,
  relabelled `0, 1, 2, 3`, with its heights measured from `c`.
* `QuartetSpeciesTree.IsInducedBy S σ e`: the four-taxon species tree `S` is the species tree that
  `σ` induces on the quartet `e 0, …, e 3`, relabelled `0, …, 3`: its clusters are the nonempty
  traces on the quartet of the clusters of `σ`, and the node of each cluster `D` is at the height
  of the most recent common ancestor of `e(D)` in `σ`, measured from that of `e 0` and `e 1`.

The marginalization of the coalescent to a quartet, `marginal_quartet` (`msc-times:marginal`), is
stated in `Wastral.Length.MSCTimes.Marginal`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The relabelling of a quartet `e 0, e 1, e 2, e 3` of taxa as `0, 1, 2, 3`, `none` on the other
taxa. -/
def quartetLabel (e : Fin 4 ↪ X) (x : X) : Option (Fin 4) :=
  (List.finRange 4).find? fun i => decide (e i = x)

/-- The timed tree that `T` induces on the quartet `e 0, e 1, e 2, e 3`, relabelled
`0, 1, 2, 3`, with its heights measured from `c`: each node at the height, minus `c`, of the most
recent common ancestor in `T` of the taxa of the quartet below it. -/
def TimedTree.restrictQuartet (T : TimedTree X) (e : Fin 4 ↪ X) (c : ℝ) : TimedTree (Fin 4) :=
  ((T.lower c).induce (quartetLabel e)).getD (.leaf 0 0)

/-- The quartet species tree `S` is the species tree that `σ` induces on the quartet
`e 0, e 1, e 2, e 3`, relabelled `0, 1, 2, 3`: its clusters are the nonempty traces on the quartet
of the clusters of `σ`, and the node of each of its clusters `D` is at the height in `σ` of the
most recent common ancestor of `e(D)`, measured from that of `e 0` and `e 1` (the node `p` of
`S`). -/
structure QuartetSpeciesTree.IsInducedBy (S : QuartetSpeciesTree) (σ : SpeciesTree X)
    (e : Fin 4 ↪ X) : Prop where
  mem_clusters : ∀ D : Finset (Fin 4),
    D ∈ S.clusters ↔ D.Nonempty ∧ ∃ A ∈ σ.clusters, A ∩ univ.map e = D.map e
  nodeHeight : ∀ D ∈ S.clusters,
    S.nodeHeight D = speciesHeight σ (D.map e) - speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)

end Wastral
