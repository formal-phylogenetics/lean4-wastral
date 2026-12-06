module

public import Wastral.Length.MSCTimes.GeneTree
public import Wastral.Length.Proposition3.Measurable
public import Mathlib.Probability.IdentDistrib

/-!
# The quartets of the coalescent with coalescence times: restriction and marginalization

Zhang, Mirarab 2022, Remark 1 ("as `k → ∞`, `S*` satisfies the condition of Theorem 4 with an
arbitrarily high probability ... for wASTRAL-bl under the assumptions of Theorem 2"). The
assumptions of Theorem 2 (Propositions 2 and 3) are stated on a quartet species tree; on a species
tree `S*` on `n` taxa they apply to each quartet `{a, b, c, d}` through the gene tree that the
true gene tree induces on it, whose law is that of the multispecies coalescent on the species tree
that `S*` induces on the quartet.

* `TimedTree.lower T c`: the timed tree `T` with its heights measured from the height `c`.
* `TimedTree.induce T g`: the timed tree that `T` induces on the taxa labelled by the partial
  relabelling `g : X → Option Y`, relabelled by `g`: the rooted tree induced on these taxa (the
  nodes left with one child suppressed, as `Phylogenetics.GeneTree.restrict`), each node at the
  height of the node of `T` with the same taxa of `Y` below it, the most recent common ancestor of
  these taxa in `T`.
* `TimedTree.restrictQuartet T e c`: the timed tree induced on the quartet `e 0, e 1, e 2, e 3`,
  relabelled `0, 1, 2, 3`, with its heights measured from `c`.
* `TimedTree.profile T`: the shape of `T` (its taxa and its clusters) with the heights of its
  clusters (`0` on the other sets): what the branch lengths and the length weights (4) of `T` are
  computed from.
* `QuartetSpeciesTree.IsInducedBy S σ e`: the four-taxon species tree `S` is the species tree that
  `σ` induces on the quartet `e 0, …, e 3`, relabelled `0, …, 3`: its clusters are the nonempty
  traces on the quartet of the clusters of `σ`, and the node of each cluster `D` is at the height
  of the most recent common ancestor of `e(D)` in `σ`, measured from that of `e 0` and `e 1`.

## Main statement

* `marginal_quartet` (`msc-times:marginal`): the law of the timed tree that the true gene tree on
  `X` induces on a quartet is the law of the true gene tree of the four-taxon coalescent
  (`QuartetSpeciesTree.geneTree`) on the induced quartet species tree.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

namespace TimedTree

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The timed tree `T` with its heights measured from the height `c`. -/
def lower (T : TimedTree X) (c : ℝ) : TimedTree X := ⟨T.tree, fun C => T.height C - c⟩

/-- The timed tree that the gene tree `t` with the heights `h` of its clusters induces on the
taxa labelled by `g`, relabelled by `g`; `none` if `g` labels none of its taxa. -/
def induceAux (g : X → Option Y) (h : Finset X → ℝ) : GeneTree X → Option (TimedTree Y)
  | .leaf x => (g x).map fun y => .leaf y (h {x})
  | .node l r =>
    match induceAux g h l, induceAux g h r with
    | some l', some r' => some (l'.join r' (h (l.leafSet ∪ r.leafSet)))
    | some l', none => some l'
    | none, r' => r'

/-- The timed tree that `T` induces on the taxa labelled by the partial relabelling `g`,
relabelled by `g`: the rooted tree induced on these taxa, with the nodes left with one child
suppressed, each node at the height of the most recent common ancestor in `T` of the taxa below
it; `none` if `g` labels none of the taxa of `T`. -/
def induce (T : TimedTree X) (g : X → Option Y) : Option (TimedTree Y) :=
  induceAux g T.height T.tree

/-- The clusters of `T` with the heights of their nodes: the shape of `T` (its taxa and its
clusters) and the height of each cluster (`0` on the sets that are not clusters). -/
def profile (T : TimedTree X) : (Finset X × Finset (Finset X)) × (Finset X → ℝ) :=
  (T.shape, fun C => if C ∈ T.tree.clusters then T.height C else 0)

end TimedTree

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

/-- **Marginalization of the coalescent with coalescence times to a quartet**
(`msc-times:marginal`). Let `S` be the quartet species tree that the species tree `σ` on `X`
induces on the quartet `e 0, e 1, e 2, e 3`. Under the multispecies coalescent on `σ`, the timed
tree that the true gene tree induces on the quartet, relabelled `0, 1, 2, 3` and with its heights
measured from the node `p` of `S` (the most recent common ancestor of `e 0` and `e 1` in `σ`), has
the law of the true gene tree of the multispecies coalescent on `S`: their clusters and the
heights of their clusters (`TimedTree.profile`) are identically distributed. -/
theorem marginal_quartet (σ : SpeciesTree X) (e : Fin 4 ↪ X) (S : QuartetSpeciesTree)
    (hS : S.IsInducedBy σ e) :
    IdentDistrib
      (fun ω => ((mscGeneTree σ ω).restrictQuartet e
        (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).profile)
      (fun ω => (S.geneTree ω).profile) (mscSourcesLaw X) sourcesLaw := by
  sorry

end Wastral
