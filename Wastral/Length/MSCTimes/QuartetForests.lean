module

public import Wastral.Length.MSCTimes.Valid
public import Wastral.Length.MSCTimes.Induce
public import Phylogenetics.MSC.Times.Basic
public import Phylogenetics.Coalescent.Times.Kingman

/-!
# The forests of the lineages of the quartet under the coalescent on a quartet species tree

`QuartetSpeciesTree.forestLaw S D s`: the law of the forest of the lineages of the taxa `D` of
the quartet species tree `S` at the top `s` of the population above the node of `D`, under the
multispecies coalescent on `S`. For a leaf it is its lineage; for an internal node, the forests
of its two children, independent, enter its population at its height and run Kingman's
coalescent (`nodeLaw`), the law `kingmanLaw` of lean4-phylogenetics
(`Phylogenetics.Coalescent.Times.Kingman`) on the taxa `Fin 4`.

* `forestLaw_node`: the forest of a node from the forests of its children.
* `forestLaw_bind_kingmanLaw`: running the coalescent further up from the top `s` of a branch is
  the forest at a higher top.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped ENNReal

namespace Wastral

/-! ### Forests of leaves, and nodes -/

/-- The forest of the single lineage of the taxon `i`, sampled at height `h`. -/
def leafObs (i : Fin 4) (h : ℝ) : ForestObs (Fin 4) := forestObs [TimedTree.leaf i h]

/-- The coalescent leaves a single lineage unchanged. -/
theorem kingmanLaw_leafObs (t : ℝ) (top : WithTop ℝ) (i : Fin 4) (h : ℝ) :
    kingmanLaw t top (leafObs i h) = Measure.dirac (leafObs i h) := by
  refine kingmanLaw_of_card_le_one ⟨[TimedTree.leaf i h], ?_, rfl⟩ ?_ t top
  · simp [ValidForest, lineageTaxa, TimedTree.leaf, GeneTree.leaves]
  · simp [forestObs]

/-- The law of the forest leaving a population entered at height `h` by two independent forests
with laws `μ` and `ν`, at its top `s`. -/
def nodeLaw (μ ν : Measure (ForestObs (Fin 4))) (h : ℝ) (s : WithTop ℝ) :
    Measure (ForestObs (Fin 4)) :=
  ((μ.prod ν).map fun p => p.1.union p.2).bind (kingmanLaw h s)

/-- `nodeLaw` of probability measures is a probability measure. -/
instance (μ ν : Measure (ForestObs (Fin 4))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ℝ) (s : WithTop ℝ) : IsProbabilityMeasure (nodeLaw μ ν h s) := by
  constructor
  rw [nodeLaw, Measure.bind_apply MeasurableSet.univ (measurable_kingmanLaw _ _).aemeasurable]
  simp only [measure_univ, lintegral_const, one_mul]

/-- `nodeLaw` does not depend on the order of the two children. -/
theorem nodeLaw_comm (μ ν : Measure (ForestObs (Fin 4))) [SFinite μ] [SFinite ν] (h : ℝ)
    (s : WithTop ℝ) : nodeLaw μ ν h s = nodeLaw ν μ h s := by
  unfold nodeLaw
  rw [← Measure.prod_swap, Measure.map_map measurable_forestObs_union measurable_swap]
  congr 3
  funext p
  exact ForestObs.union_comm _ _

/-- `nodeLaw` of two given forests. -/
theorem nodeLaw_dirac_dirac (x y : ForestObs (Fin 4)) (h : ℝ) (s : WithTop ℝ) :
    nodeLaw (Measure.dirac x) (Measure.dirac y) h s = kingmanLaw h s (x.union y) := by
  unfold nodeLaw
  rw [Measure.dirac_prod_dirac, Measure.map_dirac' measurable_forestObs_union,
    Measure.dirac_bind (measurable_kingmanLaw _ _)]

/-- `nodeLaw` with a given forest on the right. -/
theorem nodeLaw_dirac_right (μ : Measure (ForestObs (Fin 4))) [SFinite μ]
    (y : ForestObs (Fin 4)) (h : ℝ) (s : WithTop ℝ) :
    nodeLaw μ (Measure.dirac y) h s = (μ.map fun o => o.union y).bind (kingmanLaw h s) := by
  unfold nodeLaw
  rw [Measure.prod_dirac, Measure.map_map measurable_forestObs_union measurable_prodMk_right]
  rfl

/-- Running the coalescent further up from the top `s` of the population of a node. -/
theorem nodeLaw_bind_kingmanLaw (μ ν : Measure (ForestObs (Fin 4))) {h s : ℝ} (hs : h ≤ s)
    {s' : WithTop ℝ} (hss : (s : WithTop ℝ) ≤ s') :
    (nodeLaw μ ν h s).bind (kingmanLaw s s') = nodeLaw μ ν h s' := by
  unfold nodeLaw
  rw [Measure.bind_bind (measurable_kingmanLaw _ _).aemeasurable
    (measurable_kingmanLaw _ _).aemeasurable]
  congr 1
  funext o
  exact kingmanLaw_bind_kingmanLaw o hs hss

/-! ### The forests on a quartet species tree -/

namespace QuartetSpeciesTree

/-- **The forest of the lineages of the taxa `D`** at the top `s` of the population above the node
of `D`, under the multispecies coalescent on the quartet species tree `S`. -/
def forestLaw : QuartetSpeciesTree → Finset (Fin 4) → WithTop ℝ → Measure (ForestObs (Fin 4))
  | caterpillar f y₀ la lb lc ld, D, s =>
    let l0 := Measure.dirac (leafObs 0 (-la))
    let l1 := Measure.dirac (leafObs 1 (-lb))
    let l2 := Measure.dirac (leafObs 2 (f - lc))
    let l3 := Measure.dirac (leafObs 3 (f + y₀ - ld))
    if D = {0} then l0 else if D = {1} then l1 else if D = {2} then l2 else if D = {3} then l3
    else if D = {0, 1} then nodeLaw l0 l1 0 s
    else if D = {0, 1, 2} then nodeLaw (nodeLaw l0 l1 0 f) l2 f s
    else if D = univ then nodeLaw (nodeLaw (nodeLaw l0 l1 0 f) l2 f (f + y₀ : ℝ)) l3 (f + y₀) s
    else Measure.dirac (forestObs [])
  | balanced x₀ y₀ la lb lc ld, D, s =>
    let l0 := Measure.dirac (leafObs 0 (-la))
    let l1 := Measure.dirac (leafObs 1 (-lb))
    let l2 := Measure.dirac (leafObs 2 (x₀ - y₀ - lc))
    let l3 := Measure.dirac (leafObs 3 (x₀ - y₀ - ld))
    if D = {0} then l0 else if D = {1} then l1 else if D = {2} then l2 else if D = {3} then l3
    else if D = {0, 1} then nodeLaw l0 l1 0 s
    else if D = {2, 3} then nodeLaw l2 l3 (x₀ - y₀) s
    else if D = univ then nodeLaw (nodeLaw l0 l1 0 x₀) (nodeLaw l2 l3 (x₀ - y₀) x₀) x₀ s
    else Measure.dirac (forestObs [])

/-- `forestLaw` is a probability measure. -/
instance (S : QuartetSpeciesTree) (D : Finset (Fin 4)) (s : WithTop ℝ) :
    IsProbabilityMeasure (S.forestLaw D s) := by
  cases S <;> simp only [forestLaw] <;> split_ifs <;> infer_instance

end QuartetSpeciesTree

namespace QuartetSpeciesTree

/-- The forest of a leaf of a quartet species tree is its lineage. -/
theorem forestLaw_singleton (S : QuartetSpeciesTree) (i : Fin 4) (s : WithTop ℝ) :
    S.forestLaw {i} s = Measure.dirac (leafObs i (S.nodeHeight {i})) := by
  cases S <;> fin_cases i <;> simp (config := {decide := true}) [forestLaw, nodeHeight]

/-- The forest of no taxon is empty. -/
theorem forestLaw_empty (S : QuartetSpeciesTree) (s : WithTop ℝ) :
    S.forestLaw ∅ s = Measure.dirac (forestObs []) := by
  cases S <;> simp (config := {decide := true}) [forestLaw]

/-- The children of the internal nodes of the caterpillar. -/
theorem caterpillar_children : ∀ D ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} :
      Finset (Finset (Fin 4))),
    ∀ D₁ ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} : Finset (Finset (Fin 4))),
    ∀ D₂ ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} : Finset (Finset (Fin 4))),
    Disjoint D₁ D₂ → D₁ ∪ D₂ = D →
    (D = {0, 1} ∧ ((D₁ = {0} ∧ D₂ = {1}) ∨ (D₁ = {1} ∧ D₂ = {0}))) ∨
    (D = {0, 1, 2} ∧ ((D₁ = {0, 1} ∧ D₂ = {2}) ∨ (D₁ = {2} ∧ D₂ = {0, 1}))) ∨
    (D = univ ∧ ((D₁ = {0, 1, 2} ∧ D₂ = {3}) ∨ (D₁ = {3} ∧ D₂ = {0, 1, 2}))) := by
  decide

/-- The children of the internal nodes of the balanced tree. -/
theorem balanced_children : ∀ D ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} :
      Finset (Finset (Fin 4))),
    ∀ D₁ ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} : Finset (Finset (Fin 4))),
    ∀ D₂ ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} : Finset (Finset (Fin 4))),
    Disjoint D₁ D₂ → D₁ ∪ D₂ = D →
    (D = {0, 1} ∧ ((D₁ = {0} ∧ D₂ = {1}) ∨ (D₁ = {1} ∧ D₂ = {0}))) ∨
    (D = {2, 3} ∧ ((D₁ = {2} ∧ D₂ = {3}) ∨ (D₁ = {3} ∧ D₂ = {2}))) ∨
    (D = univ ∧ ((D₁ = {0, 1} ∧ D₂ = {2, 3}) ∨ (D₁ = {2, 3} ∧ D₂ = {0, 1}))) := by
  decide

/-- **The forest of a node from the forests of its children**: they enter the population of the
node at its height, independent, and run Kingman's coalescent. -/
theorem forestLaw_node (S : QuartetSpeciesTree) {D D₁ D₂ : Finset (Fin 4)}
    (hD : D ∈ S.clusters) (h₁ : D₁ ∈ S.clusters) (h₂ : D₂ ∈ S.clusters) (hd : Disjoint D₁ D₂)
    (hu : D₁ ∪ D₂ = D) (s : WithTop ℝ) :
    S.forestLaw D s = nodeLaw (S.forestLaw D₁ (S.nodeHeight D)) (S.forestLaw D₂ (S.nodeHeight D))
      (S.nodeHeight D) s := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    rcases caterpillar_children D hD D₁ h₁ D₂ h₂ hd hu with
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp (config := {decide := true}) only [forestLaw, nodeHeight, ite_true, ite_false] <;>
      exact nodeLaw_comm _ _ _ _
  | balanced x₀ y₀ la lb lc ld =>
    rcases balanced_children D hD D₁ h₁ D₂ h₂ hd hu with
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp (config := {decide := true}) only [forestLaw, nodeHeight, ite_true, ite_false] <;>
      exact nodeLaw_comm _ _ _ _

/-- **Running the coalescent further up**: the forest of a cluster at the top `s` of its branch,
run through a population from `s` to `s'` with no other lineage, is its forest at `s'`. -/
theorem forestLaw_bind_kingmanLaw (S : QuartetSpeciesTree) {D : Finset (Fin 4)}
    (hD : D ∈ S.clusters) {s : ℝ} (hs : S.nodeHeight D ≤ s) {s' : WithTop ℝ}
    (hss : (s : WithTop ℝ) ≤ s') :
    (S.forestLaw D s).bind (kingmanLaw s s') = S.forestLaw D s' := by
  have hleaf : ∀ i : Fin 4, (S.forestLaw {i} s).bind (kingmanLaw s s') = S.forestLaw {i} s' := by
    intro i
    rw [forestLaw_singleton, forestLaw_singleton, Measure.dirac_bind (measurable_kingmanLaw _ _),
      kingmanLaw_leafObs]
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    simp only [clusters, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hleaf 0
    · exact hleaf 1
    · exact hleaf 2
    · exact hleaf 3
    all_goals
      simp (config := {decide := true}) only [forestLaw, nodeHeight, ite_true, ite_false]
        at hs ⊢
      exact nodeLaw_bind_kingmanLaw _ _ hs hss
  | balanced x₀ y₀ la lb lc ld =>
    simp only [clusters, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hleaf 0
    · exact hleaf 1
    · exact hleaf 2
    · exact hleaf 3
    all_goals
      simp (config := {decide := true}) only [forestLaw, nodeHeight, ite_true, ite_false]
        at hs ⊢
      exact nodeLaw_bind_kingmanLaw _ _ hs hss

end QuartetSpeciesTree

/-! ### Deprecated aliases of declarations of `Phylogenetics` -/

@[deprecated (since := "2026-12-14")] protected alias validForest_decodeForest :=
  Phylogenetics.validForest_decodeForest
@[deprecated (since := "2026-12-14")] protected alias realizable_normForest :=
  Phylogenetics.realizable_normForest
@[deprecated (since := "2026-12-14")] protected alias kingmanLaw_normForest :=
  Phylogenetics.kingmanLaw_normForest
@[deprecated (since := "2026-12-14")] protected alias kingmanLaw_bind_kingmanLaw :=
  Phylogenetics.kingmanLaw_bind_kingmanLaw
@[deprecated (since := "2026-12-14")] protected alias measurable_forestObs_union :=
  Phylogenetics.measurable_forestObs_union
@[deprecated (since := "2026-12-14")] protected alias pi_map_forestObs_restrictForest_popRun :=
  Phylogenetics.pi_map_forestObs_restrictLineages_popRun
@[deprecated (since := "2026-12-14")] protected alias shiftTop_zero := Phylogenetics.shiftTop_zero
@[deprecated (since := "2026-12-14")] protected alias pi_map_forestObs_popRun :=
  Phylogenetics.pi_map_forestObs_popRun
@[deprecated (since := "2026-12-14")] protected alias pi_map_union := Phylogenetics.pi_map_union

end Wastral
