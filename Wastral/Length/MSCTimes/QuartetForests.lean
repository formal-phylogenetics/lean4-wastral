module

public import Wastral.Length.MSCTimes.Lineages

/-!
# The forests of the lineages of the quartet under the coalescent on a quartet species tree

`QuartetSpeciesTree.forestLaw S D s`: the law of the forest of the lineages of the taxa `D` of
the quartet species tree `S` at the top `s` of the population above the node of `D`, under the
multispecies coalescent on `S`. For a leaf it is its lineage; for an internal node, the forests
of its two children, independent, enter its population at its height and run Kingman's
coalescent (`nodeLaw`).

* `forestLaw_node`: the forest of a node from the forests of its children.
* `forestLaw_bind_kingmanLaw`: running the coalescent further up from the top `s` of a branch is
  the forest at a higher top.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped ENNReal

namespace Wastral

/-! ### The coalescent on any forest -/

/-- The forest of the lineages that `decodeForest` builds on the observation `o`. -/
def normForest (o : ForestObs (Fin 4)) : ForestObs (Fin 4) := forestObs (decodeForest o)

/-- `decodeForest` builds a forest with distinct taxa. -/
theorem validForest_decodeForest {Y : Type*} [DecidableEq Y] (o : ForestObs Y) :
    ValidForest (decodeForest o) := by
  rw [validForest_iff]
  have hmap : (decodeForest o).map TimedTree.tree = shapeTrees o.1 := by
    simp [decodeForest, List.map_map, Function.comp_def]
  rw [hmap]
  unfold shapeTrees
  split_ifs with h
  · exact h.choose_spec.1
  · exact List.nodup_nil

/-- The forest of a decoded observation is realizable. -/
theorem realizable_normForest (o : ForestObs (Fin 4)) : Realizable (normForest o) :=
  ⟨_, validForest_decodeForest o, rfl⟩

/-- `kingmanLaw` is the same on an observation and on the forest decoded from it. -/
theorem kingmanLaw_normForest (t : ℝ) (top : WithTop ℝ) (o : ForestObs (Fin 4)) :
    kingmanLaw t top (normForest o) = kingmanLaw t top o := by
  rw [normForest, kingmanLaw_forestObs (validForest_decodeForest o)]
  rfl

/-- **Two populations one above the other**, as an identity of measures on any forest. -/
theorem kingmanLaw_bind_kingmanLaw (o : ForestObs (Fin 4)) {a b : ℝ} (hab : a ≤ b)
    {c' : WithTop ℝ} (hbc : (b : WithTop ℝ) ≤ c') :
    (kingmanLaw a b o).bind (kingmanLaw b c') = kingmanLaw a c' o := by
  ext B hB
  rw [Measure.bind_apply hB (measurable_kingmanLaw _ _).aemeasurable,
    ← kingmanLaw_normForest a b o, ← kingmanLaw_normForest a c' o]
  exact lintegral_kingmanLaw_kingmanLaw _ (realizable_normForest o) rfl a b c' hab hbc hB

/-! ### Forests of leaves, and nodes -/

/-- The forest of the single lineage of the taxon `i`, sampled at height `h`. -/
def leafObs (i : Fin 4) (h : ℝ) : ForestObs (Fin 4) := forestObs [TimedTree.leaf i h]

/-- The coalescent leaves a single lineage unchanged. -/
theorem kingmanLaw_leafObs (t : ℝ) (top : WithTop ℝ) (i : Fin 4) (h : ℝ) :
    kingmanLaw t top (leafObs i h) = Measure.dirac (leafObs i h) := by
  refine kingmanLaw_of_card_le_one ⟨[TimedTree.leaf i h], ?_, rfl⟩ ?_ t top
  · simp [ValidForest, lineageTaxa, TimedTree.leaf, GeneTree.leaves]
  · simp [forestObs]

/-- The union of two forests is measurable. -/
theorem measurable_forestObs_union :
    Measurable fun p : ForestObs (Fin 4) × ForestObs (Fin 4) => p.1.union p.2 := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_countable fun q : (Finset (Finset (Fin 4)) × Finset (Finset (Fin 4))) ×
      (Finset (Finset (Fin 4)) × Finset (Finset (Fin 4))) =>
        (q.1.1 ∪ q.2.1, q.1.2 ∪ q.2.2)).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · exact (measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)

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

/-! ### Populations read from independent sources -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **A population fed by the other populations**: under independent sources for the populations
indexed by `ι`, when the lineages entering the population `P` do not depend on its sources, the
marked forest leaving it is the marked forest entering it followed by `kingmanLaw`. -/
theorem pi_map_forestObs_restrictForest_popRun {X : Type*} [DecidableEq X] [Fintype X]
    [Nonempty X] (P : ι) {Lin : (ι → PopSources N) → List (TimedTree X)} (hLin : GoodForest Lin)
    (hLW : ∀ η d, Lin (Function.update η P d) = Lin η) (hvalid : ∀ η, ValidForest (Lin η))
    (hlen : ∀ η, (Lin η).length ≤ N + 1) {g : X → Option (Fin 4)}
    (hg : ∀ x x' y, g x = some y → g x' = some y → x = x') (c : ℝ) (top : WithTop ℝ) (t : ℝ) :
    (Measure.pi fun _ : ι => popLaw N).map
        (fun η => forestObs (restrictForest g c (popRun top t (Lin η) (η P)))) =
      ((Measure.pi fun _ : ι => popLaw N).map fun η => forestObs (restrictForest g c (Lin η))).bind
        (kingmanLaw (t - c) (shiftTop top c)) :=
  map_forestObs_restrictForest_popRun (measurable_pi_apply P) measurable_update_left
    (indepFun_eval_update P fun _ => (0, 0)) (measurePreserving_eval _ P).map_eq hLin
    (fun η => hLW η _) hvalid hlen hg c top t

/-- Measuring heights from `0` keeps the top. -/
theorem shiftTop_zero (top : WithTop ℝ) : shiftTop top 0 = top := by
  cases top <;> simp [shiftTop]

/-- `pi_map_forestObs_restrictForest_popRun` with every taxon of the quartet marked. -/
theorem pi_map_forestObs_popRun (P : ι) {Lin : (ι → PopSources N) → List (TimedTree (Fin 4))}
    (hLin : GoodForest Lin) (hLW : ∀ η d, Lin (Function.update η P d) = Lin η)
    (hvalid : ∀ η, ValidForest (Lin η)) (hlen : ∀ η, (Lin η).length ≤ N + 1) (top : WithTop ℝ)
    (t : ℝ) :
    (Measure.pi fun _ : ι => popLaw N).map (fun η => forestObs (popRun top t (Lin η) (η P))) =
      ((Measure.pi fun _ : ι => popLaw N).map fun η => forestObs (Lin η)).bind
        (kingmanLaw t top) := by
  have h := pi_map_forestObs_restrictForest_popRun P hLin hLW hvalid hlen
    (g := (some : Fin 4 → Option (Fin 4))) (fun x x' y hx hx' => by simp_all) 0 top t
  simp only [(forestObs_restrictForest_some _).1, sub_zero, shiftTop_zero] at h
  exact h

/-- **Independent forests**: the union of two forests that depend on disjoint sets of
populations has the law of the union of independent forests. -/
theorem pi_map_union {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {ν : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (ν i)] {F₁ F₂ : (∀ i, α i) → ForestObs (Fin 4)}
    (h₁ : Measurable F₁) (h₂ : Measurable F₂) {S T : Finset ι} (hST : Disjoint S T)
    (hS : ∀ x y, (∀ i ∈ S, x i = y i) → F₁ x = F₁ y)
    (hT : ∀ x y, (∀ i ∈ T, x i = y i) → F₂ x = F₂ y) :
    (Measure.pi ν).map (fun x => (F₁ x).union (F₂ x)) =
      (((Measure.pi ν).map F₁).prod ((Measure.pi ν).map F₂)).map fun p => p.1.union p.2 := by
  have hind := indepFun_of_dependsOn (ν := ν) h₁ h₂ hST hS hT
  rw [← (indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).1 hind,
    Measure.map_map measurable_forestObs_union (h₁.prodMk h₂)]
  rfl

end Pi

end Wastral
