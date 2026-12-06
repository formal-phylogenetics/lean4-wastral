module

public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.MSCTimes.Population

/-!
# Forests of lineages and their restriction to the marked taxa

The lineages present in a population form a forest of timed trees. What the laws of the
coalescent see of a forest is `forestObs L`: the taxa sets of its trees (its roots), its
clusters, and the height of each cluster. It does not depend on the order of the trees
(`forestObs_perm`); after a coalescence it is `ForestObs.merge` (`forestObs_append_join`).

The taxa labelled by a partial relabelling `g` are *marked*. `restrictLineage g c T` is the timed
tree that the lineage `T` induces on its marked taxa, heights measured from `c`, and
`restrictForest g c L` the forest of the marked lineages of `L`. A coalescence of two marked
lineages is a coalescence of their restrictions; a coalescence involving an unmarked lineage leaves
the restricted forest unchanged (`forestObs_restrictForest_mergeLineages`). Averaged over the
`C(i, 2)` pairs of `i` lineages of which `j` are marked, the coalescing pair is a uniform pair of
the `j` marked lineages with probability `C(j, 2) / C(i, 2)`
(`sum_forestObs_restrictForest_mergeLineages`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped ENNReal

namespace Wastral

section Forest

variable {Y : Type*} [DecidableEq Y]

/-- What the laws of the coalescent see of a forest of timed trees: the taxa sets of its trees,
its clusters, and the height of each cluster (`0` on the other sets). -/
abbrev ForestObs (Y : Type*) : Type _ :=
  (Finset (Finset Y) × Finset (Finset Y)) × (Finset Y → ℝ)

/-- The taxa sets of the trees of the forest `L`, its clusters, and the heights of its clusters
(summed over the trees, of which at most one has a given cluster when their taxa are
distinct). -/
def forestObs (L : List (TimedTree Y)) : ForestObs Y :=
  (((L.map fun T => T.tree.leafSet).toFinset, (L.map fun T => T.tree.clusters).toFinset.sup id),
    fun C => (L.map fun T => if C ∈ T.tree.clusters then T.height C else 0).sum)

/-- The union of two forests. -/
def ForestObs.union (o o' : ForestObs Y) : ForestObs Y :=
  ((o.1.1 ∪ o'.1.1, o.1.2 ∪ o'.1.2), o.2 + o'.2)

/-- The forest after its trees with the taxa sets of `P` coalesce at height `t`. -/
def ForestObs.merge (o : ForestObs Y) (P : Finset (Finset Y)) (t : ℝ) : ForestObs Y :=
  ((insert (P.sup id) (o.1.1 \ P), insert (P.sup id) o.1.2), Function.update o.2 (P.sup id) t)

/-- The union of forests is commutative. -/
theorem ForestObs.union_comm (o o' : ForestObs Y) : o.union o' = o'.union o := by
  simp only [ForestObs.union, Finset.union_comm, add_comm]

/-- The union of forests is associative. -/
theorem ForestObs.union_assoc (o o' o'' : ForestObs Y) :
    (o.union o').union o'' = o.union (o'.union o'') := by
  simp only [ForestObs.union, Finset.union_assoc, add_assoc]

/-- The empty forest. -/
theorem forestObs_nil : forestObs ([] : List (TimedTree Y)) = ((∅, ∅), 0) := by
  simp only [forestObs, List.map_nil, List.toFinset_nil, Finset.sup_empty, List.sum_nil]
  rfl

/-- The forest of a concatenation is the union of the forests. -/
theorem forestObs_append (L L' : List (TimedTree Y)) :
    forestObs (L ++ L') = (forestObs L).union (forestObs L') := by
  simp only [forestObs, ForestObs.union, List.map_append, List.toFinset_append, Finset.sup_union,
    List.sum_append]
  rfl

/-- The forest does not depend on the order of its trees. -/
theorem forestObs_perm {L L' : List (TimedTree Y)} (h : L.Perm L') :
    forestObs L = forestObs L' := by
  simp only [forestObs, List.toFinset_eq_of_perm _ _ (h.map _), (h.map _).sum_eq]

/-- A forest of lineages with distinct taxa. -/
def ValidForest (L : List (TimedTree Y)) : Prop := (lineageTaxa L).Nodup

omit [DecidableEq Y] in
/-- A permutation of a forest with distinct taxa has distinct taxa. -/
theorem ValidForest.perm {L L' : List (TimedTree Y)} (h : L.Perm L') (hL : ValidForest L) :
    ValidForest L' :=
  (h.flatMap_right _).nodup_iff.1 hL

omit [DecidableEq Y] in
/-- A tree followed by a forest has distinct taxa when each has and they share no taxon. -/
theorem validForest_cons {T : TimedTree Y} {L : List (TimedTree Y)} :
    ValidForest (T :: L) ↔ T.tree.leaves.Nodup ∧ ValidForest L ∧
      ∀ x ∈ T.tree.leaves, x ∉ lineageTaxa L := by
  simp only [ValidForest, lineageTaxa, List.flatMap_cons, List.nodup_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx hx' => h3 x hx x hx' rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx y hy hxy => h3 x hx (hxy ▸ hy)⟩

omit [DecidableEq Y] in
/-- The two parts of a concatenated forest with distinct taxa have distinct taxa. -/
theorem ValidForest.append {L L' : List (TimedTree Y)} (h : ValidForest (L ++ L')) :
    ValidForest L ∧ ValidForest L' := by
  simp only [ValidForest, lineageTaxa, List.flatMap_append, List.nodup_append] at h
  exact ⟨h.1, h.2.1⟩

/-- In a forest with distinct taxa, a tree shares no taxon with the other trees. -/
theorem disjoint_leafSet_of_validForest_cons {T : TimedTree Y} {L : List (TimedTree Y)}
    (h : ValidForest (T :: L)) {T' : TimedTree Y} (hT' : T' ∈ L) :
    Disjoint T.tree.leafSet T'.tree.leafSet := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [GeneTree.mem_leafSet] at hx hx'
  exact (validForest_cons.1 h).2.2 x hx (List.mem_flatMap.2 ⟨T', hT', hx'⟩)

/-- The forest of a single tree. -/
theorem forestObs_singleton (T : TimedTree Y) :
    forestObs [T] = (({T.tree.leafSet}, T.tree.clusters),
      fun C => if C ∈ T.tree.clusters then T.height C else 0) := by
  simp [forestObs]

/-- **A coalescence in a forest**: the trees `u` and `v` coalescing at height `t`. -/
theorem forestObs_append_join {u v : TimedTree Y} {rest : List (TimedTree Y)}
    (h : ValidForest (u :: v :: rest)) (t : ℝ) :
    forestObs (rest ++ [u.join v t]) =
      (forestObs (u :: v :: rest)).merge {u.tree.leafSet, v.tree.leafSet} t := by
  have hu := validForest_cons.1 h
  have hv := validForest_cons.1 hu.2.1
  have huv : Disjoint u.tree.leafSet v.tree.leafSet :=
    disjoint_leafSet_of_validForest_cons h List.mem_cons_self
  have hur : ∀ T ∈ rest, Disjoint u.tree.leafSet T.tree.leafSet := fun T hT =>
    disjoint_leafSet_of_validForest_cons h (List.mem_cons_of_mem _ hT)
  have hvr : ∀ T ∈ rest, Disjoint v.tree.leafSet T.tree.leafSet := fun T hT =>
    disjoint_leafSet_of_validForest_cons hu.2.1 hT
  have hune := TimedTree.leafSet_nonempty u.tree
  have hvne := TimedTree.leafSet_nonempty v.tree
  have hsup : ({u.tree.leafSet, v.tree.leafSet} : Finset (Finset Y)).sup id =
      u.tree.leafSet ∪ v.tree.leafSet := by
    rw [Finset.sup_insert, Finset.sup_singleton]
    rfl
  -- the union of the two taxa sets is a cluster of no other tree
  have hUr : ∀ T ∈ rest, u.tree.leafSet ∪ v.tree.leafSet ∉ T.tree.clusters := by
    intro T hT hU
    obtain ⟨x, hx⟩ := hune
    exact Finset.disjoint_left.1 (hur T hT) hx
      (GeneTree.subset_leafSet_of_mem_clusters hU (Finset.mem_union_left _ hx))
  have hur' : ∀ T ∈ rest, T.tree.leafSet ≠ u.tree.leafSet := by
    intro T hT e
    obtain ⟨x, hx⟩ := hune
    exact Finset.disjoint_left.1 (hur T hT) hx (e ▸ hx)
  have hvr' : ∀ T ∈ rest, T.tree.leafSet ≠ v.tree.leafSet := by
    intro T hT e
    obtain ⟨x, hx⟩ := hvne
    exact Finset.disjoint_left.1 (hvr T hT) hx (e ▸ hx)
  have huv' : u.tree.leafSet ≠ v.tree.leafSet := by
    intro e
    obtain ⟨x, hx⟩ := hune
    exact Finset.disjoint_left.1 huv hx (e ▸ hx)
  unfold forestObs ForestObs.merge
  rw [hsup]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext C
    simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, TimedTree.leafSet_join,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_sdiff,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro (⟨T, hT, rfl⟩ | h)
      · exact Or.inr ⟨Or.inr (Or.inr ⟨T, hT, rfl⟩), fun h' => by
          rcases h' with h' | h'
          · exact hur' T hT h'
          · exact hvr' T hT h'⟩
      · exact Or.inl h
    · rintro (h | ⟨(h | h | ⟨T, hT, rfl⟩), h'⟩)
      · exact Or.inr h
      · exact absurd (Or.inl h) h'
      · exact absurd (Or.inr h) h'
      · exact Or.inl ⟨T, hT, rfl⟩
  · ext C
    simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sup_union, Finset.sup_insert,
      Finset.sup_singleton, id, TimedTree.clusters_join, Finset.mem_union, Finset.mem_insert]
    tauto
  · funext E
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero]
    by_cases hE : E = u.tree.leafSet ∪ v.tree.leafSet
    · subst hE
      rw [Function.update_self,
        ite_eq_left (by rw [TimedTree.clusters_join]; exact mem_insert_self _ _),
        TimedTree.height_join_union]
      have : (rest.map fun T => if u.tree.leafSet ∪ v.tree.leafSet ∈ T.tree.clusters then
          T.height (u.tree.leafSet ∪ v.tree.leafSet) else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
        rw [ite_eq_right (hUr T hT)]
      rw [this, zero_add]
    · rw [Function.update_of_ne hE]
      by_cases hEu : E ∈ u.tree.clusters
      · have hEv : E ∉ v.tree.clusters := TimedTree.notMem_clusters_right_of_mem_left huv hEu
        rw [ite_eq_left (by
            rw [TimedTree.clusters_join]; exact mem_insert_of_mem (mem_union_left _ hEu)),
          TimedTree.height_join_of_mem_left _ huv hEu, ite_eq_left hEu, ite_eq_right hEv]
        ring
      · by_cases hEv : E ∈ v.tree.clusters
        · rw [ite_eq_left (by
            rw [TimedTree.clusters_join]; exact mem_insert_of_mem (mem_union_right _ hEv)),
            TimedTree.height_join_of_mem_right _ huv hEv, ite_eq_right hEu, ite_eq_left hEv]
          ring
        · rw [ite_eq_right (by rw [TimedTree.clusters_join]; simp [hE, hEu, hEv]), ite_eq_right hEu,
            ite_eq_right hEv]
          ring

end Forest

section Restrict

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Two optional lineages joined at height `t`: their join when both exist, the one that exists
otherwise. -/
def joinOpt : Option (TimedTree Y) → Option (TimedTree Y) → ℝ → Option (TimedTree Y)
  | some a, some b, t => some (a.join b t)
  | some a, none, _ => some a
  | none, b, _ => b

namespace TimedTree

/-- The timed tree induced by a node: the join of the trees induced by its children. -/
theorem induceAux_node (g : X → Option Y) (h : Finset X → ℝ) (l r : GeneTree X) :
    induceAux g h (.node l r) =
      joinOpt (induceAux g h l) (induceAux g h r) (h (l.leafSet ∪ r.leafSet)) := by
  simp only [induceAux]
  cases induceAux g h l <;> cases induceAux g h r <;> rfl

/-- The induced timed tree reads the heights only at the clusters. -/
theorem induceAux_congr (g : X → Option Y) {h h' : Finset X → ℝ} :
    ∀ t : GeneTree X, (∀ C ∈ t.clusters, h C = h' C) → induceAux g h t = induceAux g h' t
  | .leaf x, hh => by
    simp only [induceAux]
    rw [hh {x} (by simp [GeneTree.clusters])]
  | .node l r, hh => by
    rw [induceAux_node, induceAux_node,
      induceAux_congr g l fun C hC => hh C (by simp [GeneTree.clusters, hC]),
      induceAux_congr g r fun C hC => hh C (by simp [GeneTree.clusters, hC]),
      hh _ (by simp [GeneTree.clusters])]

/-- Lowering the heights of a join. -/
theorem lower_join (u v : TimedTree X) (t c : ℝ) :
    (u.join v t).lower c = (u.lower c).join (v.lower c) (t - c) := by
  simp only [lower, join]
  congr 1
  funext C
  by_cases h1 : C = u.tree.leafSet ∪ v.tree.leafSet <;>
    by_cases h2 : C ∈ u.tree.clusters <;> simp [h1, h2]

/-- The timed tree induced by a join of lineages with disjoint taxa. -/
theorem induce_join {u v : TimedTree X} (hd : Disjoint u.tree.leafSet v.tree.leafSet)
    (g : X → Option Y) (t : ℝ) :
    (u.join v t).induce g = joinOpt (u.induce g) (v.induce g) t := by
  unfold induce
  rw [tree_join, induceAux_node, height_join_union t,
    induceAux_congr g u.tree (h' := u.height) fun C hC => height_join_of_mem_left t hd hC,
    induceAux_congr g v.tree (h' := v.height) fun C hC => height_join_of_mem_right t hd hC]

/-- The taxa of an induced timed tree are the labels of the labelled taxa. -/
theorem leaves_induceAux (g : X → Option Y) (h : Finset X → ℝ) :
    ∀ t : GeneTree X,
      ((induceAux g h t).elim [] fun T => T.tree.leaves) = t.leaves.filterMap g
  | .leaf x => by
    simp only [induceAux, GeneTree.leaves, List.filterMap_cons, List.filterMap_nil]
    cases g x <;> rfl
  | .node l r => by
    have hl := leaves_induceAux g h l
    have hr := leaves_induceAux g h r
    rw [induceAux_node, GeneTree.leaves, List.filterMap_append, ← hl, ← hr]
    rcases induceAux g h l with _ | a <;> rcases induceAux g h r with _ | b <;>
      simp [joinOpt, TimedTree.join, GeneTree.leaves]

end TimedTree

/-- The lineage that `T` gives on the taxa labelled by `g`, relabelled, with its heights measured
from `c` (`none` when `T` has no labelled taxon). -/
def restrictLineage (g : X → Option Y) (c : ℝ) (T : TimedTree X) : Option (TimedTree Y) :=
  (T.lower c).induce g

/-- The forest of the lineages of `L` restricted to the taxa labelled by `g`. -/
def restrictForest (g : X → Option Y) (c : ℝ) (L : List (TimedTree X)) : List (TimedTree Y) :=
  L.filterMap (restrictLineage g c)

/-- The restriction of a join of lineages with disjoint taxa. -/
theorem restrictLineage_join {u v : TimedTree X} (hd : Disjoint u.tree.leafSet v.tree.leafSet)
    (g : X → Option Y) (c t : ℝ) :
    restrictLineage g c (u.join v t) =
      joinOpt (restrictLineage g c u) (restrictLineage g c v) (t - c) := by
  unfold restrictLineage
  rw [TimedTree.lower_join, TimedTree.induce_join (u := u.lower c) (v := v.lower c) hd]

/-- The taxa of a restricted lineage. -/
theorem leaves_restrictLineage (g : X → Option Y) (c : ℝ) (T : TimedTree X) :
    ((restrictLineage g c T).elim [] fun T' => T'.tree.leaves) = T.tree.leaves.filterMap g :=
  TimedTree.leaves_induceAux g _ T.tree

/-- The taxa of a restricted forest. -/
theorem lineageTaxa_restrictForest (g : X → Option Y) (c : ℝ) (L : List (TimedTree X)) :
    lineageTaxa (restrictForest g c L) = (lineageTaxa L).filterMap g := by
  induction L with
  | nil => rfl
  | cons T L ih =>
    have hT := leaves_restrictLineage g c T
    simp only [restrictForest, lineageTaxa, List.filterMap_cons, List.flatMap_cons,
      List.filterMap_append] at ih hT ⊢
    rw [← ih, ← hT]
    cases restrictLineage g c T <;> simp

/-- The restriction of a forest with distinct taxa to taxa labelled injectively has distinct
taxa. -/
theorem ValidForest.restrictForest {g : X → Option Y}
    (hg : ∀ x x' y, g x = some y → g x' = some y → x = x') (c : ℝ) {L : List (TimedTree X)}
    (hL : ValidForest L) : ValidForest (restrictForest g c L) := by
  unfold ValidForest
  rw [lineageTaxa_restrictForest]
  exact List.Nodup.filterMap (fun x x' y hx hx' => hg x x' y hx hx') hL

/-- The restriction of a forest after a coalescence of two marked lineages is the restricted
forest after the coalescence of their restrictions. -/
theorem forestObs_restrictForest_mergeLineages_of_some {g : X → Option Y}
    (hg : ∀ x x' y, g x = some y → g x' = some y → x = x') (c : ℝ) {L : List (TimedTree X)}
    (hL : ValidForest L) {a b : ℕ} (hab : a < b) (hb : b < L.length) (t : ℝ)
    {a' b' : TimedTree Y} (ha' : restrictLineage g c L[a] = some a')
    (hb' : restrictLineage g c L[b] = some b') :
    forestObs (restrictForest g c (mergeLineages L a b t)) =
      (forestObs (restrictForest g c L)).merge {a'.tree.leafSet, b'.tree.leafSet} (t - c) := by
  have hperm := perm_eraseIdx_eraseIdx hab hb
  have hv := hL.perm hperm
  have hd : Disjoint L[a].tree.leafSet L[b].tree.leafSet :=
    (disjoint_leafSet_of_validForest_cons hv List.mem_cons_self).symm
  have hR := (hv.restrictForest hg c)
  simp only [restrictForest, List.filterMap_cons, hb', ha'] at hR
  have hR' : ValidForest (a' :: b' :: restrictForest g c ((L.eraseIdx b).eraseIdx a)) :=
    hR.perm (List.Perm.swap _ _ _)
  rw [mergeLineages_eq hab hb, restrictForest, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, restrictLineage_join hd, ha', hb']
  simp only [joinOpt]
  rw [← restrictForest, forestObs_append_join hR']
  congr 1
  refine forestObs_perm ?_
  refine ((hperm.filterMap (restrictLineage g c)).trans ?_).symm
  simp only [List.filterMap_cons, hb', ha']
  exact List.Perm.swap _ _ _

/-- The restriction of a forest after a coalescence involving an unmarked lineage is the
restricted forest. -/
theorem forestObs_restrictForest_mergeLineages_of_none {g : X → Option Y} (c : ℝ)
    {L : List (TimedTree X)} (hL : ValidForest L) {a b : ℕ} (hab : a < b) (hb : b < L.length)
    (t : ℝ) (h : restrictLineage g c L[a] = none ∨ restrictLineage g c L[b] = none) :
    forestObs (restrictForest g c (mergeLineages L a b t)) =
      forestObs (restrictForest g c L) := by
  have hperm := perm_eraseIdx_eraseIdx hab hb
  have hv := hL.perm hperm
  have hd : Disjoint L[a].tree.leafSet L[b].tree.leafSet :=
    (disjoint_leafSet_of_validForest_cons hv List.mem_cons_self).symm
  rw [mergeLineages_eq hab hb, restrictForest, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, restrictLineage_join hd]
  refine forestObs_perm ?_
  refine List.Perm.trans ?_ (hperm.filterMap (restrictLineage g c)).symm
  simp only [List.filterMap_cons]
  rcases h with h | h
  · rw [h]
    rcases hb' : restrictLineage g c L[b] with _ | b'
    · simp [joinOpt]
    · simp only [joinOpt]
      exact List.perm_append_comm
  · rw [h]
    rcases ha' : restrictLineage g c L[a] with _ | a'
    · simp [joinOpt]
    · simp only [joinOpt]
      exact List.perm_append_comm

end Restrict

section PairSum

/-- The pairs of positions among `n + 1` lineages: those among the first `n`, then those with the
last one. -/
theorem lineagePairs_succ (n : ℕ) :
    lineagePairs (n + 1) = lineagePairs n ++ (List.range n).map fun i => (i, n) := by
  simp [lineagePairs, List.range_succ, List.flatMap_append]

/-- There are `C(n, 2)` pairs of positions among `n` lineages. -/
theorem length_lineagePairs (n : ℕ) : (lineagePairs n).length = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lineagePairs_succ, List.length_append, ih, List.length_map, List.length_range,
      Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

/-- The pairs among the first `n` of `n + 1` lineages come first. -/
theorem pairAt_succ_of_lt {n q : ℕ} (hq : q < n.choose 2) : pairAt (n + 1) q = pairAt n q := by
  unfold pairAt
  rw [lineagePairs_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_lineagePairs]; exact hq)]

/-- The pairs with the last of `n + 1` lineages come last. -/
theorem pairAt_succ_add {n r : ℕ} (hr : r < n) : pairAt (n + 1) (n.choose 2 + r) = (r, n) := by
  unfold pairAt
  rw [lineagePairs_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_lineagePairs]; omega), length_lineagePairs,
    Nat.add_sub_cancel_left]
  simp [hr]

/-- For `q < C(n, 2)`, `pairAt n q` is a pair of positions `i < j < n`. -/
theorem pairAt_lt {n q : ℕ} (hq : q < n.choose 2) :
    (pairAt n q).1 < (pairAt n q).2 ∧ (pairAt n q).2 < n := by
  refine mem_lineagePairs ?_
  unfold pairAt
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_lineagePairs]; exact hq), Option.getD_some]
  exact List.getElem_mem _

/-- A sum over the indices of the pairs of positions among `n` lineages is a sum over the
two-element sets of positions. -/
theorem sum_range_choose_pairAt {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Finset ℕ → M) :
    ∑ q ∈ range (n.choose 2), f {(pairAt n q).1, (pairAt n q).2} =
      ∑ P ∈ (range n).powersetCard 2, f P := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.powersetCard_eq_empty.2 (by simp)]
    simp
  | succ n ih =>
    have hdisj : Disjoint ((range n).powersetCard 2)
        (((range n).powersetCard 1).image (insert n)) := by
      rw [Finset.disjoint_left]
      intro P hP hP'
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hP'
      exact Finset.notMem_range_self ((Finset.mem_powersetCard.1 hP).1 (Finset.mem_insert_self _ _))
    have hinj : Set.InjOn (insert n : Finset ℕ → Finset ℕ) ↑((range n).powersetCard 1) := by
      intro P hP Q hQ e
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hP hQ
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hP.2
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hQ.2
      have ha : a ≠ n := fun h => Finset.notMem_range_self (h ▸ hP.1 (Finset.mem_singleton_self a))
      have : a ∈ insert n ({b} : Finset ℕ) :=
        e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
      simp only [Finset.mem_insert, Finset.mem_singleton, ha, false_or] at this
      rw [this]
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm, Finset.sum_range_add,
      Finset.range_add_one, Finset.powersetCard_succ_insert Finset.notMem_range_self,
      Finset.sum_union hdisj, Finset.sum_image hinj, Finset.powersetCard_one, Finset.sum_map, ← ih]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [pairAt_succ_of_lt (Finset.mem_range.1 hq)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [pairAt_succ_add (Finset.mem_range.1 hr)]
      simp [Finset.pair_comm]

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
/-- In a forest with distinct taxa, the lineages at two distinct positions have disjoint taxa. -/
theorem ValidForest.disjoint_getElem {L : List (TimedTree X)} (hL : ValidForest L) {a b : ℕ}
    (hab : a ≠ b) (ha : a < L.length) (hb : b < L.length) :
    L[a].tree.leaves.Disjoint L[b].tree.leaves := by
  have hp := (List.nodup_flatMap.1 hL).2
  rcases lt_or_gt_of_ne hab with h | h
  · exact List.pairwise_iff_getElem.1 hp a b ha hb h
  · exact (List.pairwise_iff_getElem.1 hp b a hb ha h).symm

/-- In a forest with distinct taxa, the taxa sets of the trees are distinct. -/
theorem ValidForest.nodup_map_leafSet {L : List (TimedTree Y)} (hL : ValidForest L) :
    (L.map fun T => T.tree.leafSet).Nodup := by
  have hp := (List.nodup_flatMap.1 hL).2
  refine List.Pairwise.map _ (fun T T' hTT' e => ?_) hp
  obtain ⟨x, hx⟩ := TimedTree.leafSet_nonempty T.tree
  have hx' : x ∈ T'.tree.leafSet := e ▸ hx
  exact hTT' (GeneTree.mem_leafSet.1 hx) (GeneTree.mem_leafSet.1 hx')

/-- **The coalescing pair, seen on the marked lineages**: a sum over the `C(i, 2)` pairs of the
`i` lineages of `L` of a function of the restricted forest after their coalescence is the sum over
the pairs of marked lineages, of the restricted forest after the coalescence of their restrictions,
plus `C(i, 2) - C(j, 2)` times the restricted forest, `j` the number of marked lineages. -/
theorem sum_forestObs_restrictForest_mergeLineages {g : X → Option Y}
    (hg : ∀ x x' y, g x = some y → g x' = some y → x = x') (c : ℝ) {L : List (TimedTree X)}
    (hL : ValidForest L) (t : ℝ) {M : Type*} [AddCommMonoid M] (G : ForestObs Y → M) :
    ∑ q ∈ range (L.length.choose 2), G (forestObs (restrictForest g c
        (mergeLineages L (pairAt L.length q).1 (pairAt L.length q).2 t))) =
      ∑ P ∈ (forestObs (restrictForest g c L)).1.1.powersetCard 2,
          G ((forestObs (restrictForest g c L)).merge P (t - c)) +
        (L.length.choose 2 - (restrictForest g c L).length.choose 2) •
          G (forestObs (restrictForest g c L)) := by
  classical
  set i := L.length with hi
  set o := forestObs (restrictForest g c L) with ho
  let rl : ℕ → Option (TimedTree Y) := fun a => L[a]?.bind (restrictLineage g c)
  let root : ℕ → Finset Y := fun a => ((rl a).map fun T => T.tree.leafSet).getD ∅
  let MI : Finset ℕ := (range i).filter fun a => (rl a).isSome
  have hrl : ∀ a (ha : a < i), rl a = restrictLineage g c L[a] := by
    intro a ha
    simp only [rl, List.getElem?_eq_getElem ha, Option.bind_some]
  -- the value on a pair of positions
  let f : Finset ℕ → M := fun P => if P ⊆ MI then G (o.merge (P.image root) (t - c)) else G o
  have hpair : ∀ a b, a < b → b < i →
      G (forestObs (restrictForest g c (mergeLineages L a b t))) = f {a, b} := by
    intro a b hab hb
    simp only [f]
    by_cases hm : (rl a).isSome ∧ (rl b).isSome
    · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 hm.1
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hm.2
      have hsub : ({a, b} : Finset ℕ) ⊆ MI := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [MI, Finset.mem_filter, Finset.mem_range]
        rcases hx with rfl | rfl
        · exact ⟨by omega, hm.1⟩
        · exact ⟨hb, hm.2⟩
      rw [ite_eq_left hsub, forestObs_restrictForest_mergeLineages_of_some hg c hL hab hb t
        ((hrl a (by omega)).symm.trans ha') ((hrl b hb).symm.trans hb')]
      congr 2
      simp [root, Finset.image_insert, ha', hb']
    · have hnone : restrictLineage g c L[a] = none ∨ restrictLineage g c L[b] = none := by
        rw [← hrl a (by omega), ← hrl b hb]
        rw [not_and_or] at hm
        simpa using hm
      have hsub : ¬ ({a, b} : Finset ℕ) ⊆ MI := by
        intro h
        apply hm
        have ha := h (Finset.mem_insert_self a _)
        have hb := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [MI, Finset.mem_filter] at ha hb
        exact ⟨ha.2, hb.2⟩
      rw [ite_eq_right hsub, forestObs_restrictForest_mergeLineages_of_none c hL hab hb t hnone]
  -- the left side as a sum over the two-element sets of positions
  have hL1 : ∑ q ∈ range (i.choose 2), G (forestObs (restrictForest g c
      (mergeLineages L (pairAt i q).1 (pairAt i q).2 t))) =
      ∑ P ∈ (range i).powersetCard 2, f P := by
    rw [← sum_range_choose_pairAt]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h := pairAt_lt (Finset.mem_range.1 hq)
    exact hpair _ _ h.1 h.2
  rw [hL1]
  -- split the two-element sets of positions by whether they are marked
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ⊆ MI)]
  have hfilt : ((range i).powersetCard 2).filter (· ⊆ MI) = MI.powersetCard 2 := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h2⟩, h⟩
      exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨⟨h.trans (Finset.filter_subset _ _), h2⟩, h⟩
  -- the marked lineages and their roots
  have hroot : ∀ a ∈ MI, ∃ T, rl a = some T ∧ root a = T.tree.leafSet := by
    intro a ha
    simp only [MI, Finset.mem_filter] at ha
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 ha.2
    exact ⟨T, hT, by simp [root, hT]⟩
  have himage : MI.image root = o.1.1 := by
    ext C
    simp only [Finset.mem_image, o, forestObs, List.mem_toFinset, List.mem_map, restrictForest,
      List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨T, hT, hr⟩ := hroot a ha
      have ha' : a < i := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      refine ⟨T, ⟨L[a], List.getElem_mem _, (hrl a ha').symm.trans hT⟩, hr.symm⟩
    · rintro ⟨T, ⟨T₀, hT₀, hT⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hT₀
      have hT' : rl a = some T := (hrl a ha).trans hT
      refine ⟨a, ?_, by simp [root, hT']⟩
      simp only [MI, Finset.mem_filter, Finset.mem_range]
      exact ⟨ha, by simp [hT']⟩
  have hinj : Set.InjOn root MI := by
    intro a ha b hb e
    by_contra hab
    obtain ⟨A, hA, hrA⟩ := hroot a ha
    obtain ⟨B, hB, hrB⟩ := hroot b hb
    have ha' : a < i := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hb' : b < i := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    have hdisj := hL.disjoint_getElem hab ha' hb'
    obtain ⟨y, hy⟩ := TimedTree.leafSet_nonempty A.tree
    have hyB : y ∈ B.tree.leafSet := by rw [← hrB, ← e, hrA]; exact hy
    have hlA := leaves_restrictLineage g c L[a]
    have hlB := leaves_restrictLineage g c L[b]
    rw [← hrl a ha', hA] at hlA
    rw [← hrl b hb', hB] at hlB
    simp only [Option.elim_some] at hlA hlB
    have hyA' := GeneTree.mem_leafSet.1 hy
    have hyB' := GeneTree.mem_leafSet.1 hyB
    rw [hlA, List.mem_filterMap] at hyA'
    rw [hlB, List.mem_filterMap] at hyB'
    obtain ⟨x, hx, hgx⟩ := hyA'
    obtain ⟨x', hx', hgx'⟩ := hyB'
    have := hg x x' y hgx hgx'
    subst this
    exact hdisj hx hx'
  have hcard : MI.card = (restrictForest g c L).length := by
    rw [← Finset.card_image_of_injOn hinj, himage, ho, forestObs,
      List.toFinset_card_of_nodup ((hL.restrictForest hg c).nodup_map_leafSet), List.length_map]
  rw [hfilt]
  congr 1
  · -- the marked pairs: the pairs of roots
    refine Finset.sum_nbij' (fun P => P.image root) (fun Q => MI.filter fun a => root a ∈ Q)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [Finset.mem_powersetCard] at hP ⊢
      refine ⟨?_, ?_⟩
      · rw [← himage]
        exact Finset.image_subset_image hP.1
      · rw [Finset.card_image_of_injOn (hinj.mono hP.1), hP.2]
    · intro Q hQ
      rw [Finset.mem_powersetCard] at hQ ⊢
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [← hQ.2, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1
      ext C
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨-, h⟩, rfl⟩
        exact h
      · intro hC
        have : C ∈ MI.image root := himage ▸ hQ.1 hC
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
        exact ⟨a, ⟨ha, hC⟩, rfl⟩
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      ext a
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨ha, b, hb, e⟩
        rwa [← hinj ha (hP.1 hb) e.symm] at hb
      · intro ha
        exact ⟨hP.1 ha, a, ha, rfl⟩
    · intro Q hQ
      rw [Finset.mem_powersetCard] at hQ
      ext C
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨-, h⟩, rfl⟩
        exact h
      · intro hC
        have : C ∈ MI.image root := himage ▸ hQ.1 hC
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
        exact ⟨a, ⟨ha, hC⟩, rfl⟩
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      simp only [f, ite_eq_left hP.1]
  · -- the other pairs
    rw [Finset.sum_congr rfl fun P hP => (show f P = G o from by
      simp only [f, ite_eq_right (Finset.mem_filter.1 hP).2]), Finset.sum_const]
    congr 1
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hfilt,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range, hcard]

end PairSum

end Wastral
