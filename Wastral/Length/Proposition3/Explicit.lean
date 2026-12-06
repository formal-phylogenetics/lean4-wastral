module

public import Wastral.Length.Proposition3.Join

/-!
# The coalescent with times on short lists of lineages

Explicit forms of the steps of `coalesceIn` with two, three and four lineages, and the
most recent common ancestors in a tree built by joins.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

section Explicit

variable {X : Type*} [DecidableEq X]

/-- A single lineage does not coalesce. -/
theorem coalesceIn_single (w : ℕ → ℝ) (p : ℕ → ℕ) (T : WithTop ℝ) (k : ℕ) (t : ℝ)
    (u : TimedTree X) : coalesceIn w p T k t [u] = [u] := by
  cases k <;> simp [coalesceIn]

/-- Two lineages coalesce if the waiting time comes before the top of the population. -/
theorem coalesceIn_pair (w : ℕ → ℝ) (p : ℕ → ℕ) (T : WithTop ℝ) (k : ℕ) (t : ℝ)
    (u v : TimedTree X) :
    coalesceIn w p T (k + 1) t [u, v] =
      if ((t + w 2 : ℝ) : WithTop ℝ) < T then [u.join v (t + w 2)] else [u, v] := by
  have hp : (lineagePairs 2).getD (p 2) (0, 1) = (0, 1) := by
    rcases p 2 with _ | _ <;> rfl
  rw [coalesceIn]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, le_refl, true_and, hp]
  split_ifs with h
  · rw [show mergeLineages [u, v] (0, 1).1 (0, 1).2 (t + w 2) = [u.join v (t + w 2)] from rfl,
      coalesceIn_single]
  · rfl

/-- The first step of the coalescent with three lineages. -/
theorem coalesceIn_triple (w : ℕ → ℝ) (p : ℕ → ℕ) (T : WithTop ℝ) (k : ℕ) (t : ℝ)
    (u v x : TimedTree X) :
    coalesceIn w p T (k + 1) t [u, v, x] =
      if ((t + w 3 : ℝ) : WithTop ℝ) < T then
        coalesceIn w p T k (t + w 3) (mergeLineages [u, v, x]
          ((lineagePairs 3).getD (p 3) (0, 1)).1 ((lineagePairs 3).getD (p 3) (0, 1)).2
          (t + w 3))
      else [u, v, x] := by
  rw [coalesceIn]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff,
    true_and]

/-- The first step of the coalescent with four lineages. -/
theorem coalesceIn_quad (w : ℕ → ℝ) (p : ℕ → ℕ) (T : WithTop ℝ) (k : ℕ) (t : ℝ)
    (u v x y : TimedTree X) :
    coalesceIn w p T (k + 1) t [u, v, x, y] =
      if ((t + w 4 : ℝ) : WithTop ℝ) < T then
        coalesceIn w p T k (t + w 4) (mergeLineages [u, v, x, y]
          ((lineagePairs 4).getD (p 4) (0, 1)).1 ((lineagePairs 4).getD (p 4) (0, 1)).2
          (t + w 4))
      else [u, v, x, y] := by
  rw [coalesceIn]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff,
    true_and]

/-- The waiting time with two lineages. -/
theorem Sources.wait_two (ω : Sources) (P : Fin 3) : ω.wait P 2 = ω.clock P 0 := rfl
/-- The waiting time with three lineages. -/
theorem Sources.wait_three (ω : Sources) (P : Fin 3) : ω.wait P 3 = ω.clock P 1 := rfl
/-- The waiting time with four lineages. -/
theorem Sources.wait_four (ω : Sources) (P : Fin 3) : ω.wait P 4 = ω.clock P 2 := rfl
/-- The pair chosen among three lineages. -/
theorem Sources.pick_three (ω : Sources) (P : Fin 3) : ω.pick P 3 = ω.pick3 P := rfl
/-- The pair chosen among four lineages. -/
theorem Sources.pick_four (ω : Sources) (P : Fin 3) : ω.pick P 4 = ω.pick4 P := rfl

/-- The lineages after the pair number `m` of three lineages coalesces. -/
def merge3 (m : Fin 3) (u v x : TimedTree X) (t : ℝ) : List (TimedTree X) :=
  match m with
  | 0 => [x, u.join v t]
  | 1 => [v, u.join x t]
  | 2 => [u, v.join x t]

/-- The pair `0` of three lineages is the first two. -/
@[simp] theorem merge3_zero (u v x : TimedTree X) (t : ℝ) :
    merge3 0 u v x t = [x, u.join v t] := rfl
/-- The pair `1` of three lineages is the first and the third. -/
@[simp] theorem merge3_one (u v x : TimedTree X) (t : ℝ) :
    merge3 1 u v x t = [v, u.join x t] := rfl
/-- The pair `2` of three lineages is the last two. -/
@[simp] theorem merge3_two (u v x : TimedTree X) (t : ℝ) :
    merge3 2 u v x t = [u, v.join x t] := rfl

/-- Merging a pair of three lineages. -/
theorem mergeLineages_three (m : Fin 3) (u v x : TimedTree X) (t : ℝ) :
    mergeLineages [u, v, x] ((lineagePairs 3).getD m (0, 1)).1
      ((lineagePairs 3).getD m (0, 1)).2 t = merge3 m u v x t := by
  fin_cases m <;> rfl

/-- The lineages after the pair number `m` of four lineages coalesces. -/
def merge4 (m : Fin 6) (u v x y : TimedTree X) (t : ℝ) : List (TimedTree X) :=
  match m with
  | 0 => [x, y, u.join v t]
  | 1 => [v, y, u.join x t]
  | 2 => [u, y, v.join x t]
  | 3 => [v, x, u.join y t]
  | 4 => [u, x, v.join y t]
  | 5 => [u, v, x.join y t]

/-- The pair `0` of four lineages is the first and the second. -/
@[simp] theorem merge4_zero (u v x y : TimedTree X) (t : ℝ) :
    merge4 0 u v x y t = [x, y, u.join v t] := rfl
/-- The pair `1` of four lineages is the first and the third. -/
@[simp] theorem merge4_one (u v x y : TimedTree X) (t : ℝ) :
    merge4 1 u v x y t = [v, y, u.join x t] := rfl
/-- The pair `2` of four lineages is the second and the third. -/
@[simp] theorem merge4_two (u v x y : TimedTree X) (t : ℝ) :
    merge4 2 u v x y t = [u, y, v.join x t] := rfl
/-- The pair `3` of four lineages is the first and the fourth. -/
@[simp] theorem merge4_three (u v x y : TimedTree X) (t : ℝ) :
    merge4 3 u v x y t = [v, x, u.join y t] := rfl
/-- The pair `4` of four lineages is the second and the fourth. -/
@[simp] theorem merge4_four (u v x y : TimedTree X) (t : ℝ) :
    merge4 4 u v x y t = [u, x, v.join y t] := rfl
/-- The pair `5` of four lineages is the third and the fourth. -/
@[simp] theorem merge4_five (u v x y : TimedTree X) (t : ℝ) :
    merge4 5 u v x y t = [u, v, x.join y t] := rfl

/-- Merging a pair of four lineages. -/
theorem mergeLineages_four (m : Fin 6) (u v x y : TimedTree X) (t : ℝ) :
    mergeLineages [u, v, x, y] ((lineagePairs 4).getD m (0, 1)).1
      ((lineagePairs 4).getD m (0, 1)).2 t = merge4 m u v x y t := by
  fin_cases m <;> rfl

end Explicit

namespace Sources

/-- A population with one lineage. -/
theorem coalescePopulation_single (ω : Sources) (P : Fin 3) (T : WithTop ℝ) (t : ℝ)
    (u : TimedTree (Fin 4)) : coalescePopulation (ω.wait P) (ω.pick P) T t [u] = [u] :=
  coalesceIn_single _ _ _ _ _ _

/-- A population with two lineages. -/
theorem coalescePopulation_pair (ω : Sources) (P : Fin 3) (T : WithTop ℝ) (t : ℝ)
    (u v : TimedTree (Fin 4)) :
    coalescePopulation (ω.wait P) (ω.pick P) T t [u, v] =
      if ((t + ω.clock P 0 : ℝ) : WithTop ℝ) < T then [u.join v (t + ω.clock P 0)]
      else [u, v] :=
  coalesceIn_pair _ _ _ 1 _ _ _

/-- A population with three lineages: the first coalescence, then a population with two. -/
theorem coalescePopulation_triple (ω : Sources) (P : Fin 3) (T : WithTop ℝ) (t : ℝ)
    (u v x : TimedTree (Fin 4)) :
    coalescePopulation (ω.wait P) (ω.pick P) T t [u, v, x] =
      if ((t + ω.clock P 1 : ℝ) : WithTop ℝ) < T then
        coalescePopulation (ω.wait P) (ω.pick P) T (t + ω.clock P 1)
          (merge3 (ω.pick3 P) u v x (t + ω.clock P 1))
      else [u, v, x] := by
  unfold coalescePopulation
  rw [List.length_cons, List.length_cons, List.length_cons, List.length_nil, coalesceIn_triple,
    wait_three, pick_three, mergeLineages_three]
  have : (merge3 (ω.pick3 P) u v x (t + ω.clock P 1)).length = 2 := by
    unfold merge3; split <;> rfl
  rw [this]

/-- A population with four lineages: the first coalescence, then a population with three. -/
theorem coalescePopulation_quad (ω : Sources) (P : Fin 3) (T : WithTop ℝ) (t : ℝ)
    (u v x y : TimedTree (Fin 4)) :
    coalescePopulation (ω.wait P) (ω.pick P) T t [u, v, x, y] =
      if ((t + ω.clock P 2 : ℝ) : WithTop ℝ) < T then
        coalescePopulation (ω.wait P) (ω.pick P) T (t + ω.clock P 2)
          (merge4 (ω.pick4 P) u v x y (t + ω.clock P 2))
      else [u, v, x, y] := by
  unfold coalescePopulation
  rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_nil,
    coalesceIn_quad, wait_four, pick_four, mergeLineages_four]
  have : (merge4 (ω.pick4 P) u v x y (t + ω.clock P 2)).length = 3 := by
    unfold merge4; split <;> rfl
  rw [this]

end Sources

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- The most recent common ancestor of a set of taxa in a leaf. -/
theorem mrcaHeight_leaf (x : X) (h : ℝ) (A : Finset X) :
    (leaf x h).mrcaHeight A = if A ⊆ {x} then h else 0 := by
  unfold mrcaHeight
  split_ifs with hA
  · have : {C | C ∈ (leaf x h).tree.clusters ∧ A ⊆ C} = {{x}} := by
      ext C; simp only [tree_leaf, GeneTree.clusters, Finset.mem_singleton, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hA⟩
    rw [this, Set.image_singleton, csInf_singleton]
    rfl
  · have : {C | C ∈ (leaf x h).tree.clusters ∧ A ⊆ C} = ∅ := by
      ext C; simp only [tree_leaf, GeneTree.clusters, Finset.mem_singleton, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hA
    rw [this, Set.image_empty, Real.sInf_empty]

/-- The most recent common ancestor of a set of taxa in `u.join v t`: in `u` or in `v` if they
hold all of them, at the new root otherwise. -/
theorem mrcaHeight_join (u v : TimedTree X) (t : ℝ)
    (hd : Disjoint u.tree.leafSet v.tree.leafSet) (hu : u.rootHeight ≤ t)
    (hv : v.rootHeight ≤ t) {A : Finset X} (hA : A.Nonempty)
    (hAJ : A ⊆ u.tree.leafSet ∪ v.tree.leafSet) :
    (u.join v t).mrcaHeight A =
      if A ⊆ u.tree.leafSet then u.mrcaHeight A
      else if A ⊆ v.tree.leafSet then v.mrcaHeight A else t := by
  unfold mrcaHeight
  have hjoin : (u.join v t).height (u.tree.leafSet ∪ v.tree.leafSet) = t := by simp [join]
  -- the clusters of one side do not contain a set that is not on that side
  have hnot : ∀ (w : TimedTree X), ¬ A ⊆ w.tree.leafSet →
      ∀ C ∈ w.tree.clusters, ¬ A ⊆ C := fun w hw C hC hAC =>
    hw (hAC.trans (GeneTree.subset_leafSet_of_mem_clusters hC))
  have hfin : ∀ w : TimedTree X, (w.height '' {C | C ∈ w.tree.clusters ∧ A ⊆ C}).Finite := by
    intro w
    have hsub : {C | C ∈ w.tree.clusters ∧ A ⊆ C} ⊆ (w.tree.clusters : Set (Finset X)) :=
      fun C hC => hC.1
    exact (w.tree.clusters.finite_toSet.subset hsub).image _
  split_ifs with h1 h2
  · have hset : {C | C ∈ (u.join v t).tree.clusters ∧ A ⊆ C} =
        insert (u.tree.leafSet ∪ v.tree.leafSet) {C | C ∈ u.tree.clusters ∧ A ⊆ C} := by
      ext C
      simp only [tree_join, GeneTree.clusters, Finset.mem_insert, Finset.mem_union,
        Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨hC | hC | hC, hAC⟩
        · exact Or.inl hC
        · exact Or.inr ⟨hC, hAC⟩
        · exfalso
          obtain ⟨x, hx⟩ := hA
          exact Finset.disjoint_left.1 hd (h1 hx)
            (GeneTree.subset_leafSet_of_mem_clusters hC (hAC hx))
      · rintro (rfl | ⟨hC, hAC⟩)
        · exact ⟨Or.inl rfl, hAJ⟩
        · exact ⟨Or.inr (Or.inl hC), hAC⟩
    have himg : (u.join v t).height '' {C | C ∈ u.tree.clusters ∧ A ⊆ C} =
        u.height '' {C | C ∈ u.tree.clusters ∧ A ⊆ C} :=
      Set.image_congr fun C (hC : C ∈ u.tree.clusters ∧ A ⊆ C) =>
        height_join_left u v t hd hC.1
    rw [hset, Set.image_insert_eq, himg, hjoin]
    have hmem : u.rootHeight ∈ u.height '' {C | C ∈ u.tree.clusters ∧ A ⊆ C} :=
      ⟨u.tree.leafSet, ⟨GeneTree.leafSet_mem_clusters _, h1⟩, rfl⟩
    rw [csInf_insert (hfin u).bddBelow ⟨_, hmem⟩]
    exact min_eq_right ((csInf_le (hfin u).bddBelow hmem).trans hu)
  · have hset : {C | C ∈ (u.join v t).tree.clusters ∧ A ⊆ C} =
        insert (u.tree.leafSet ∪ v.tree.leafSet) {C | C ∈ v.tree.clusters ∧ A ⊆ C} := by
      ext C
      simp only [tree_join, GeneTree.clusters, Finset.mem_insert, Finset.mem_union,
        Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨hC | hC | hC, hAC⟩
        · exact Or.inl hC
        · exact absurd hAC (hnot u h1 C hC)
        · exact Or.inr ⟨hC, hAC⟩
      · rintro (rfl | ⟨hC, hAC⟩)
        · exact ⟨Or.inl rfl, hAJ⟩
        · exact ⟨Or.inr (Or.inr hC), hAC⟩
    have himg : (u.join v t).height '' {C | C ∈ v.tree.clusters ∧ A ⊆ C} =
        v.height '' {C | C ∈ v.tree.clusters ∧ A ⊆ C} :=
      Set.image_congr fun C (hC : C ∈ v.tree.clusters ∧ A ⊆ C) =>
        height_join_right u v t hd hC.1
    rw [hset, Set.image_insert_eq, himg, hjoin]
    have hmem : v.rootHeight ∈ v.height '' {C | C ∈ v.tree.clusters ∧ A ⊆ C} :=
      ⟨v.tree.leafSet, ⟨GeneTree.leafSet_mem_clusters _, h2⟩, rfl⟩
    rw [csInf_insert (hfin v).bddBelow ⟨_, hmem⟩]
    exact min_eq_right ((csInf_le (hfin v).bddBelow hmem).trans hv)
  · have hset : {C | C ∈ (u.join v t).tree.clusters ∧ A ⊆ C} =
        {u.tree.leafSet ∪ v.tree.leafSet} := by
      ext C
      simp only [tree_join, GeneTree.clusters, Finset.mem_insert, Finset.mem_union,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hC | hC | hC, hAC⟩
        · exact hC
        · exact absurd hAC (hnot u h1 C hC)
        · exact absurd hAC (hnot v h2 C hC)
      · rintro rfl; exact ⟨Or.inl rfl, hAJ⟩
    rw [hset, Set.image_singleton, csInf_singleton, hjoin]

end TimedTree

/-- `δ_G(s) = 1` unfolded. -/
theorem GeneTreeData.displays_iff (G : GeneTreeData (Fin 4)) (q : QuartetTree (Fin 4)) :
    G.Displays q ↔ q.taxa ⊆ G.tree.leafSet ∧ ∃ C ∈ G.tree.clusters, C ∩ q.taxa ∈ q.val :=
  Iff.rfl

/-- The cherries of `ab|cd`. -/
theorem quartetABCD_val : quartetABCD.val = {{0, 1}, {2, 3}} := rfl
/-- The cherries of `ac|bd`. -/
theorem quartetACBD_val : quartetACBD.val = {{0, 2}, {1, 3}} := rfl
/-- The cherries of `ad|bc`. -/
theorem quartetADBC_val : quartetADBC.val = {{0, 3}, {1, 2}} := rfl

/-- The elements of `Fin 3`. -/
theorem fin3_cases (m : Fin 3) : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
/-- The elements of `Fin 6`. -/
theorem fin6_cases (m : Fin 6) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
  fin_cases m <;> simp

/-- The scenario `1` among `1, 2, 3`. -/
theorem ite_scenario_eq_one (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else if q then 2 else 3 : ℕ) = 1) ↔ p := by
  split_ifs <;> simp_all

/-- The scenario `3` among `1, 2, 3`. -/
theorem ite_scenario_eq_three (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else if q then 2 else 3 : ℕ) = 3) ↔ ¬ p ∧ ¬ q := by
  split_ifs <;> simp_all

end Wastral
