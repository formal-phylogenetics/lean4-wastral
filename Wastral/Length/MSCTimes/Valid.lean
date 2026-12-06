module

public import Wastral.Length.MSCTimes.GeneTree
public import Wastral.Length.TimedTree
public import Wastral.Length.Proposition3.Measurable

/-!
# The true gene tree of the coalescent with times on `n` taxa: validity and measurability

The gene tree `mscGeneTree σ ω` of the multispecies coalescent on a species tree `σ` on `X`:

* `mscGeneTree_spec`: when the waiting times are nonnegative (almost surely,
  `ae_mscWait_nonneg`), it is a rooted binary tree on all the taxa, built by joins at heights
  growing towards the root (`TimedTree.Built`), and each of its nodes is no lower than the most
  recent common ancestor in `σ` of the taxa below it (two lineages coalesce only in a population
  that holds both).
* `goodTree_mscGeneTree`: its shape has measurable fibers and the heights of its clusters are
  measurable functions of the sources.

The proofs follow the construction from the leaves up, population by population: the lineages
leaving the population of a cluster `A` are built, fit `σ` below `A`, leave no higher than the top
of the population, and their taxa are those of `A` (`mscLineages_spec`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

open TimedTree

/-! ### Kingman's coalescent in one population keeps lineages built -/

section Built

variable {X : Type*} [DecidableEq X]

/-- Lineages present at height `t`: built trees with roots no higher than `t`, each satisfying
`P`, with distinct taxa. -/
def BuiltLineagesAt (P : TimedTree X → Prop) (ls : List (TimedTree X)) (t : ℝ) : Prop :=
  (∀ T ∈ ls, T.Built ∧ T.top ≤ t ∧ P T) ∧ (lineageTaxa ls).Nodup

/-- A coalescence at a height `t' ≥ t` of lineages present at `t` gives lineages present at `t'`,
when `P` holds for every join at `t'`. -/
theorem BuiltLineagesAt.mergeLineages {P : TimedTree X → Prop} {ls : List (TimedTree X)}
    {t t' : ℝ} (h : BuiltLineagesAt P ls t) {i j : ℕ} (hij : i < j) (hj : j < ls.length)
    (htt' : t ≤ t')
    (hP : ∀ u v : TimedTree X, P u → P v → Disjoint u.tree.leafSet v.tree.leafSet →
      u.top ≤ t' → v.top ≤ t' → P (u.join v t')) :
    BuiltLineagesAt P (Wastral.mergeLineages ls i j t') t' := by
  have hnd := (perm_eraseIdx_eraseIdx hij hj).flatMap_right
    (fun T : TimedTree X => T.tree.leaves) |>.nodup_iff.1 h.2
  simp only [List.flatMap_cons] at hnd
  rw [List.nodup_append, List.nodup_append] at hnd
  have hdisj : Disjoint ls[i].tree.leafSet ls[j].tree.leafSet := by
    rw [Finset.disjoint_left]
    intro a hai haj
    rw [GeneTree.mem_leafSet] at hai haj
    exact hnd.2.2 a haj a (List.mem_append_left _ hai) rfl
  refine ⟨fun T hT => ?_, (lineageTaxa_mergeLineages_perm hij hj t').nodup_iff.2 h.2⟩
  rw [mergeLineages_eq hij hj] at hT
  rcases List.mem_append.1 hT with hT | hT
  · have hT' : T ∈ ls := List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hT)
    exact ⟨(h.1 T hT').1, (h.1 T hT').2.1.trans htt', (h.1 T hT').2.2⟩
  · rw [List.mem_singleton] at hT
    subst hT
    have hi := h.1 ls[i] (List.getElem_mem _)
    have hj' := h.1 ls[j] (List.getElem_mem _)
    exact ⟨.join hi.1 hj'.1 hdisj (hi.2.1.trans htt') (hj'.2.1.trans htt'), (top_join _ _ _).le,
      hP _ _ hi.2.2 hj'.2.2 hdisj (hi.2.1.trans htt') (hj'.2.1.trans htt')⟩

/-- Kingman's coalescent in one population keeps the lineages built when the waiting times are
nonnegative and `P` holds for every join at a height of at least `t₀`: they leave the population
no higher than its top, with the same taxa. -/
theorem coalesceIn_builtLineagesAt {wait : ℕ → ℝ} (hw : ∀ n, 0 ≤ wait n) (pick : ℕ → ℕ)
    (top : WithTop ℝ) {P : TimedTree X → Prop} {t₀ : ℝ}
    (hP : ∀ u v : TimedTree X, ∀ s, P u → P v → Disjoint u.tree.leafSet v.tree.leafSet →
      u.top ≤ s → v.top ≤ s → t₀ ≤ s → P (u.join v s)) (steps : ℕ) {t : ℝ}
    {ls : List (TimedTree X)} (h : BuiltLineagesAt P ls t) (ht₀ : t₀ ≤ t)
    (ht : (t : WithTop ℝ) ≤ top) :
    ∃ t' : ℝ, (t' : WithTop ℝ) ≤ top ∧ BuiltLineagesAt P (coalesceIn wait pick top steps t ls) t' ∧
      List.Perm (lineageTaxa (coalesceIn wait pick top steps t ls)) (lineageTaxa ls) := by
  induction steps generalizing t ls with
  | zero => exact ⟨t, ht, h, List.Perm.refl _⟩
  | succ s ih =>
    rw [coalesceIn]
    split_ifs with hc
    · have hp := pairOf_lt pick hc.1
      have htt : t ≤ t + wait ls.length := le_add_of_nonneg_right (hw _)
      obtain ⟨t', ht', h', hperm⟩ := ih (h.mergeLineages hp.1 hp.2 htt
        (fun u v hu hv hd hut hvt => hP u v _ hu hv hd hut hvt (ht₀.trans htt)))
        (ht₀.trans htt) hc.2.le
      exact ⟨t', ht', h', hperm.trans (lineageTaxa_mergeLineages_perm hp.1 hp.2 _)⟩
    · exact ⟨t, ht, h, List.Perm.refl _⟩

end Built

/-! ### Heights in the species tree -/

section Species

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The height of the most recent common ancestor in the species tree is monotone. -/
theorem speciesHeight_mono (σ : SpeciesTree X) {S S' : Finset X} (h : S ⊆ S') :
    speciesHeight σ S ≤ speciesHeight σ S' := by
  unfold speciesHeight
  refine neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro B hB
    rw [mem_filter] at hB ⊢
    exact ⟨hB.1, h.trans hB.2.1, hB.2.2⟩
  · intro B hB _
    rw [mem_filter] at hB
    exact (σ.length_pos B hB.1 hB.2.2).le

/-- The node of a child `B` of a cluster `A` is the length of the branch above `B` below the node
of `A`. -/
theorem speciesHeight_child (σ : SpeciesTree X) {A B : Finset X} (hA : A ∈ σ.clusters)
    (hB : B ∈ childClusters σ.clusters A) :
    speciesHeight σ B + σ.length B = speciesHeight σ A := by
  obtain ⟨hBσ, hBA, hmax⟩ := mem_childClusters.1 hB
  have hBu : B ≠ univ := fun h => hBA.ne (Subset.antisymm hBA.subset (h ▸ subset_univ A))
  have hset : σ.clusters.filter (fun C => B ⊆ C ∧ C ≠ univ) =
      insert B (σ.clusters.filter fun C => A ⊆ C ∧ C ≠ univ) := by
    ext C
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hC, hBC, hCu⟩
      by_cases hCB : C = B
      · exact Or.inl hCB
      · refine Or.inr ⟨hC, ?_, hCu⟩
        have hBC' : B ⊂ C := ssubset_of_subset_of_ne hBC (Ne.symm hCB)
        obtain ⟨b, hb⟩ := σ.nonempty_of_mem B hBσ
        by_cases hCA : C ⊆ A
        · by_cases hCA' : C = A
          · exact hCA'.symm.subset
          · exact absurd (ssubset_of_subset_of_ne hCA hCA') (hmax C hC hBC')
        · rcases σ.laminar C hC A hA with h | h | h
          · exact absurd h hCA
          · exact h
          · exact absurd (hBA.subset hb) (disjoint_left.1 h (hBC hb))
    · rintro (rfl | ⟨hC, hAC, hCu⟩)
      · exact ⟨hBσ, Subset.rfl, hBu⟩
      · exact ⟨hC, hBA.subset.trans hAC, hCu⟩
  have hnot : B ∉ σ.clusters.filter fun C => A ⊆ C ∧ C ≠ univ := by
    rw [mem_filter]
    exact fun h => not_subset_of_ssubset hBA h.2.1
  unfold speciesHeight
  rw [hset, sum_insert hnot]
  ring

/-- `T` fits the species tree `σ` below the cluster `A`: its taxa are in `A`, and each of its
nodes is no lower than the most recent common ancestor in `σ` of the taxa below it. -/
def FitsBelow (σ : SpeciesTree X) (A : Finset X) (T : TimedTree X) : Prop :=
  T.tree.leafSet ⊆ A ∧ ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C

/-- Two lineages fitting `σ` below `A` that coalesce in the population of `A` give a lineage
fitting `σ` below `A`. -/
theorem FitsBelow.join {σ : SpeciesTree X} {A : Finset X} {u v : TimedTree X} {s : ℝ}
    (hu : FitsBelow σ A u) (hv : FitsBelow σ A v) (hd : Disjoint u.tree.leafSet v.tree.leafSet)
    (hs : speciesHeight σ A ≤ s) : FitsBelow σ A (u.join v s) := by
  refine ⟨by rw [leafSet_join]; exact union_subset hu.1 hv.1, fun C hC => ?_⟩
  rw [clusters_join, mem_insert, mem_union] at hC
  rcases hC with rfl | hC | hC
  · rw [height_join_union]
    exact (speciesHeight_mono σ (union_subset hu.1 hv.1)).trans hs
  · rw [height_join_of_mem_left s hd hC]
    exact hu.2 C hC
  · rw [height_join_of_mem_right s hd hC]
    exact hv.2 C hC

/-- Fitting below a cluster is fitting below any larger set. -/
theorem FitsBelow.mono {σ : SpeciesTree X} {A B : Finset X} {T : TimedTree X}
    (h : FitsBelow σ B T) (hBA : B ⊆ A) : FitsBelow σ A T :=
  ⟨h.1.trans hBA, h.2⟩

/-- The node of a cluster is not above the top of its population. -/
theorem speciesHeight_le_populationTop (σ : SpeciesTree X) {A : Finset X} (hA : A ∈ σ.clusters) :
    ((speciesHeight σ A : ℝ) : WithTop ℝ) ≤ populationTop σ A := by
  unfold populationTop
  split_ifs with h
  · exact le_top
  · exact WithTop.coe_le_coe.2 (le_add_of_nonneg_right (σ.length_pos A hA h).le)

end Species

/-! ### The lineages leaving each population -/

section Lineages

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The lineages entering the population of the cluster `A`. -/
theorem mscLineages_eq (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) :
    mscLineages σ ω A = coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A)
      (speciesHeight σ A)
      ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
        (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1) := by
  rw [mscLineages]

/-- The taxa of the children of a cluster with at least two taxa, listed child by child, are the
taxa of the cluster. -/
theorem perm_flatMap_childClusters (σ : SpeciesTree X) {A : Finset X} (hA2 : 2 ≤ A.card) :
    ((childClusters σ.clusters A).toList.attach.flatMap fun B => B.1.toList).Perm A.toList := by
  have hch : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
      B.1 ∈ childClusters σ.clusters A := fun B => mem_toList.1 B.2
  have hnd : ((childClusters σ.clusters A).toList.attach.flatMap
      fun B => B.1.toList).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun B _ => nodup_toList _, ?_⟩
    refine List.nodup_attach.2 (nodup_toList _) |>.pairwise_of_forall_ne fun B _ C _ hBC => ?_
    have hne : B.1 ≠ C.1 := fun h => hBC (Subtype.ext h)
    have hd := σ.isHierarchy.disjoint_of_mem_childClusters (hch B) (hch C) hne
    intro x hxB hxC
    exact disjoint_left.1 hd (mem_toList.1 hxB) (mem_toList.1 hxC)
  refine List.perm_of_nodup_nodup_toFinset_eq hnd (nodup_toList A) ?_
  rw [toList_toFinset]
  ext x
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_attach, true_and, mem_toList,
    Subtype.exists]
  constructor
  · rintro ⟨B, hB, hxB⟩
    exact (mem_childClusters.1 hB).2.1.subset hxB
  · intro hx
    obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters hA2 hx
    exact ⟨B, hB, hxB⟩

/-- **The lineages leaving a population** (`eq:10`). When the waiting times are nonnegative, the
lineages leaving the population of a cluster `A` are built, fit `σ` below `A`, leave no higher
than the top of the population, and their taxa are those of `A`. -/
theorem mscLineages_spec (σ : SpeciesTree X) {ω : MSCSources X} (hw : ∀ A n, 0 ≤ ω.wait A n)
    (A : Finset X) (hA : A ∈ σ.clusters) :
    ∃ t' : ℝ, (t' : WithTop ℝ) ≤ populationTop σ A ∧
      BuiltLineagesAt (FitsBelow σ A) (mscLineages σ ω A) t' ∧
      (lineageTaxa (mscLineages σ ω A)).Perm A.toList := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  set ent := (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
    else []) ++ (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1
    with hent_def
  have hent : BuiltLineagesAt (FitsBelow σ A) ent (speciesHeight σ A) ∧
      (lineageTaxa ent).Perm A.toList := by
    by_cases hA1 : A.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
      have hnil : ((childClusters σ.clusters {x}).toList.attach.flatMap
          fun B => mscLineages σ ω B.1) = [] := by
        refine List.flatMap_eq_nil_iff.2 fun B _ => absurd B.2 fun h => ?_
        have key : ∀ C, C ∉ childClusters σ.clusters {x} := by
          rw [σ.isHierarchy.childClusters_singleton x]
          exact fun C => notMem_empty C
        exact key _ (mem_toList.1 h)
      rw [hent_def, ite_eq_left hA1, hnil, List.append_nil, toList_singleton, List.map_singleton]
      refine ⟨⟨fun T hT => ?_, by simp [lineageTaxa, GeneTree.leaves]⟩, by
        simp [lineageTaxa, GeneTree.leaves]⟩
      rw [List.mem_singleton] at hT
      subst hT
      refine ⟨.leaf x _, le_rfl, ?_, ?_⟩
      · simp [GeneTree.leafSet_leaf]
      · intro C hC
        simp only [tree_leaf, GeneTree.clusters, mem_singleton] at hC
        subst hC
        exact le_rfl
    · have hA2 : 2 ≤ A.card := by
        have := card_pos.2 (σ.nonempty_of_mem A hA)
        omega
      rw [hent_def, ite_eq_right hA1, List.nil_append]
      -- the children of `A`, with the lineages leaving them
      have hch : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
          B.1 ∈ childClusters σ.clusters A := fun B => mem_toList.1 B.2
      have hIH : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
          ∃ t' : ℝ, (t' : WithTop ℝ) ≤ populationTop σ B.1 ∧
            BuiltLineagesAt (FitsBelow σ B.1) (mscLineages σ ω B.1) t' ∧
            (lineageTaxa (mscLineages σ ω B.1)).Perm B.1.toList := fun B =>
        ih _ (hn ▸ card_lt_card (mem_childClusters.1 (hch B)).2.1) B.1
          (mem_childClusters.1 (hch B)).1 rfl
      have htop : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
          populationTop σ B.1 = ((speciesHeight σ A : ℝ) : WithTop ℝ) := by
        intro B
        have hBu : B.1 ≠ univ := fun h => (mem_childClusters.1 (hch B)).2.1.ne
          (Subset.antisymm (mem_childClusters.1 (hch B)).2.1.subset (h ▸ subset_univ A))
        rw [populationTop, ite_eq_right hBu, speciesHeight_child σ hA (hch B)]
      have hperm : (lineageTaxa ((childClusters σ.clusters A).toList.attach.flatMap
          fun B => mscLineages σ ω B.1)).Perm
          ((childClusters σ.clusters A).toList.attach.flatMap fun B => B.1.toList) := by
        rw [lineageTaxa, List.flatMap_assoc]
        exact List.Perm.flatMap_left _ fun B _ => (hIH B).choose_spec.2.2
      have hA' := perm_flatMap_childClusters σ hA2
      refine ⟨⟨fun T hT => ?_, (hperm.trans hA').nodup_iff.2 (nodup_toList A)⟩, hperm.trans hA'⟩
      obtain ⟨B, -, hTB⟩ := List.mem_flatMap.1 hT
      obtain ⟨t', ht', hB, -⟩ := hIH B
      obtain ⟨hTb, hTt, hTf⟩ := hB.1 T hTB
      rw [htop B, WithTop.coe_le_coe] at ht'
      exact ⟨hTb, hTt.trans ht', hTf.mono (mem_childClusters.1 (hch B)).2.1.subset⟩
  rw [mscLineages_eq, ← hent_def]
  obtain ⟨t', ht', h', hperm⟩ := coalesceIn_builtLineagesAt (hw A) (ω.pick A)
    (populationTop σ A) (P := FitsBelow σ A) (t₀ := speciesHeight σ A)
    (fun u v s hu hv hd _ _ hs => hu.join hv hd hs) ent.length hent.1 le_rfl
    (speciesHeight_le_populationTop σ hA)
  exact ⟨t', ht', h', hperm.trans hent.2⟩

omit [Fintype X] in
/-- Kingman's coalescent in one population keeps the taxa of the lineages. -/
theorem lineageTaxa_coalesceIn_perm (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) :
    ∀ (steps : ℕ) (t : ℝ) (ls : List (TimedTree X)),
      (lineageTaxa (coalesceIn wait pick top steps t ls)).Perm (lineageTaxa ls)
  | 0, _, _ => List.Perm.refl _
  | s + 1, t, ls => by
    rw [coalesceIn]
    split_ifs with hc
    · have hp := pairOf_lt pick hc.1
      exact (lineageTaxa_coalesceIn_perm wait pick top s _ _).trans
        (lineageTaxa_mergeLineages_perm hp.1 hp.2 _)
    · exact List.Perm.refl _

/-- The taxa of the lineages leaving the population of a cluster are the taxa of the cluster,
whatever the sources. -/
theorem mscLineages_perm (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X)
    (hA : A ∈ σ.clusters) : (lineageTaxa (mscLineages σ ω A)).Perm A.toList := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  rw [mscLineages_eq]
  refine (lineageTaxa_coalesceIn_perm _ _ _ _ _ _).trans ?_
  by_cases hA1 : A.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
    have hnil : ((childClusters σ.clusters {x}).toList.attach.flatMap
        fun B => mscLineages σ ω B.1) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun B _ => absurd B.2 fun h => ?_
      have key : ∀ C, C ∉ childClusters σ.clusters {x} := by
        rw [σ.isHierarchy.childClusters_singleton x]
        exact fun C => notMem_empty C
      exact key _ (mem_toList.1 h)
    rw [ite_eq_left hA1, hnil, List.append_nil, toList_singleton, List.map_singleton]
    simp [lineageTaxa, GeneTree.leaves]
  · have hA2 : 2 ≤ A.card := by
      have := card_pos.2 (σ.nonempty_of_mem A hA)
      omega
    rw [ite_eq_right hA1, List.nil_append, lineageTaxa, List.flatMap_assoc]
    refine List.Perm.trans (List.Perm.flatMap_left _ fun B _ => ?_)
      (perm_flatMap_childClusters σ hA2)
    have hB := mem_childClusters.1 (mem_toList.1 B.2)
    exact ih _ (hn ▸ card_lt_card hB.2.1) B.1 hB.1 rfl

end Lineages

/-! ### The gene tree -/

section GeneTree

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- Above the root, all the lineages coalesce into one. -/
theorem length_coalescePopulation_top (wait : ℕ → ℝ) (pick : ℕ → ℕ) (t : ℝ)
    {ls : List (TimedTree X)} (hls : ls ≠ []) :
    (coalescePopulation wait pick ⊤ t ls).length = 1 := by
  have h1 := List.length_pos_iff.2 hls
  unfold coalescePopulation
  rw [← List.length_map (f := TimedTree.tree), map_tree_coalesceIn,
    numMerges_top _ _ _ (by omega), length_runMerges _ (by rw [List.length_map]; omega),
    List.length_map]
  omega

/-- **The true gene tree is valid** (`eq:10`). When the waiting times are nonnegative, the gene
tree `mscGeneTree σ ω` is built by joins at heights growing towards the root, its taxa are all
the taxa, and each of its nodes is no lower than the most recent common ancestor in `σ` of the
taxa below it. -/
theorem mscGeneTree_spec (σ : SpeciesTree X) {ω : MSCSources X} (hw : ∀ A n, 0 ≤ ω.wait A n) :
    (mscGeneTree σ ω).Built ∧ (mscGeneTree σ ω).tree.leafSet = univ ∧
      ∀ C ∈ (mscGeneTree σ ω).tree.clusters, speciesHeight σ C ≤ (mscGeneTree σ ω).height C := by
  obtain ⟨t', -, hb, hperm⟩ := mscLineages_spec σ hw univ σ.univ_mem
  have hX := σ.nonempty_of_mem univ σ.univ_mem
  have hne : mscLineages σ ω univ ≠ [] := by
    intro h
    rw [h] at hperm
    have := hperm.length_eq
    simp only [lineageTaxa, List.flatMap_nil, List.length_nil, length_toList] at this
    exact absurd this.symm (card_pos.2 hX).ne'
  have hlen : (mscLineages σ ω univ).length = 1 := by
    rw [mscLineages_eq] at hne ⊢
    rw [populationTop, ite_eq_left rfl] at hne ⊢
    refine length_coalescePopulation_top _ _ _ fun h => hne ?_
    rw [h]
    rfl
  obtain ⟨T, hT⟩ := List.length_eq_one_iff.1 hlen
  have hg : mscGeneTree σ ω = T := by
    rw [mscGeneTree, hT]
    rfl
  rw [hg]
  rw [hT] at hb hperm
  obtain ⟨hTb, -, hTf⟩ := hb.1 T List.mem_cons_self
  refine ⟨hTb, ?_, hTf.2⟩
  have := List.toFinset_eq_of_perm _ _ hperm
  simp only [lineageTaxa, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    toList_toFinset] at this
  exact this

/-- `mscGeneTree_spec` holds almost surely. -/
theorem ae_mscGeneTree_spec (σ : SpeciesTree X) :
    ∀ᵐ ω ∂(mscSourcesLaw X), (mscGeneTree σ ω).Built ∧ (mscGeneTree σ ω).tree.leafSet = univ ∧
      ∀ C ∈ (mscGeneTree σ ω).tree.clusters, speciesHeight σ C ≤ (mscGeneTree σ ω).height C := by
  filter_upwards [ae_mscWait_nonneg] with ω hω using mscGeneTree_spec σ hω

/-- The taxa of the gene tree are all the taxa, each at one leaf, whatever the sources. -/
theorem mscGeneTree_leaves (σ : SpeciesTree X) (ω : MSCSources X) :
    (mscGeneTree σ ω).tree.leaves.Nodup ∧ (mscGeneTree σ ω).tree.leafSet = univ := by
  have hperm := mscLineages_perm σ ω univ σ.univ_mem
  have hX := σ.nonempty_of_mem univ σ.univ_mem
  have hne : mscLineages σ ω univ ≠ [] := by
    intro h
    rw [h] at hperm
    have := hperm.length_eq
    simp only [lineageTaxa, List.flatMap_nil, List.length_nil, length_toList] at this
    exact absurd this.symm (card_pos.2 hX).ne'
  have hlen : (mscLineages σ ω univ).length = 1 := by
    rw [mscLineages_eq] at hne ⊢
    rw [populationTop, ite_eq_left rfl] at hne ⊢
    refine length_coalescePopulation_top _ _ _ fun h => hne ?_
    rw [h]
    rfl
  obtain ⟨T, hT⟩ := List.length_eq_one_iff.1 hlen
  have hg : mscGeneTree σ ω = T := by
    rw [mscGeneTree, hT]
    rfl
  rw [hg]
  rw [hT] at hperm
  simp only [lineageTaxa, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hperm
  refine ⟨hperm.nodup_iff.2 (nodup_toList _), ?_⟩
  have := List.toFinset_eq_of_perm _ _ hperm
  rw [toList_toFinset] at this
  exact this

end GeneTree

/-! ### Measurability -/

section Measurable

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The waiting times read by the construction are measurable functions of the sources. -/
theorem measurable_mscWait (A : Finset X) (n : ℕ) :
    Measurable fun ω : MSCSources X => ω.wait A n := by
  unfold MSCSources.wait
  by_cases h : 2 ≤ n ∧ n - 2 < Fintype.card X
  · simp only [h, and_self, dite_true]
    fun_prop
  · simp only [h, dite_false]
    exact measurable_const

omit [DecidableEq X] in
/-- The choices of the coalescing pairs read by the construction have measurable fibers. -/
theorem measurableSet_mscPick (A : Finset X) (n m : ℕ) :
    MeasurableSet {ω : MSCSources X | ω.pick A n = m} := by
  unfold MSCSources.pick
  by_cases h : 2 ≤ n ∧ n - 2 < Fintype.card X
  · simp only [h, and_self, dite_true]
    exact ((measurable_of_countable fun i : Fin _ => (i : ℕ)).comp (measurable_mscPair A _))
      (measurableSet_singleton m)
  · simp only [h, dite_false]
    exact MeasurableSet.const _

omit [Fintype X] in
/-- The concatenation of good lists along a fixed list is good. -/
theorem GoodLineages.flatMap [Countable X] {Ω : Type*} [MeasurableSpace Ω] {β : Type*}
    (l : List β) {F : β → Ω → List (TimedTree X)} (hF : ∀ b ∈ l, GoodLineages (F b)) :
    GoodLineages fun ω => l.flatMap fun b => F b ω := by
  induction l with
  | nil => simpa using GoodLineages.const (Ω := Ω) ([] : List (TimedTree X))
  | cons b l ih =>
    simp only [List.flatMap_cons]
    exact (hF b List.mem_cons_self).append (ih fun b' hb' => hF b' (List.mem_cons_of_mem _ hb'))

/-- The lineages leaving each population are a good random list: their shapes have measurable
fibers and their heights are measurable functions of the sources. -/
theorem goodLineages_mscLineages (σ : SpeciesTree X) (A : Finset X) :
    GoodLineages fun ω : MSCSources X => mscLineages σ ω A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  have e : (fun ω : MSCSources X => mscLineages σ ω A) = fun ω =>
      coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A) (speciesHeight σ A)
        ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
          else []) ++
          (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1) :=
    funext fun ω => mscLineages_eq σ ω A
  rw [e]
  refine GoodLineages.coalescePopulation (measurable_mscWait A) (measurableSet_mscPick A) _
    (σ.nonempty_of_mem univ σ.univ_mem).choose measurable_const
    ((GoodLineages.const _).append (GoodLineages.flatMap _ fun B _ => ?_))
  exact ih _ (hn ▸ card_lt_card (mem_childClusters.1 (mem_toList.1 B.2)).2.1) B.1 rfl

/-- **The true gene tree is a measurable function of the sources**: its shape has measurable
fibers and the heights of its clusters are measurable. -/
theorem goodTree_mscGeneTree (σ : SpeciesTree X) : GoodTree (mscGeneTree σ) :=
  (goodLineages_mscLineages σ univ).headD _

end Measurable

end Wastral
