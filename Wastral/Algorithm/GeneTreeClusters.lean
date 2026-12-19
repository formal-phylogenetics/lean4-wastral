module

public import Wastral.Score.Defs

/-!
# The clusters of a rooted gene tree

Facts on the clusters of a rooted binary gene tree (`Phylogenetics.GeneTree`) with distinct leaf
labels, for the counters of Algorithm S1 (`Wastral.Algorithm.Counters`), in the namespace
`Wastral.GeneTreeClusters`: the subtrees `l`, `r` below an internal node have disjoint clusters
`L`, `R` such that every cluster of the tree lies in `L`, lies in `R`, contains `L ∪ R` or is
disjoint from it (`IsChildPair`, `isChildPair_of_mem_internalNodes`). That the clusters are
nonempty and form a laminar family is in lean4-phylogenetics
(`Phylogenetics.GeneTree.nonempty_of_mem_clusters`, `Phylogenetics.GeneTree.laminar_clusters`).
-/

@[expose] public section

open Finset Phylogenetics

namespace Wastral

namespace GeneTreeClusters

variable {X : Type*} [DecidableEq X]

/-- The leaf set of a gene tree is nonempty. -/
@[deprecated (since := "2026-12-14")] protected alias leafSet_nonempty :=
  Phylogenetics.GeneTree.leafSet_nonempty

/-- The clusters of a gene tree are nonempty. -/
@[deprecated (since := "2026-12-14")] protected alias nonempty_of_mem_clusters :=
  Phylogenetics.GeneTree.nonempty_of_mem_clusters

/-- The leaf of each taxon of a gene tree is a node: its singleton is a cluster. -/
@[deprecated (since := "2026-12-14")] protected alias singleton_mem_clusters :=
  Phylogenetics.GeneTree.singleton_mem_clusters

/-- The two subtrees below the root of a gene tree with distinct leaf labels have disjoint leaf
sets. -/
@[deprecated (since := "2026-12-14")] protected alias disjoint_leafSet_of_nodup :=
  Phylogenetics.GeneTree.disjoint_leafSet

/-- The clusters of a gene tree with distinct leaf labels form a laminar family: two clusters are
nested or disjoint. -/
@[deprecated "use `Phylogenetics.GeneTree.laminar_clusters`" (since := "2026-12-14")]
theorem clusters_laminar {t : GeneTree X} (ht : t.leaves.Nodup) {U V : Finset X}
    (hU : U ∈ t.clusters) (hV : V ∈ t.clusters) : U ⊆ V ∨ V ⊆ U ∨ Disjoint U V :=
  GeneTree.laminar_clusters ht U hU V hV

/-- The clusters and the internal nodes of the subtree `node l r` at an internal node `(l, r)` of a
gene tree are clusters and internal nodes of the gene tree. -/
theorem subtree_of_mem_internalNodes {t l r : GeneTree X} (h : (l, r) ∈ t.internalNodes) :
    (GeneTree.node l r).clusters ⊆ t.clusters ∧
      (GeneTree.node l r).internalNodes ⊆ t.internalNodes := by
  induction t with
  | leaf x => simp [GeneTree.internalNodes] at h
  | node a b iha ihb =>
    simp only [GeneTree.internalNodes, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · obtain ⟨h1, h2⟩ := iha h
      refine ⟨h1.trans fun C hC => ?_, fun v hv => ?_⟩
      · rw [GeneTree.clusters, mem_insert, mem_union]
        exact Or.inr (Or.inl hC)
      · simp only [GeneTree.internalNodes, List.mem_append]
        exact Or.inl (Or.inl (h2 hv))
    · obtain ⟨h1, h2⟩ := ihb h
      refine ⟨h1.trans fun C hC => ?_, fun v hv => ?_⟩
      · rw [GeneTree.clusters, mem_insert, mem_union]
        exact Or.inr (Or.inr hC)
      · simp only [GeneTree.internalNodes, List.mem_append]
        exact Or.inl (Or.inr (h2 hv))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨subset_rfl, List.Subset.refl _⟩

omit [DecidableEq X] in
/-- The subtree at an internal node of a gene tree with distinct leaf labels has distinct leaf
labels. -/
theorem nodup_of_mem_internalNodes {t l r : GeneTree X} (ht : t.leaves.Nodup)
    (h : (l, r) ∈ t.internalNodes) : (GeneTree.node l r).leaves.Nodup :=
  ht.sublist (GeneTree.leaves_infix_of_mem_internalNodes h).sublist

/-- An edge of a gene tree is a cluster of its rooted tree. -/
theorem mem_clusters_of_mem_edges {G : GeneTreeData X} {C : Finset X} (h : C ∈ G.edges) :
    C ∈ G.tree.clusters :=
  (mem_erase.1 h).2

/-- `L` and `R` are the clusters of the two children of a node of the gene tree `G`: disjoint
clusters other than the root's, whose union is a cluster, such that every cluster lies in `L`, lies
in `R`, contains `L ∪ R` or is disjoint from `L ∪ R`. -/
structure IsChildPair (G : GeneTreeData X) (L R : Finset X) : Prop where
  disjoint : Disjoint L R
  left_mem : L ∈ G.edges
  right_mem : R ∈ G.edges
  union_mem : L ∪ R ∈ G.tree.clusters
  split : ∀ V ∈ G.tree.clusters, V ⊆ L ∨ V ⊆ R ∨ L ∪ R ⊆ V ∨ Disjoint V (L ∪ R)

namespace IsChildPair

variable {G : GeneTreeData X} {L R : Finset X}

/-- The children of a node in the other order. -/
theorem symm (h : IsChildPair G L R) : IsChildPair G R L where
  disjoint := h.disjoint.symm
  left_mem := h.right_mem
  right_mem := h.left_mem
  union_mem := union_comm L R ▸ h.union_mem
  split V hV := by
    rcases h.split V hV with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl (union_comm L R ▸ h1)))
    · exact Or.inr (Or.inr (Or.inr (union_comm L R ▸ h1)))

theorem left_nonempty (h : IsChildPair G L R) : L.Nonempty :=
  Phylogenetics.GeneTree.nonempty_of_mem_clusters (mem_clusters_of_mem_edges h.left_mem)

theorem right_nonempty (h : IsChildPair G L R) : R.Nonempty :=
  Phylogenetics.GeneTree.nonempty_of_mem_clusters (mem_clusters_of_mem_edges h.right_mem)

/-- A cluster that meets `L` but does not contain `L ∪ R` lies in `L`. -/
theorem subset_left (h : IsChildPair G L R) {V : Finset X} (hV : V ∈ G.tree.clusters) {a : X}
    (haV : a ∈ V) (haL : a ∈ L) (hn : ¬ L ∪ R ⊆ V) : V ⊆ L := by
  rcases h.split V hV with h1 | h1 | h1 | h1
  · exact h1
  · exact absurd (h1 haV) (disjoint_left.1 h.disjoint haL)
  · exact absurd h1 hn
  · exact absurd (mem_union_left R haL) (disjoint_left.1 h1 haV)

/-- A cluster that meets both `L` and `R` contains `L ∪ R`. -/
theorem union_subset_of_mem (h : IsChildPair G L R) {V : Finset X} (hV : V ∈ G.tree.clusters)
    {a b : X} (haV : a ∈ V) (haL : a ∈ L) (hbV : b ∈ V) (hbR : b ∈ R) : L ∪ R ⊆ V := by
  by_contra hn
  exact disjoint_left.1 h.disjoint (h.subset_left hV haV haL hn hbV) hbR

/-- `L ∪ R` is not inside `L`. -/
theorem not_union_subset_left (h : IsChildPair G L R) : ¬ L ∪ R ⊆ L := by
  intro hs
  obtain ⟨b, hb⟩ := h.right_nonempty
  exact disjoint_left.1 h.disjoint (hs (mem_union_right L hb)) hb

end IsChildPair

/-- The subtrees `l`, `r` below an internal node of a gene tree with distinct leaf labels have
clusters `L_l`, `L_r` that are a pair of children (`IsChildPair`). -/
theorem isChildPair_of_mem_internalNodes {G : GeneTreeData X} (hG : G.tree.leaves.Nodup)
    {l r : GeneTree X} (hn : (l, r) ∈ G.tree.internalNodes) :
    IsChildPair G l.leafSet r.leafSet := by
  have hsub := (subtree_of_mem_internalNodes hn).1
  have hd := GeneTree.disjoint_leafSet (nodup_of_mem_internalNodes hG hn)
  have hU : l.leafSet ∪ r.leafSet ∈ G.tree.clusters := by
    apply hsub
    rw [GeneTree.clusters]
    exact mem_insert_self _ _
  have hL : l.leafSet ∈ G.tree.clusters := by
    apply hsub
    rw [GeneTree.clusters, mem_insert, mem_union]
    exact Or.inr (Or.inl (GeneTree.leafSet_mem_clusters l))
  have hR : r.leafSet ∈ G.tree.clusters := by
    apply hsub
    rw [GeneTree.clusters, mem_insert, mem_union]
    exact Or.inr (Or.inr (GeneTree.leafSet_mem_clusters r))
  have hUG := GeneTree.subset_leafSet_of_mem_clusters hU
  obtain ⟨a, ha⟩ := l.leafSet_nonempty
  obtain ⟨b, hb⟩ := r.leafSet_nonempty
  refine ⟨hd, mem_erase.2 ⟨fun e => ?_, hL⟩, mem_erase.2 ⟨fun e => ?_, hR⟩, hU, ?_⟩
  · exact disjoint_left.1 hd (e ▸ hUG (mem_union_right _ hb)) hb
  · exact disjoint_left.1 hd ha (e ▸ hUG (mem_union_left _ ha))
  · intro V hV
    rcases GeneTree.laminar_clusters hG V hV _ hU with h1 | h1 | h1
    · rcases GeneTree.laminar_clusters hG V hV _ hL with h2 | h2 | h2
      · exact Or.inl h2
      · rcases GeneTree.laminar_clusters hG V hV _ hR with h3 | h3 | h3
        · exact absurd (h3 (h2 ha)) (disjoint_left.1 hd ha)
        · exact Or.inr (Or.inr (Or.inl (union_subset h2 h3)))
        · refine Or.inl fun y hy => ?_
          rcases mem_union.1 (h1 hy) with h4 | h4
          · exact h4
          · exact absurd h4 (disjoint_left.1 h3 hy)
      · refine Or.inr (Or.inl fun y hy => ?_)
        rcases mem_union.1 (h1 hy) with h4 | h4
        · exact absurd h4 (disjoint_left.1 h2 hy)
        · exact h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))

end GeneTreeClusters

end Wastral
