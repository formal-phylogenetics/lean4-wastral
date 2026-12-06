module

public import Wastral.Score.Defs
public import Phylogenetics.Tree.AstralDP

/-!
# The weights of a gene tree, its unrooted tree, and the tripartition weights

Zhang, Mirarab 2022, Material and Methods, "Theoretical Results" and "Optimization Algorithm";
Supplementary Algorithm S1 (its caption: "Each gene tree is rooted on an arbitrary branch `e` and
the support of `e` is kept for the branch on one side of the root and zero support is given to the
branch on the other side of root").

## Rooting independence

A `GeneTreeData` represents an unrooted gene tree by one of its rootings (`Wastral.Score.Defs`). Its
unrooted tree is the family of the splits `{C, L_G \ C}` of the clusters `C` other than the root's
(`splits`); the two clusters below the root give one split, the edge `e` of the unrooted tree on
which the root lies, whose length is the sum of their lengths and whose support is
`1 - (1 - s₁)(1 - s₂)` (`splitLength`, `splitSupport`; with the paper's convention `s₂ = 0` this is
`s₁ = s(e)`). `SameUnrooted G G'` says that two rootings have the same leaves, the same splits and
the same merged lengths and supports. Every weight then agrees (`weightHybrid_eq_of_sameUnrooted`
and its companions): the weights depend only on the unrooted gene tree with its lengths and
supports.

`anchorPath` is the internal path of the quartet: the edges between the two anchors of `G↾Q`, the
medians `m(a, b, c)` and `m(b, c, d)` of the paper's definition ("the only node on
`P_G(a, b) ∩ P_G(a, c) ∩ P_G(b, c)` and on `P_G(b, c) ∩ P_G(b, d) ∩ P_G(c, d)`"),
`anchorPath_eq_pathEdges`.

## The four weightings as hybrid weights (`hybrid:special`)

With all lengths `0` the hybrid weight (5) is the support weight (3); with all supports `1` it is
the length weight (4); with both it is the unweighted (2). So the algorithm, which computes hybrid
weights, computes all four.

## Tripartition weights (`eq:W-tri`)

For a node of a species tree with tripartition `A|B|C`, `W(A|B|C, G)` is the total weight of the
quartets anchored at the node, the collection's `Phylogenetics.tripartitionWeight`; the paper's
formula
`(1/2) Σ_{a, b, c} (Σ_{d ∈ A - a} w(ad|bc) + Σ_{d ∈ B - b} w(bd|ac) + Σ_{d ∈ C - c} w(cd|ab))` over
`a ∈ A ∩ L_G`, `b ∈ B ∩ L_G`, `c ∈ C ∩ L_G` equals it, and
`W(S, 𝒢) = (1/2) Σ_{A|B|C ∈ T_S} Σ_G W(A|B|C, G)`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*}

namespace GeneTreeData

section Unrooted

variable [DecidableEq X] (G : GeneTreeData X)

/-- The split of `L_G` given by the edge above the node with cluster `C`: `{C, L_G \ C}`. -/
def splitOf (C : Finset X) : Finset (Finset X) := {C, G.leafSet \ C}

/-- The splits of the unrooted gene tree: those of the edges of the rooted tree. The two edges below
the root give one split. -/
def splits : Finset (Finset (Finset X)) := G.edges.image G.splitOf

/-- The length of the edge of the unrooted tree with split `e`: the total length of the edges of the
rooted tree with that split (the two edges below the root, for the edge on which the root lies). -/
def splitLength (e : Finset (Finset X)) : ℝ :=
  ∑ C ∈ G.edges.filter (fun C => G.splitOf C = e), G.len C

/-- The support of the edge of the unrooted tree with split `e`: `1 - ∏ (1 - s)` over the edges of
the rooted tree with that split; `1 - (1 - s₁)(1 - s₂)` for the edge on which the root lies. -/
def splitSupport (e : Finset (Finset X)) : ℝ :=
  1 - ∏ C ∈ G.edges.filter (fun C => G.splitOf C = e), (1 - G.supp C)

/-- Two rootings of the same unrooted gene tree: the same leaves, the same splits, and on each split
the same merged length and support. -/
structure SameUnrooted (G' : GeneTreeData X) : Prop where
  leafSet_eq : G.leafSet = G'.leafSet
  splits_eq : G.splits = G'.splits
  splitLength_eq : ∀ e ∈ G.splits, G.splitLength e = G'.splitLength e
  splitSupport_eq : ∀ e ∈ G.splits, G.splitSupport e = G'.splitSupport e

variable {G}

/-- The trace on a subset `t` of `L` of the complement `L \ C` is `t \ (C ∩ t)`. -/
theorem sdiff_inter_eq_of_subset {L C t : Finset X} (ht : t ⊆ L) :
    (L \ C) ∩ t = t \ (C ∩ t) := by
  ext x
  simp only [mem_inter, mem_sdiff]
  constructor
  · rintro ⟨⟨-, hC⟩, hx⟩
    exact ⟨hx, fun h => hC h.1⟩
  · rintro ⟨hx, hC⟩
    exact ⟨⟨ht hx, fun h => hC ⟨h, hx⟩⟩, hx⟩

/-- For a quartet tree with taxa in `L_G`, if `L_G \ C` meets the taxa in a cherry then so does
`C`. -/
theorem inter_mem_of_sdiff_inter_mem {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet)
    {C : Finset X} (h : (G.leafSet \ C) ∩ s.taxa ∈ s.val) : C ∩ s.taxa ∈ s.val := by
  have h' := s.sdiff_mem h
  rwa [sdiff_inter_eq_of_subset hs, Finset.sdiff_sdiff_eq_self inter_subset_right] at h'

/-- The root cluster `L_G` meets the taxa of a quartet tree in `L_G` in all four taxa, never in a
cherry. -/
theorem ne_leafSet_of_inter_mem {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet) {C : Finset X}
    (hC : C ∩ s.taxa ∈ s.val) : C ≠ G.leafSet := by
  rintro rfl
  rw [inter_eq_right.2 hs] at hC
  have h2 := s.card_of_mem hC
  rw [s.card_taxa] at h2
  omega

/-- A product over the edges with a property that passes from `L_G \ C` to `C`, grouped by the
splits of the edges. -/
@[to_additive /-- A sum over the edges with a property that passes from `L_G \ C` to `C`, grouped
by the splits of the edges. -/]
theorem prod_filter_edges_eq_prod_splits {M : Type*} [CommMonoid M] (R : Finset X → Prop)
    [DecidablePred R] (hR : ∀ C ∈ G.edges, R (G.leafSet \ C) → R C) (f : Finset X → M) :
    ∏ C ∈ G.edges.filter R, f C =
      ∏ e ∈ G.splits.filter (fun e => ∃ D ∈ e, R D),
        ∏ C ∈ G.edges.filter (fun C => G.splitOf C = e), f C := by
  rw [← prod_fiberwise_of_maps_to (s := G.edges.filter R)
    (t := G.splits.filter (fun e => ∃ D ∈ e, R D)) (g := G.splitOf)]
  · refine prod_congr rfl fun e he => ?_
    rw [filter_filter]
    refine prod_congr (filter_congr fun C hC => ?_) fun _ _ => rfl
    refine ⟨fun h => h.2, ?_⟩
    rintro rfl
    obtain ⟨-, D, hD, hRD⟩ := mem_filter.1 he
    refine ⟨?_, rfl⟩
    rcases mem_insert.1 hD with rfl | hD
    · exact hRD
    · rw [mem_singleton] at hD
      subst hD
      exact hR C hC hRD
  · intro C hC
    obtain ⟨hC, hRC⟩ := mem_filter.1 hC
    exact mem_filter.2 ⟨mem_image_of_mem _ hC, C, mem_insert_self _ _, hRC⟩

/-- `δ_G` through the splits: the taxa are in `L_G` and a side of some split meets them in a
cherry. -/
theorem displays_iff_exists_split {s : QuartetTree X} :
    G.Displays s ↔ s.taxa ⊆ G.leafSet ∧ ∃ e ∈ G.splits, ∃ D ∈ e, D ∩ s.taxa ∈ s.val := by
  constructor
  · rintro ⟨hs, C, hC, hCs⟩
    exact ⟨hs, G.splitOf C,
      mem_image_of_mem _ (mem_erase.2 ⟨ne_leafSet_of_inter_mem hs hCs, hC⟩), C,
      mem_insert_self _ _, hCs⟩
  · rintro ⟨hs, e, he, D, hD, hDs⟩
    obtain ⟨C, hC, rfl⟩ := mem_image.1 he
    refine ⟨hs, C, mem_of_mem_erase hC, ?_⟩
    rcases mem_insert.1 hD with rfl | hD
    · exact hDs
    · rw [mem_singleton] at hD
      subst hD
      exact inter_mem_of_sdiff_inter_mem hs hDs

/-- On a quartet tree with taxa in `L_G`, the quartet support is a product over the splits with a
side meeting the taxa in a cherry. -/
theorem quartetSupportValue_eq_prod_splits {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet) :
    G.quartetSupportValue s =
      1 - ∏ e ∈ G.splits.filter (fun e => ∃ D ∈ e, D ∩ s.taxa ∈ s.val), (1 - G.splitSupport e) := by
  rw [quartetSupportValue, anchorPath, prod_filter_edges_eq_prod_splits
    (fun C => C ∩ s.taxa ∈ s.val) (fun _ _ h => inter_mem_of_sdiff_inter_mem hs h)]
  simp only [splitSupport, sub_sub_cancel]

/-- The length of the path between two taxa of `L_G` is a sum over the splits with a side meeting
them in one taxon. -/
theorem pairLength_eq_sum_splits {P : Finset X} (hP : P ⊆ G.leafSet) (hP2 : P.card = 2) :
    G.pairLength P =
      ∑ e ∈ G.splits.filter (fun e => ∃ D ∈ e, (D ∩ P).card = 1), G.splitLength e := by
  rw [pairLength, sum_filter_edges_eq_sum_splits (fun C => (C ∩ P).card = 1)]
  · rfl
  · intro C _ h
    rw [sdiff_inter_eq_of_subset hP, card_sdiff_of_subset inter_subset_right, hP2] at h
    have := card_le_card (inter_subset_right : C ∩ P ⊆ P)
    omega

/-- Two rootings of an unrooted gene tree give the same quartet support on the quartet trees with
taxa in the leaf set. -/
theorem SameUnrooted.quartetSupportValue_eq {G' : GeneTreeData X} (h : G.SameUnrooted G')
    {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet) :
    G.quartetSupportValue s = G'.quartetSupportValue s := by
  rw [quartetSupportValue_eq_prod_splits hs,
    quartetSupportValue_eq_prod_splits (h.leafSet_eq ▸ hs), ← h.splits_eq]
  congr 1
  exact prod_congr rfl fun e he => by rw [h.splitSupport_eq e (mem_filter.1 he).1]

/-- Two rootings of an unrooted gene tree give the same `l_G(a, b) + l_G(c, d)` on the quartet
trees with taxa in the leaf set. -/
theorem SameUnrooted.cherryLength_eq {G' : GeneTreeData X} (h : G.SameUnrooted G')
    {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet) :
    G.cherryLength s = G'.cherryLength s := by
  refine sum_congr rfl fun P hP => ?_
  have hPL : P ⊆ G.leafSet := (s.subset_taxa hP).trans hs
  rw [pairLength_eq_sum_splits hPL (s.card_of_mem hP),
    pairLength_eq_sum_splits (h.leafSet_eq ▸ hPL) (s.card_of_mem hP), ← h.splits_eq]
  exact sum_congr rfl fun e he => h.splitLength_eq e (mem_filter.1 he).1

/-- `δ_G` depends only on the unrooted gene tree. -/
theorem displays_iff_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G')
    (s : QuartetTree X) : G.Displays s ↔ G'.Displays s := by
  rw [displays_iff_exists_split, displays_iff_exists_split, h.leafSet_eq, h.splits_eq]

/-- The unweighted weight (2) depends only on the unrooted gene tree. -/
theorem weightUnweighted_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightUnweighted = G'.weightUnweighted := by
  funext s
  simp only [weightUnweighted, delta, displays_iff_of_sameUnrooted h s]

/-- The support weight (3) depends only on the unrooted gene tree with its supports. -/
theorem weightSupport_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightSupport = G'.weightSupport := by
  funext s
  simp only [weightSupport, delta]
  by_cases hd : G.Displays s
  · rw [ite_eq_left hd, ite_eq_left ((displays_iff_of_sameUnrooted h s).1 hd),
      h.quartetSupportValue_eq hd.1]
  · rw [ite_eq_right hd, ite_eq_right (mt (displays_iff_of_sameUnrooted h s).2 hd), mul_zero, mul_zero]

/-- The length weight (4) depends only on the unrooted gene tree with its lengths. -/
theorem weightLength_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightLength = G'.weightLength := by
  funext s
  simp only [weightLength, delta]
  by_cases hd : G.Displays s
  · rw [ite_eq_left hd, ite_eq_left ((displays_iff_of_sameUnrooted h s).1 hd), h.cherryLength_eq hd.1]
  · rw [ite_eq_right hd, ite_eq_right (mt (displays_iff_of_sameUnrooted h s).2 hd), mul_zero, mul_zero]

/-- The hybrid weight (5) depends only on the unrooted gene tree with its lengths and supports. -/
theorem weightHybrid_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightHybrid = G'.weightHybrid := by
  funext s
  simp only [weightHybrid, delta]
  by_cases hd : G.Displays s
  · rw [ite_eq_left hd, ite_eq_left ((displays_iff_of_sameUnrooted h s).1 hd),
      h.quartetSupportValue_eq hd.1, h.cherryLength_eq hd.1]
  · rw [ite_eq_right hd, ite_eq_right (mt (displays_iff_of_sameUnrooted h s).2 hd), mul_zero, mul_zero]

/-- All the weights vanish on a quartet tree whose taxa are not all leaves of the gene tree. -/
theorem weightHybrid_eq_zero_of_not_subset {s : QuartetTree X} (hs : ¬ s.taxa ⊆ G.leafSet) :
    G.weightHybrid s = 0 := by
  rw [weightHybrid, delta, ite_eq_right fun hd => hs hd.1, mul_zero]

end Unrooted

/-! ### The anchors of a quartet -/

section Anchors

variable [DecidableEq X] (G : GeneTreeData X)

/-- The node with cluster `U` lies on the path `P_G(x, y)` between the leaves `x` and `y`: it lies
above exactly one of them, or it is their most recent common ancestor (it contains both and none of
the clusters strictly inside it does). -/
def OnLeafPath (U : Finset X) (x y : X) : Prop :=
  U ∈ G.tree.clusters ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U) ∨
    (x ∈ U ∧ y ∈ U ∧ ∀ V ∈ G.tree.clusters, V ⊂ U → ¬ (x ∈ V ∧ y ∈ V)))

/-- The edges on the path between the nodes with clusters `U` and `V`: those above exactly one of
them. -/
def pathEdges (U V : Finset X) : Finset (Finset X) :=
  G.edges.filter fun C => (U ⊆ C ∧ ¬ V ⊆ C) ∨ (V ⊆ C ∧ ¬ U ⊆ C)

variable {G}

omit [DecidableEq X] in
/-- The clusters of a gene tree with distinct leaf labels are pairwise nested or disjoint. -/
theorem clusters_nested_or_disjoint [DecidableEq X] {t : GeneTree X} (ht : t.leaves.Nodup) :
    ∀ C ∈ t.clusters, ∀ D ∈ t.clusters, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  induction t with
  | leaf x =>
    intro C hC D hD
    rw [GeneTree.clusters, mem_singleton] at hC hD
    rw [hC, hD]
    exact Or.inl subset_rfl
  | node l r ihl ihr =>
    rw [GeneTree.leaves, List.nodup_append] at ht
    obtain ⟨hl, hr, hlr⟩ := ht
    have hdisj : Disjoint l.leafSet r.leafSet := disjoint_left.2 fun x hxl hxr =>
      hlr x (GeneTree.mem_leafSet.1 hxl) x (GeneTree.mem_leafSet.1 hxr) rfl
    have hsub : ∀ C ∈ (GeneTree.node l r).clusters, C ⊆ l.leafSet ∪ r.leafSet := fun C hC => by
      have := GeneTree.subset_leafSet_of_mem_clusters hC
      rwa [GeneTree.leafSet_node] at this
    intro C hC D hD
    have hC' := hC
    have hD' := hD
    rw [GeneTree.clusters, mem_insert, mem_union] at hC' hD'
    rcases hC' with rfl | hCl | hCr
    · exact Or.inr (Or.inl (hsub D hD))
    · rcases hD' with rfl | hDl | hDr
      · exact Or.inl (hsub C hC)
      · exact ihl hl C hCl D hDl
      · exact Or.inr (Or.inr (hdisj.mono (GeneTree.subset_leafSet_of_mem_clusters hCl)
          (GeneTree.subset_leafSet_of_mem_clusters hDr)))
    · rcases hD' with rfl | hDl | hDr
      · exact Or.inl (hsub C hC)
      · exact Or.inr (Or.inr (hdisj.symm.mono (GeneTree.subset_leafSet_of_mem_clusters hCr)
          (GeneTree.subset_leafSet_of_mem_clusters hDl)))
      · exact ihr hr C hCr D hDr

/-- A node on the path between two leaves lies above one of them. -/
theorem OnLeafPath.mem_or {U : Finset X} {x y : X} (h : G.OnLeafPath U x y) : x ∈ U ∨ y ∈ U := by
  rcases h.2 with h | h | h
  exacts [Or.inl h.1, Or.inr h.1, Or.inl h.1]

/-- A node on the path between two leaves, above both, is their most recent common ancestor. -/
theorem OnLeafPath.minimal {U : Finset X} {x y : X} (h : G.OnLeafPath U x y) (hx : x ∈ U)
    (hy : y ∈ U) : ∀ W ∈ G.tree.clusters, W ⊂ U → ¬ (x ∈ W ∧ y ∈ W) := by
  rcases h.2 with h | h | h
  exacts [absurd hy h.2, absurd hx h.2, h.2.2]

/-- Lying on the path between two leaves is symmetric in the two leaves. -/
theorem OnLeafPath.symm {U : Finset X} {x y : X} (h : G.OnLeafPath U x y) : G.OnLeafPath U y x := by
  obtain ⟨hU, h | h | ⟨hx, hy, hmin⟩⟩ := h
  exacts [⟨hU, Or.inr (Or.inl h)⟩, ⟨hU, Or.inl h⟩,
    ⟨hU, Or.inr (Or.inr ⟨hy, hx, fun V hV hVU hm => hmin V hV hVU ⟨hm.2, hm.1⟩⟩)⟩]

/-- The case `{a, b}` of `anchorPath_eq_pathEdges`, for a cluster `C`. -/
theorem cherry_iff_pathEdges_of_cherry_ab
    (hlam : ∀ C ∈ G.tree.clusters, ∀ D ∈ G.tree.clusters, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)
    {a b c d : X} {D : Finset X} (hD : D ∈ G.tree.clusters) (haD : a ∈ D) (hbD : b ∈ D)
    (hcD : c ∉ D) (hdD : d ∉ D) {U V : Finset X}
    (hU : G.OnLeafPath U a b ∧ G.OnLeafPath U a c ∧ G.OnLeafPath U b c)
    (hV : G.OnLeafPath V b c ∧ G.OnLeafPath V b d ∧ G.OnLeafPath V c d) {C : Finset X}
    (hC : C ∈ G.tree.clusters) :
    ((a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨ (c ∈ C ∧ d ∈ C ∧ a ∉ C ∧ b ∉ C)) ↔
      ((U ⊆ C ∧ ¬ V ⊆ C) ∨ (V ⊆ C ∧ ¬ U ⊆ C)) := by
  obtain ⟨hUab, hUac, hUbc⟩ := hU
  obtain ⟨hVbc, hVbd, hVcd⟩ := hV
  have hUcl := hUab.1
  have hVcl := hVbc.1
  -- `U` meets `{a, b, c, d}` in `{a, b}` and is the smallest cluster containing `a` and `b`
  have hcU : c ∉ U := by
    intro hcU
    rcases hlam U hUcl D hD with hUD | hDU | hdisj
    · exact hcD (hUD hcU)
    · have hDU' : D ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hDU, by rintro rfl; exact hcD hcU⟩
      exact hUab.minimal (hDU haD) (hDU hbD) D hD hDU' ⟨haD, hbD⟩
    · rcases hUab.mem_or with h | h
      · exact disjoint_left.1 hdisj h haD
      · exact disjoint_left.1 hdisj h hbD
  have haU : a ∈ U := hUac.mem_or.resolve_right hcU
  have hbU : b ∈ U := hUbc.mem_or.resolve_right hcU
  have hU_sub : ∀ W ∈ G.tree.clusters, a ∈ W → b ∈ W → U ⊆ W := by
    intro W hW haW hbW
    rcases hlam U hUcl W hW with h | h | h
    · exact h
    · by_cases hWU : W = U
      · exact hWU ▸ subset_rfl
      · exact absurd ⟨haW, hbW⟩
          (hUab.minimal haU hbU W hW (Finset.ssubset_iff_subset_ne.2 ⟨h, hWU⟩))
    · exact absurd haW (disjoint_left.1 h haU)
  have hdU : d ∉ U := fun h => hdD (hU_sub D hD haD hbD h)
  -- a cluster containing `b` and another leaf of `V` but not `V` is impossible
  have hV_not : ∀ x, G.OnLeafPath V b x → b ∈ C → x ∈ C → ¬ V ⊆ C → False := by
    intro x hVbx hbC hxC hVC
    rcases hlam V hVcl C hC with h | h | h
    · exact hVC h
    · by_cases hCV : C = V
      · exact hVC (hCV ▸ subset_rfl)
      · exact hVbx.minimal (h hbC) (h hxC) C hC (Finset.ssubset_iff_subset_ne.2 ⟨h, hCV⟩)
          ⟨hbC, hxC⟩
    · rcases hVbx.mem_or with hv | hv
      · exact disjoint_left.1 h hv hbC
      · exact disjoint_left.1 h hv hxC
  constructor
  · rintro (⟨haC, hbC, hcC, hdC⟩ | ⟨hcC, hdC, haC, -⟩)
    · refine Or.inl ⟨hU_sub C hC haC hbC, fun hVC => ?_⟩
      rcases hVcd.mem_or with h | h
      · exact hcC (hVC h)
      · exact hdC (hVC h)
    · refine Or.inr ⟨?_, fun hUC => haC (hUC haU)⟩
      rcases hlam V hVcl C hC with h | h | h
      · exact h
      · by_cases hCV : C = V
        · exact hCV ▸ subset_rfl
        · exact absurd ⟨hcC, hdC⟩ (hVcd.minimal (h hcC) (h hdC) C hC
            (Finset.ssubset_iff_subset_ne.2 ⟨h, hCV⟩))
      · exfalso
        rcases hVcd.mem_or with hv | hv
        · exact disjoint_left.1 h hv hcC
        · exact disjoint_left.1 h hv hdC
  · rintro (⟨hUC, hVC⟩ | ⟨hVC, hUC⟩)
    · have hbC := hUC hbU
      exact Or.inl ⟨hUC haU, hbC, fun hcC => hV_not c hVbc hbC hcC hVC,
        fun hdC => hV_not d hVbd hbC hdC hVC⟩
    · rcases hlam U hUcl C hC with h | h | h
      · exact absurd h hUC
      · exfalso
        rcases hVcd.mem_or with hv | hv
        · exact hcU (h (hVC hv))
        · exact hdU (h (hVC hv))
      · have haC : a ∉ C := disjoint_left.1 h haU
        have hbC : b ∉ C := disjoint_left.1 h hbU
        have hbV : b ∉ V := fun hb => hbC (hVC hb)
        exact Or.inr ⟨hVC (hVbc.mem_or.resolve_left hbV), hVC (hVbd.mem_or.resolve_left hbV),
          haC, hbC⟩

/-- The trace of a set on four distinct taxa is the pair of the first two exactly when it contains
these and not the other two. -/
theorem inter_four_eq_pair_iff {C : Finset X} {x y z t : X} (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) :
    C ∩ {x, y, z, t} = {x, y} ↔ x ∈ C ∧ y ∈ C ∧ z ∉ C ∧ t ∉ C := by
  constructor
  · intro h
    have hm : ∀ u, u ∈ C ∩ {x, y, z, t} ↔ u ∈ ({x, y} : Finset X) := fun u => by rw [h]
    simp only [mem_inter, mem_insert, mem_singleton] at hm
    refine ⟨((hm x).2 (Or.inl rfl)).1, ((hm y).2 (Or.inr rfl)).1, fun hz => ?_, fun ht => ?_⟩
    · rcases (hm z).1 ⟨hz, Or.inr (Or.inr (Or.inl rfl))⟩ with h | h
      exacts [hxz h.symm, hyz h.symm]
    · rcases (hm t).1 ⟨ht, Or.inr (Or.inr (Or.inr rfl))⟩ with h | h
      exacts [hxt h.symm, hyt h.symm]
  · rintro ⟨hx, hy, hz, ht⟩
    ext u
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hu, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hu hz
      · exact absurd hu ht
    · rintro (rfl | rfl)
      · exact ⟨hx, Or.inl rfl⟩
      · exact ⟨hy, Or.inr (Or.inl rfl)⟩

variable [Fintype X]

set_option linter.unusedSectionVars false in
/-- `P_G(Q)` is the path between the anchors: for `G↾{a, b, c, d} = ab|cd`, `anchorPath` is the set
of the edges between the node on `P_G(a, b) ∩ P_G(a, c) ∩ P_G(b, c)` and the node on
`P_G(b, c) ∩ P_G(b, d) ∩ P_G(c, d)`. -/
theorem anchorPath_eq_pathEdges (hG : G.tree.leaves.Nodup) {a b c d : X}
    (h : ({a, b, c, d} : Finset X).card = 4) (hs : G.Displays (quartetTree a b c d h))
    {U V : Finset X} (hU : G.OnLeafPath U a b ∧ G.OnLeafPath U a c ∧ G.OnLeafPath U b c)
    (hV : G.OnLeafPath V b c ∧ G.OnLeafPath V b d ∧ G.OnLeafPath V c d) :
    G.anchorPath (quartetTree a b c d h) = G.pathEdges U V := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
  have hlam := clusters_nested_or_disjoint hG
  have hq : ({a, b, c, d} : Finset X) = {c, d, a, b} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have hmem : ∀ C : Finset X, C ∩ (quartetTree a b c d h).taxa ∈ (quartetTree a b c d h).val ↔
      ((a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨ (c ∈ C ∧ d ∈ C ∧ a ∉ C ∧ b ∉ C)) := fun C => by
    rw [quartetTree_taxa, quartetTree_val, mem_insert, mem_singleton,
      inter_four_eq_pair_iff hac had hbc hbd, hq,
      inter_four_eq_pair_iff hac.symm hbc.symm had.symm hbd.symm]
  obtain ⟨-, D, hD, hDs⟩ := hs
  rw [hmem] at hDs
  refine filter_congr fun C hC => ?_
  rw [hmem]
  have hC' := mem_of_mem_erase hC
  rcases hDs with ⟨haD, hbD, hcD, hdD⟩ | ⟨hcD, hdD, haD, hbD⟩
  · exact cherry_iff_pathEdges_of_cherry_ab hlam hD haD hbD hcD hdD hU hV hC'
  · have := cherry_iff_pathEdges_of_cherry_ab hlam hD hdD hcD hbD haD
      ⟨hV.2.2.symm, hV.2.1.symm, hV.1.symm⟩ ⟨hU.2.2.symm, hU.2.1.symm, hU.1.symm⟩ hC'
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact (this.1 (Or.inr ⟨h2, h1, h4, h3⟩)).symm
      · exact (this.1 (Or.inl ⟨h2, h1, h4, h3⟩)).symm
    · intro h'
      rcases this.2 h'.symm with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h2, h1, h4, h3⟩
      · exact Or.inl ⟨h2, h1, h4, h3⟩

end Anchors

/-! ### The four weightings as hybrid weights -/

section Special

variable [DecidableEq X] (G : GeneTreeData X)

/-- The gene tree with all lengths `0`. -/
def withLengthZero : GeneTreeData X := { G with len := fun _ => 0 }

/-- The gene tree with all supports `1`. -/
def withSupportOne : GeneTreeData X := { G with supp := fun _ => 1 }

/-- **The support weight is a hybrid weight** (`hybrid:special`): with all lengths `0`, the hybrid
weight (5) is the support weight (3). -/
theorem weightHybrid_withLengthZero : G.withLengthZero.weightHybrid = G.weightSupport := by
  funext s
  have h0 : G.withLengthZero.cherryLength s = 0 := by
    simp [cherryLength, pairLength, withLengthZero]
  rw [weightHybrid, h0, neg_zero, Real.exp_zero, mul_one]
  rfl

/-- A displayed quartet tree has a nonempty path between its anchors: the cluster meeting its taxa
in a cherry is an edge. -/
theorem anchorPath_nonempty {s : QuartetTree X} (hs : G.Displays s) : (G.anchorPath s).Nonempty := by
  obtain ⟨hsub, C, hC, hCs⟩ := hs
  exact ⟨C, mem_filter.2 ⟨mem_erase.2 ⟨ne_leafSet_of_inter_mem hsub hCs, hC⟩, hCs⟩⟩

/-- **The length weight is a hybrid weight** (`hybrid:special`): with all supports `1`, the hybrid
weight (5) is the length weight (4). A displayed quartet has a nonempty path between its anchors, so
`1 - ∏_{P_G(Q)} (1 - 1) = 1`. -/
theorem weightHybrid_withSupportOne : G.withSupportOne.weightHybrid = G.weightLength := by
  funext s
  rw [weightHybrid, weightLength]
  by_cases hd : G.Displays s
  · have h1 : G.withSupportOne.quartetSupportValue s = 1 := by
      obtain ⟨C, hC⟩ := G.anchorPath_nonempty hd
      rw [quartetSupportValue, sub_eq_self]
      exact prod_eq_zero (i := C) hC (sub_self 1)
    rw [h1, one_mul]
    rfl
  · have h0 : G.withSupportOne.delta s = 0 := ite_eq_right hd
    rw [h0, mul_zero, delta, ite_eq_right hd, mul_zero]

/-- **The unweighted weight is a hybrid weight** (`hybrid:special`): with all lengths `0` and all
supports `1`, the hybrid weight (5) is `δ_G`, the weight (2). -/
theorem weightHybrid_withLengthZero_withSupportOne :
    G.withLengthZero.withSupportOne.weightHybrid = G.weightUnweighted := by
  rw [weightHybrid_withSupportOne]
  funext s
  have h0 : G.withLengthZero.cherryLength s = 0 := by
    simp [cherryLength, pairLength, withLengthZero]
  rw [weightLength, h0, neg_zero, Real.exp_zero, one_mul]
  rfl

end Special

end GeneTreeData

/-! ### Tripartition weights -/

section Tripartition

variable [Fintype X] [DecidableEq X]

/-- `w(xy|zt)`, the weight of the quartet tree with cherries `{x, y}` and `{z, t}`; `0` when the
four taxa are not distinct. -/
def quartetWeight (w : QuartetTree X → ℝ) (x y z t : X) : ℝ :=
  if h : ({x, y, z, t} : Finset X).card = 4 then w (quartetTree x y z t h) else 0

/-- **The tripartition weight** (`eq:W-tri`). For a weighting `w` that vanishes on the quartet trees
whose taxa are not all in `L` (the leaves `L_G` of a gene tree,
`weightHybrid_eq_zero_of_not_subset`), and pairwise disjoint parts, the total weight
`tripartitionWeight w A B C` of the quartet trees anchored at the tripartition `A|B|C` is
`W(A|B|C, G) = (1/2) Σ_{a ∈ A ∩ L, b ∈ B ∩ L, c ∈ C ∩ L} (s_A + s_B + s_C)` with
`s_A = Σ_{d ∈ A ∩ L - a} w(ad|bc)`, `s_B = Σ_{d ∈ B ∩ L - b} w(bd|ac)` and
`s_C = Σ_{d ∈ C ∩ L - c} w(cd|ab)`. -/
theorem tripartitionWeight_eq_half_sum (w : QuartetTree X → ℝ) (L : Finset X)
    (hw : ∀ s : QuartetTree X, ¬ s.taxa ⊆ L → w s = 0) {A B C : Finset X} (hAB : Disjoint A B)
    (hBC : Disjoint B C) (hAC : Disjoint A C) :
    tripartitionWeight w A B C = (1 / 2) * ∑ a ∈ A ∩ L, ∑ b ∈ B ∩ L, ∑ c ∈ C ∩ L,
      (∑ d ∈ (A ∩ L).erase a, quartetWeight w a d b c +
        ∑ d ∈ (B ∩ L).erase b, quartetWeight w b d a c +
        ∑ d ∈ (C ∩ L).erase c, quartetWeight w c d a b) := by
  sorry

/-- **The score as a sum over the nodes** (`eq:W-tri`): for a binary rooted tree `H` with children
`l U`, `r U` at each internal node, `W(S, 𝒢) = (1/2) Σ_{A|B|C ∈ T_S} Σ_G W(A|B|C, G)`, the
tripartitions of the internal nodes of the unrooted tree `S` of `H` being `l U | r U | Uᶜ`. -/
theorem two_mul_score_eq_sum_tripartitionWeight (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ}
    (𝒢 : Fin k → GeneTreeData X) {H : Finset (Finset X)} (hH : IsHierarchy H)
    {l r : Finset X → Finset X}
    (hlr : ∀ U ∈ H, 2 ≤ U.card → l U ≠ r U ∧ childClusters H U = {l U, r U}) :
    2 * score w 𝒢 (unroot H) =
      ∑ U ∈ H.filter (fun U => 2 ≤ U.card ∧ U ≠ univ),
        ∑ g, tripartitionWeight (w (𝒢 g)) (l U) (r U) Uᶜ := by
  rw [score, mul_sum]
  simp_rw [two_mul_quartetSupport_eq_sum_tripartitionWeight hH _ hlr]
  exact sum_comm

end Tripartition

end Wastral
