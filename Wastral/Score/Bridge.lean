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

/-- If `L_G \ C` meets the taxa (in `L_G`) of a quartet tree in a cherry, then so does `C`. -/
theorem inter_mem_of_sdiff_inter_mem {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet)
    {C : Finset X} (h : (G.leafSet \ C) ∩ s.taxa ∈ s.val) : C ∩ s.taxa ∈ s.val := by
  have h' := s.sdiff_mem h
  rwa [sdiff_inter_eq_of_subset hs, Finset.sdiff_sdiff_eq_self inter_subset_right] at h'

/-- A set meeting the taxa (in `L_G`) of a quartet tree in a cherry is not `L_G`. -/
theorem ne_leafSet_of_inter_mem {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet) {C : Finset X}
    (hC : C ∩ s.taxa ∈ s.val) : C ≠ G.leafSet := by
  rintro rfl
  rw [inter_eq_right.2 hs] at hC
  have h2 := s.card_of_mem hC
  rw [s.card_taxa] at h2
  omega

/-- A product over the edges `C` with a property implied by that of `L_G \ C`, grouped by split. -/
@[to_additive /-- A sum over the edges `C` with a property implied by that of `L_G \ C`, grouped
by split. -/]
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

/-- `δ_G(s) = 1` iff the taxa are in `L_G` and a side of some split meets them in a cherry. -/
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

/-- The quartet support of a quartet tree with taxa in `L_G`, as a product over the splits. -/
theorem quartetSupportValue_eq_prod_splits {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet) :
    G.quartetSupportValue s =
      1 - ∏ e ∈ G.splits.filter (fun e => ∃ D ∈ e, D ∩ s.taxa ∈ s.val), (1 - G.splitSupport e) := by
  rw [quartetSupportValue, anchorPath, prod_filter_edges_eq_prod_splits
    (fun C => C ∩ s.taxa ∈ s.val) (fun _ _ h => inter_mem_of_sdiff_inter_mem hs h)]
  simp only [splitSupport, sub_sub_cancel]

/-- The length of the path between two taxa of `L_G`, as a sum over the splits. -/
theorem pairLength_eq_sum_splits {P : Finset X} (hP : P ⊆ G.leafSet) (hP2 : P.card = 2) :
    G.pairLength P =
      ∑ e ∈ G.splits.filter (fun e => ∃ D ∈ e, (D ∩ P).card = 1), G.splitLength e := by
  rw [pairLength, sum_filter_edges_eq_sum_splits (fun C => (C ∩ P).card = 1)]
  · rfl
  · intro C _ h
    rw [sdiff_inter_eq_of_subset hP, card_sdiff_of_subset inter_subset_right, hP2] at h
    have := card_le_card (inter_subset_right : C ∩ P ⊆ P)
    omega

/-- Two rootings of an unrooted gene tree give the same quartet support on taxa in `L_G`. -/
theorem SameUnrooted.quartetSupportValue_eq {G' : GeneTreeData X} (h : G.SameUnrooted G')
    {s : QuartetTree X} (hs : s.taxa ⊆ G.leafSet) :
    G.quartetSupportValue s = G'.quartetSupportValue s := by
  rw [quartetSupportValue_eq_prod_splits hs,
    quartetSupportValue_eq_prod_splits (h.leafSet_eq ▸ hs), ← h.splits_eq]
  congr 1
  exact prod_congr rfl fun e he => by rw [h.splitSupport_eq e (mem_filter.1 he).1]

/-- Two rootings of an unrooted gene tree give the same `l_G(a, b) + l_G(c, d)` on taxa in `L_G`. -/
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
  · rw [ite_eq_right hd, ite_eq_right (mt (displays_iff_of_sameUnrooted h s).2 hd), mul_zero,
      mul_zero]

/-- The length weight (4) depends only on the unrooted gene tree with its lengths. -/
theorem weightLength_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightLength = G'.weightLength := by
  funext s
  simp only [weightLength, delta]
  by_cases hd : G.Displays s
  · rw [ite_eq_left hd, ite_eq_left ((displays_iff_of_sameUnrooted h s).1 hd),
      h.cherryLength_eq hd.1]
  · rw [ite_eq_right hd, ite_eq_right (mt (displays_iff_of_sameUnrooted h s).2 hd), mul_zero,
      mul_zero]

/-- The hybrid weight (5) depends only on the unrooted gene tree with its lengths and supports. -/
theorem weightHybrid_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightHybrid = G'.weightHybrid := by
  funext s
  simp only [weightHybrid, delta]
  by_cases hd : G.Displays s
  · rw [ite_eq_left hd, ite_eq_left ((displays_iff_of_sameUnrooted h s).1 hd),
      h.quartetSupportValue_eq hd.1, h.cherryLength_eq hd.1]
  · rw [ite_eq_right hd, ite_eq_right (mt (displays_iff_of_sameUnrooted h s).2 hd), mul_zero,
      mul_zero]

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
  -- a cluster containing `b` and a leaf `x` with `V` on the path between them contains `V`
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

/-- `C ∩ {x, y, z, t} = {x, y}` iff `x, y ∈ C` and `z, t ∉ C`, for `x, y` other than `z, t`. -/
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
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four h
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

/-- A displayed quartet tree has a nonempty path between its anchors. -/
theorem anchorPath_nonempty {s : QuartetTree X} (hs : G.Displays s) :
    (G.anchorPath s).Nonempty := by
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

/-- `w(xy|zt)`, for disjoint pairs, is the total weight of the quartet trees with these cherries. -/
theorem quartetWeight_eq_sum (w : QuartetTree X → ℝ) {x y z t : X} (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) :
    quartetWeight w x y z t = ∑ s : QuartetTree X,
      if ({x, y} : Finset X) ∈ s.val ∧ ({z, t} : Finset X) ∈ s.val then w s else 0 := by
  unfold quartetWeight
  split_ifs with h
  · rw [sum_eq_single (quartetTree x y z t h)]
    · rw [ite_eq_left]
      simp
    · intro s _ hne
      refine ite_eq_right fun ⟨h1, h2⟩ => hne ?_
      refine QuartetTree.eq_of_taxa_eq_of_mem ?_ h1 (by simp)
      rw [quartetTree_taxa]
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact s.subset_taxa h1 (mem_insert_self _ _)
        · exact s.subset_taxa h1 (mem_insert_of_mem (mem_singleton_self _))
        · exact s.subset_taxa h2 (mem_insert_self _ _)
        · exact s.subset_taxa h2 (mem_insert_of_mem (mem_singleton_self _))
      · rw [s.card_taxa, h]
    · exact fun hnot => absurd (mem_univ _) hnot
  · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
    rintro ⟨h1, h2⟩
    apply h
    have hxy : x ≠ y := by
      rintro rfl
      have := s.card_of_mem h1
      rw [pair_eq_singleton, card_singleton] at this
      omega
    have hzt : z ≠ t := by
      rintro rfl
      have := s.card_of_mem h2
      rw [pair_eq_singleton, card_singleton] at this
      omega
    rw [card_insert_of_notMem (by simp [hxy, hxz, hxt]),
      card_insert_of_notMem (by simp [hyz, hyt]), card_pair hzt]

omit [Fintype X] in
/-- For disjoint `P, Q, R`, the taxa in each part of a quartet tree `pq|·` split by `P, Q, R`. -/
theorem taxa_inter_of_cherry_of_disjoint {P Q R : Finset X} (hPQ : Disjoint P Q)
    (hQR : Disjoint Q R) (hPR : Disjoint P R) {s : QuartetTree X} {p q : X} (hp : p ∈ P)
    (hq : q ∈ Q) (hpq : ({p, q} : Finset X) ∈ s.val) (hR : s.taxa \ {p, q} ⊆ R) :
    s.taxa ∩ P = {p} ∧ s.taxa ∩ Q = {q} ∧ s.taxa ∩ R = s.taxa \ {p, q} := by
  have hpt : p ∈ s.taxa := s.subset_taxa hpq (mem_insert_self _ _)
  have hqt : q ∈ s.taxa := s.subset_taxa hpq (mem_insert_of_mem (mem_singleton_self _))
  have hout : ∀ x ∈ s.taxa, x ≠ p → x ≠ q → x ∈ R := fun x hx h1 h2 =>
    hR (mem_sdiff.2 ⟨hx, by simp [h1, h2]⟩)
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx, hxP⟩
      by_contra hxp
      by_cases hxq : x = q
      · subst hxq
        exact disjoint_left.1 hPQ hxP hq
      · exact disjoint_left.1 hPR hxP (hout x hx hxp hxq)
    · rintro rfl
      exact ⟨hpt, hp⟩
  · ext x
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx, hxQ⟩
      by_contra hxq
      by_cases hxp : x = p
      · subst hxp
        exact disjoint_left.1 hPQ hp hxQ
      · exact disjoint_left.1 hQR hxQ (hout x hx hxp hxq)
    · rintro rfl
      exact ⟨hqt, hq⟩
  · ext x
    simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨hx, hxR⟩
      refine ⟨hx, ?_, ?_⟩
      · rintro rfl
        exact disjoint_left.1 hPR hp hxR
      · rintro rfl
        exact disjoint_left.1 hQR hq hxR
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, hout x hx h1 h2⟩

omit [Fintype X] in
/-- For disjoint parts, a quartet tree split by `P, Q, R` has one taxon in `Q` and two in `R`. -/
theorem card_taxa_inter_of_isSplitBy {P Q R : Finset X} (hPQ : Disjoint P Q) (hQR : Disjoint Q R)
    (hPR : Disjoint P R) {s : QuartetTree X} (h : IsSplitBy P Q R s) :
    (s.taxa ∩ Q).card = 1 ∧ (s.taxa ∩ R).card = 2 := by
  obtain ⟨p, hp, q, hq, hpq, hR⟩ := h
  obtain ⟨-, hQ', hR'⟩ := taxa_inter_of_cherry_of_disjoint hPQ hQR hPR hp hq hpq hR
  rw [hQ', hR', card_singleton, card_sdiff_of_subset (s.subset_taxa hpq), s.card_taxa,
    s.card_of_mem hpq]
  exact ⟨rfl, rfl⟩

omit [Fintype X] in
/-- For a quartet tree with taxa in `L`, splitting by `P, Q, R` or by their traces on `L` agree. -/
theorem isSplitBy_inter_iff {L P Q R : Finset X} {s : QuartetTree X} (hL : s.taxa ⊆ L) :
    IsSplitBy (P ∩ L) (Q ∩ L) (R ∩ L) s ↔ IsSplitBy P Q R s := by
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hR⟩
    exact ⟨p, (mem_inter.1 hp).1, q, (mem_inter.1 hq).1, hpq, hR.trans inter_subset_left⟩
  · rintro ⟨p, hp, q, hq, hpq, hR⟩
    exact ⟨p, mem_inter.2 ⟨hp, hL (s.subset_taxa hpq (mem_insert_self _ _))⟩, q,
      mem_inter.2 ⟨hq, hL (s.subset_taxa hpq (mem_insert_of_mem (mem_singleton_self _)))⟩, hpq,
      subset_inter hR (sdiff_subset.trans hL)⟩

omit [Fintype X] in
/-- For disjoint `P, Q, R`, the number of `(p, q, r, d) ∈ P × Q × R × P` with `s = pd|qr`. -/
theorem card_filter_cherries_eq {P Q R : Finset X} (hPQ : Disjoint P Q) (hQR : Disjoint Q R)
    (hPR : Disjoint P R) (s : QuartetTree X) :
    ((P ×ˢ (Q ×ˢ (R ×ˢ P))).filter (fun x => ({x.1, x.2.2.2} : Finset X) ∈ s.val ∧
      ({x.2.1, x.2.2.1} : Finset X) ∈ s.val)).card = if IsSplitBy Q R P s then 2 else 0 := by
  split_ifs with h
  · obtain ⟨q0, hq0, r0, hr0, h1, h2⟩ := h
    obtain ⟨hQ', hR', hP'⟩ := taxa_inter_of_cherry_of_disjoint hQR hPR.symm hPQ.symm hq0 hr0 h1 h2
    have hE := s.sdiff_mem h1
    obtain ⟨p0, d0, hpd, hE'⟩ := card_eq_two.1 (s.card_of_mem hE)
    rw [hE'] at hE h2 hP'
    have hp0 : p0 ∈ P := h2 (mem_insert_self _ _)
    have hd0 : d0 ∈ P := h2 (mem_insert_of_mem (mem_singleton_self _))
    rw [card_eq_two]
    refine ⟨(p0, q0, r0, d0), (d0, q0, r0, p0), by simp [hpd], ?_⟩
    ext ⟨p, q, r, d⟩
    simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp, hq, hr, hd⟩, hpd', hqr'⟩
      have hmem : ∀ {x : X} {B : Finset X}, B ∈ s.val → x ∈ B → x ∈ s.taxa :=
        fun hB hx => s.subset_taxa hB hx
      have hqq : q = q0 := by
        have : q ∈ s.taxa ∩ Q := mem_inter.2 ⟨hmem hqr' (mem_insert_self _ _), hq⟩
        rwa [hQ', mem_singleton] at this
      have hrr : r = r0 := by
        have : r ∈ s.taxa ∩ R :=
          mem_inter.2 ⟨hmem hqr' (mem_insert_of_mem (mem_singleton_self _)), hr⟩
        rwa [hR', mem_singleton] at this
      have hpP : p ∈ ({p0, d0} : Finset X) := by
        rw [← hP']
        exact mem_inter.2 ⟨hmem hpd' (mem_insert_self _ _), hp⟩
      have hdP : d ∈ ({p0, d0} : Finset X) := by
        rw [← hP']
        exact mem_inter.2 ⟨hmem hpd' (mem_insert_of_mem (mem_singleton_self _)), hd⟩
      have hpd2 : p ≠ d := by
        rintro rfl
        have := s.card_of_mem hpd'
        rw [pair_eq_singleton, card_singleton] at this
        omega
      simp only [mem_insert, mem_singleton] at hpP hdP
      rcases hpP with rfl | rfl <;> rcases hdP with rfl | rfl
      · exact absurd rfl hpd2
      · exact Or.inl ⟨rfl, hqq, hrr, rfl⟩
      · exact Or.inr ⟨rfl, hqq, hrr, rfl⟩
      · exact absurd rfl hpd2
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · exact ⟨⟨hp0, hq0, hr0, hd0⟩, hE, h1⟩
      · exact ⟨⟨hd0, hq0, hr0, hp0⟩, by rw [pair_comm]; exact hE, h1⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨p, q, r, d⟩ hx ⟨hpd, hqr⟩
    simp only [mem_product] at hx
    obtain ⟨hp, hq, hr, hd⟩ := hx
    refine h ⟨q, hq, r, hr, hqr, ?_⟩
    have hne : ({p, d} : Finset X) ≠ {q, r} := by
      intro he
      have : p ∈ ({q, r} : Finset X) := he ▸ mem_insert_self p {d}
      rcases mem_insert.1 this with rfl | hpr
      · exact disjoint_left.1 hPQ hp hq
      · rw [mem_singleton] at hpr
        subst hpr
        exact disjoint_left.1 hPR hp hr
    have hval := s.eq_pair_of_mem hqr
    rw [hval, mem_insert, mem_singleton] at hpd
    rw [← hpd.resolve_left hne]
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hp
    · rw [mem_singleton] at hx
      subst hx
      exact hd

/-- For disjoint parts, `Σ_{p, q, r, d ∈ P - p} w(pd|qr)` is twice the weight split by `Q, R, P`. -/
theorem sum_quartetWeight_eq_two_mul (w : QuartetTree X → ℝ) {P Q R : Finset X}
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hPR : Disjoint P R) :
    ∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, ∑ d ∈ P.erase p, quartetWeight w p d q r =
      2 * ∑ s, if IsSplitBy Q R P s then w s else 0 := by
  have hpp : ∀ p q r, ∑ d ∈ P.erase p, quartetWeight w p d q r =
      ∑ d ∈ P, quartetWeight w p d q r :=
    fun p q r => sum_erase _ (dite_eq_right fun h => (Finset.ne_of_card_four h).1 rfl)
  have hprod : ∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, ∑ d ∈ P, quartetWeight w p d q r =
      ∑ x ∈ P ×ˢ (Q ×ˢ (R ×ˢ P)), quartetWeight w x.1 x.2.2.2 x.2.1 x.2.2.1 := by
    simp only [sum_product]
  have hexp : ∀ x ∈ P ×ˢ (Q ×ˢ (R ×ˢ P)), quartetWeight w x.1 x.2.2.2 x.2.1 x.2.2.1 =
      ∑ s : QuartetTree X, if ({x.1, x.2.2.2} : Finset X) ∈ s.val ∧
        ({x.2.1, x.2.2.1} : Finset X) ∈ s.val then w s else 0 := by
    intro x hx
    simp only [mem_product] at hx
    obtain ⟨hp, hq, hr, hd⟩ := hx
    exact quartetWeight_eq_sum w (disjoint_iff_ne.1 hPQ _ hp _ hq)
      (disjoint_iff_ne.1 hPR _ hp _ hr) (disjoint_iff_ne.1 hPQ _ hd _ hq)
      (disjoint_iff_ne.1 hPR _ hd _ hr)
  simp only [hpp]
  rw [hprod, sum_congr rfl hexp, sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_cherries_eq hPQ hQR hPR s]
  split_ifs <;> simp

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
  have hAB' : Disjoint (A ∩ L) (B ∩ L) := hAB.mono inter_subset_left inter_subset_left
  have hBC' : Disjoint (B ∩ L) (C ∩ L) := hBC.mono inter_subset_left inter_subset_left
  have hAC' : Disjoint (A ∩ L) (C ∩ L) := hAC.mono inter_subset_left inter_subset_left
  -- the three sums count the quartet trees split by `B, C`, by `A, C` and by `A, B` twice each
  have hTA := sum_quartetWeight_eq_two_mul w hAB' hBC' hAC'
  have hTB : ∑ a ∈ A ∩ L, ∑ b ∈ B ∩ L, ∑ c ∈ C ∩ L, ∑ d ∈ (B ∩ L).erase b,
      quartetWeight w b d a c =
        2 * ∑ s, if IsSplitBy (A ∩ L) (C ∩ L) (B ∩ L) s then w s else 0 := by
    rw [sum_comm]
    exact sum_quartetWeight_eq_two_mul w hAB'.symm hAC' hBC'
  have hTC : ∑ a ∈ A ∩ L, ∑ b ∈ B ∩ L, ∑ c ∈ C ∩ L, ∑ d ∈ (C ∩ L).erase c,
      quartetWeight w c d a b =
        2 * ∑ s, if IsSplitBy (A ∩ L) (B ∩ L) (C ∩ L) s then w s else 0 := by
    calc _ = ∑ a ∈ A ∩ L, ∑ c ∈ C ∩ L, ∑ b ∈ B ∩ L, ∑ d ∈ (C ∩ L).erase c,
          quartetWeight w c d a b := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ c ∈ C ∩ L, ∑ a ∈ A ∩ L, ∑ b ∈ B ∩ L, ∑ d ∈ (C ∩ L).erase c,
          quartetWeight w c d a b := sum_comm
      _ = _ := sum_quartetWeight_eq_two_mul w hAC'.symm hAB' hBC'.symm
  -- a quartet tree anchored at `A|B|C` is split in exactly one of the three ways
  have hs : ∀ s : QuartetTree X, (if IsAnchoredAt A B C s then w s else 0) =
      (if IsSplitBy (B ∩ L) (C ∩ L) (A ∩ L) s then w s else 0) +
      (if IsSplitBy (A ∩ L) (C ∩ L) (B ∩ L) s then w s else 0) +
      (if IsSplitBy (A ∩ L) (B ∩ L) (C ∩ L) s then w s else 0) := by
    intro s
    by_cases hL : s.taxa ⊆ L
    · rw [isSplitBy_inter_iff hL, isSplitBy_inter_iff hL, isSplitBy_inter_iff hL,
        isSplitBy_comm A C B, IsAnchoredAt]
      have h12 : ¬ (IsSplitBy A B C s ∧ IsSplitBy B C A s) := fun ⟨h1, h2⟩ => by
        have := (card_taxa_inter_of_isSplitBy hAB hBC hAC h1).2
        have := (card_taxa_inter_of_isSplitBy hBC hAC.symm hAB.symm h2).1
        omega
      have h13 : ¬ (IsSplitBy A B C s ∧ IsSplitBy C A B s) := fun ⟨h1, h3⟩ => by
        have := (card_taxa_inter_of_isSplitBy hAB hBC hAC h1).1
        have := (card_taxa_inter_of_isSplitBy hAC.symm hAB hBC.symm h3).2
        omega
      have h23 : ¬ (IsSplitBy B C A s ∧ IsSplitBy C A B s) := fun ⟨h2, h3⟩ => by
        have := (card_taxa_inter_of_isSplitBy hBC hAC.symm hAB.symm h2).2
        have := (card_taxa_inter_of_isSplitBy hAC.symm hAB hBC.symm h3).1
        omega
      by_cases h1 : IsSplitBy A B C s <;> by_cases h2 : IsSplitBy B C A s <;>
        by_cases h3 : IsSplitBy C A B s <;> simp_all
    · simp [hw s hL]
  rw [tripartitionWeight, sum_congr rfl fun s _ => hs s, sum_add_distrib, sum_add_distrib]
  simp only [sum_add_distrib]
  rw [hTA, hTB, hTC]
  ring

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
