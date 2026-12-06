module

public import Wastral.Length.TimedTree

/-!
# Explicit timed trees on four taxa

`HTree`: a rooted binary tree on the taxa `Fin 4` whose internal nodes carry heights, as an
inductive term. The gene trees of the coalescent on a four-taxon species tree are written out case
by case as such terms (`Wastral.Length.GeneTrees`); this file computes, on these terms, the
quantities the paper's proofs use (clusters, heights of most recent common ancestors, cherry
lengths, the taxa that coalesce first), and proves that they are those of the timed tree
`HTree.toTimed` the term denotes.
-/

@[expose] public noncomputable section

open Finset Phylogenetics

namespace Wastral

/-- A rooted binary tree on the taxa `Fin 4` whose internal nodes carry heights. -/
inductive HTree
  | leaf (x : Fin 4)
  | node (l r : HTree) (t : ℝ)

namespace HTree

/-- The taxa of the tree. -/
def leafs : HTree → Finset (Fin 4)
  | leaf x => {x}
  | node l r _ => l.leafs ∪ r.leafs

/-- The clusters of the tree. -/
def clusters : HTree → Finset (Finset (Fin 4))
  | leaf x => {{x}}
  | node l r _ => insert (l.leafs ∪ r.leafs) (l.clusters ∪ r.clusters)

/-- The height of the root, the leaves `x` being at the heights `h x`. -/
def top (h : Fin 4 → ℝ) : HTree → ℝ
  | leaf x => h x
  | node _ _ t => t

/-- The height of the most recent common ancestor of `S`, the leaves `x` being at the heights
`h x`. -/
def mrca (h : Fin 4 → ℝ) : HTree → Finset (Fin 4) → ℝ
  | leaf x, _ => h x
  | node l r t, S => if S ⊆ l.leafs then l.mrca h S else if S ⊆ r.leafs then r.mrca h S else t

/-- The timed tree the term denotes, the leaves `x` being at the heights `h x`. -/
def toTimed (h : Fin 4 → ℝ) : HTree → TimedTree (Fin 4)
  | leaf x => TimedTree.leaf x (h x)
  | node l r t => (l.toTimed h).join (r.toTimed h) t

/-- The joined trees have disjoint taxa and every node is at least as high as its children. -/
def WellTimed (h : Fin 4 → ℝ) : HTree → Prop
  | leaf _ => True
  | node l r t => l.WellTimed h ∧ r.WellTimed h ∧ Disjoint l.leafs r.leafs ∧ l.top h ≤ t ∧
      r.top h ≤ t

variable (h : Fin 4 → ℝ)

@[simp] theorem leafs_leaf (x : Fin 4) : (leaf x).leafs = {x} := rfl

@[simp] theorem leafs_node (l r : HTree) (t : ℝ) : (node l r t).leafs = l.leafs ∪ r.leafs := rfl

@[simp] theorem clusters_leaf (x : Fin 4) : (leaf x).clusters = {{x}} := rfl

@[simp] theorem clusters_node (l r : HTree) (t : ℝ) :
    (node l r t).clusters = insert (l.leafs ∪ r.leafs) (l.clusters ∪ r.clusters) := rfl

@[simp] theorem top_leaf (x : Fin 4) : (leaf x).top h = h x := rfl

@[simp] theorem top_node (l r : HTree) (t : ℝ) : (node l r t).top h = t := rfl

@[simp] theorem mrca_leaf (x : Fin 4) (S : Finset (Fin 4)) : (leaf x).mrca h S = h x := rfl

@[simp] theorem mrca_node (l r : HTree) (t : ℝ) (S : Finset (Fin 4)) :
    (node l r t).mrca h S =
      if S ⊆ l.leafs then l.mrca h S else if S ⊆ r.leafs then r.mrca h S else t := rfl

@[simp] theorem wellTimed_leaf (x : Fin 4) : (leaf x).WellTimed h := trivial

@[simp] theorem wellTimed_node_iff (l r : HTree) (t : ℝ) :
    (node l r t).WellTimed h ↔ l.WellTimed h ∧ r.WellTimed h ∧ Disjoint l.leafs r.leafs ∧
      l.top h ≤ t ∧ r.top h ≤ t := Iff.rfl

theorem leafSet_toTimed (T : HTree) : (T.toTimed h).tree.leafSet = T.leafs := by
  induction T with
  | leaf x => rfl
  | node l r t ihl ihr =>
    simp only [toTimed, TimedTree.leafSet_join, ihl, ihr, leafs]

theorem clusters_toTimed (T : HTree) : (T.toTimed h).tree.clusters = T.clusters := by
  induction T with
  | leaf x => rfl
  | node l r t ihl ihr =>
    rw [toTimed, TimedTree.clusters_join, leafSet_toTimed, leafSet_toTimed, ihl, ihr, clusters]

theorem top_toTimed (T : HTree) : (T.toTimed h).top = T.top h := by
  cases T with
  | leaf x => rfl
  | node l r t => exact TimedTree.top_join _ _ t

variable {h}

theorem WellTimed.built {T : HTree} (hT : T.WellTimed h) : (T.toTimed h).Built := by
  induction T with
  | leaf x => exact TimedTree.Built.leaf x (h x)
  | node l r t ihl ihr =>
    obtain ⟨hl, hr, hd, hlt, hrt⟩ := hT
    refine TimedTree.Built.join (ihl hl) (ihr hr) ?_ ?_ ?_
    · rwa [leafSet_toTimed, leafSet_toTimed]
    · rwa [top_toTimed]
    · rwa [top_toTimed]

theorem WellTimed.mrcaHeight_toTimed {T : HTree} (hT : T.WellTimed h) {S : Finset (Fin 4)}
    (hS : S ⊆ T.leafs) (hSne : S.Nonempty) : (T.toTimed h).mrcaHeight S = T.mrca h S := by
  induction T with
  | leaf x =>
    have hSx : S = {x} := eq_singleton_iff_nonempty_unique_mem.2
      ⟨hSne, fun y hy => mem_singleton.1 (hS hy)⟩
    subst hSx
    refine TimedTree.mrcaHeight_eq_of ⟨{x}, by simp [toTimed, TimedTree.leaf, GeneTree.clusters],
      subset_rfl, rfl⟩ ?_
    intro C _ _
    exact le_refl _
  | node l r t ihl ihr =>
    obtain ⟨hl, hr, hd, hlt, hrt⟩ := hT
    have hd' : Disjoint (l.toTimed h).tree.leafSet (r.toTimed h).tree.leafSet := by
      rwa [leafSet_toTimed, leafSet_toTimed]
    simp only [toTimed, mrca]
    split_ifs with h1 h2
    · rw [TimedTree.mrcaHeight_join_left t hd' (by rwa [leafSet_toTimed]) hSne, ihl hl h1,
        min_eq_right]
      rw [← ihl hl h1]
      exact (TimedTree.Built.mrcaHeight_le_top (by rwa [leafSet_toTimed])).trans
        ((top_toTimed h l).symm ▸ hlt)
    · rw [TimedTree.mrcaHeight_join_right t hd' (by rwa [leafSet_toTimed]) hSne, ihr hr h2,
        min_eq_right]
      rw [← ihr hr h2]
      exact (TimedTree.Built.mrcaHeight_le_top (by rwa [leafSet_toTimed])).trans
        ((top_toTimed h r).symm ▸ hrt)
    · refine TimedTree.mrcaHeight_join_of_not_subset t ?_ ?_ ?_
      · rw [leafSet_toTimed, leafSet_toTimed]
        exact hS
      · rwa [leafSet_toTimed]
      · rwa [leafSet_toTimed]

theorem WellTimed.height_singleton {T : HTree} (hT : T.WellTimed h) {x : Fin 4}
    (hx : x ∈ T.leafs) : (T.toTimed h).height {x} = h x := by
  induction T with
  | leaf y =>
    rw [leafs, mem_singleton] at hx
    subst hx
    rfl
  | node l r t ihl ihr =>
    obtain ⟨hl, hr, hd, hlt, hrt⟩ := hT
    have hd' : Disjoint (l.toTimed h).tree.leafSet (r.toTimed h).tree.leafSet := by
      rwa [leafSet_toTimed, leafSet_toTimed]
    rw [leafs, mem_union] at hx
    rcases hx with hx | hx
    · rw [toTimed, TimedTree.height_join_of_mem_left t hd'
        (TimedTree.singleton_mem_clusters (by rwa [leafSet_toTimed])), ihl hl hx]
    · rw [toTimed, TimedTree.height_join_of_mem_right t hd'
        (TimedTree.singleton_mem_clusters (by rwa [leafSet_toTimed])), ihr hr hx]

/-- The length of the path between two taxa of the gene tree a well-timed term denotes. -/
theorem WellTimed.pairLength {T : HTree} (hT : T.WellTimed h) {x y : Fin 4} (hxy : x ≠ y)
    (hx : x ∈ T.leafs) (hy : y ∈ T.leafs) :
    (T.toTimed h).toGeneTreeData.pairLength {x, y} = 2 * T.mrca h {x, y} - h x - h y := by
  have hB := hT.built
  have hx' : x ∈ (T.toTimed h).tree.leafSet := by rwa [leafSet_toTimed]
  have hy' : y ∈ (T.toTimed h).tree.leafSet := by rwa [leafSet_toTimed]
  have := hB.sum_pair hxy hx' hy'
  rw [hT.height_singleton hx, hT.height_singleton hy, hT.mrcaHeight_toTimed (by
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy) (insert_nonempty _ _)] at this
  exact this

/-- The height of a node of the gene tree of a well-timed term is the height of the most recent
common ancestor of its cluster. -/
theorem WellTimed.height_eq_mrca {T : HTree} (hT : T.WellTimed h) {C : Finset (Fin 4)}
    (hC : C ∈ T.clusters) : (T.toTimed h).height C = T.mrca h C := by
  have hC' : C ∈ (T.toTimed h).tree.clusters := by rwa [clusters_toTimed]
  rw [← hT.mrcaHeight_toTimed (by
      rw [← leafSet_toTimed h]
      exact GeneTree.subset_leafSet_of_mem_clusters hC')
    (TimedTree.nonempty_of_mem_clusters hC')]
  refine (TimedTree.mrcaHeight_eq_of ⟨C, hC', subset_rfl, rfl⟩ ?_).symm
  intro D hD hCD
  exact hT.built.height_mono hC' hD hCD

/-- The taxa `S` coalesce first in the gene tree of a well-timed term. -/
theorem WellTimed.coalescesFirst_iff {T : HTree} (hT : T.WellTimed h) (S : Finset (Fin 4)) :
    (T.toTimed h).CoalescesFirst S ↔
      S ∈ T.clusters ∧ ∀ C ∈ T.clusters, 2 ≤ C.card → T.mrca h S ≤ T.mrca h C := by
  rw [TimedTree.CoalescesFirst, clusters_toTimed]
  constructor
  · rintro ⟨hS, hle⟩
    refine ⟨hS, fun C hC hC2 => ?_⟩
    rw [← hT.height_eq_mrca hS, ← hT.height_eq_mrca hC]
    exact hle C hC hC2
  · rintro ⟨hS, hle⟩
    refine ⟨hS, fun C hC hC2 => ?_⟩
    rw [hT.height_eq_mrca hS, hT.height_eq_mrca hC]
    exact hle C hC hC2

/-- The gene tree of a term displays a quartet tree when some cluster meets its taxa in one of its
cherries. -/
theorem displays_toTimed_iff (T : HTree) (s : QuartetTree (Fin 4)) :
    (T.toTimed h).toGeneTreeData.Displays s ↔
      s.taxa ⊆ T.leafs ∧ ∃ C ∈ T.clusters, C ∩ s.taxa ∈ s.val := by
  rw [GeneTreeData.Displays, GeneTreeData.leafSet]
  exact Iff.rfl.trans (by rw [TimedTree.toGeneTreeData, leafSet_toTimed, clusters_toTimed])

/-- The cherry length `l(a, b) + l(c, d)` of a quartet tree `ab|cd` in the gene tree of a
well-timed term on the four taxa. -/
theorem WellTimed.cherryLength {T : HTree} (hT : T.WellTimed h) (hl : T.leafs = univ)
    {s : QuartetTree (Fin 4)} {a b c d : Fin 4} (hs : s.val = {{a, b}, {c, d}})
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ({a, b} : Finset (Fin 4)) ≠ {c, d}) :
    (T.toTimed h).toGeneTreeData.cherryLength s =
      (2 * T.mrca h {a, b} - h a - h b) + (2 * T.mrca h {c, d} - h c - h d) := by
  rw [GeneTreeData.cherryLength, hs, sum_pair hne, hT.pairLength hab (by simp [hl])
    (by simp [hl]), hT.pairLength hcd (by simp [hl]) (by simp [hl])]

end HTree

end Wastral
