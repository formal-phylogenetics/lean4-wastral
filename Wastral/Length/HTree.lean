module

public import Wastral.Length.Coalescent
public import Phylogenetics.Tree.GeneTree.Timed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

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

theorem top_toTimed (T : HTree) : (T.toTimed h).rootHeight = T.top h := by
  cases T with
  | leaf x => rfl
  | node l r t => exact Phylogenetics.TimedTree.rootHeight_join _ _ t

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
      exact (TimedTree.mrcaHeight_le_rootHeight (by rwa [leafSet_toTimed])).trans
        ((top_toTimed h l).symm ▸ hlt)
    · rw [TimedTree.mrcaHeight_join_right t hd' (by rwa [leafSet_toTimed]) hSne, ihr hr h2,
        min_eq_right]
      rw [← ihr hr h2]
      exact (TimedTree.mrcaHeight_le_rootHeight (by rwa [leafSet_toTimed])).trans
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
        (GeneTree.singleton_mem_clusters (by rwa [leafSet_toTimed])), ihl hl hx]
    · rw [toTimed, TimedTree.height_join_of_mem_right t hd'
        (GeneTree.singleton_mem_clusters (by rwa [leafSet_toTimed])), ihr hr hx]

/-- The length of the path between two taxa of the gene tree a well-timed term denotes. -/
theorem WellTimed.pairLength {T : HTree} (hT : T.WellTimed h) {x y : Fin 4} (hxy : x ≠ y)
    (hx : x ∈ T.leafs) (hy : y ∈ T.leafs) :
    (TimedTree.toGeneTreeData (T.toTimed h)).pairLength {x, y} =
      2 * T.mrca h {x, y} - h x - h y := by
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
    (GeneTree.nonempty_of_mem_clusters hC')]
  refine (TimedTree.mrcaHeight_eq_of ⟨C, hC', subset_rfl, rfl⟩ ?_).symm
  intro D hD hCD
  exact hT.built.height_mono hC' hD hCD

/-- The taxa `S` coalesce first in the gene tree of a well-timed term. -/
theorem WellTimed.coalescesFirst_iff {T : HTree} (hT : T.WellTimed h) (S : Finset (Fin 4)) :
    TimedTree.CoalescesFirst (T.toTimed h) S ↔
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
    (TimedTree.toGeneTreeData (T.toTimed h)).Displays s ↔
      s.taxa ⊆ T.leafs ∧ ∃ C ∈ T.clusters, C ∩ s.taxa ∈ s.val := by
  rw [GeneTreeData.Displays, GeneTreeData.leafSet]
  exact Iff.rfl.trans (by rw [TimedTree.toGeneTreeData, leafSet_toTimed, clusters_toTimed])

/-- The cherry length `l(a, b) + l(c, d)` of a quartet tree `ab|cd` in the gene tree of a
well-timed term on the four taxa. -/
theorem WellTimed.cherryLength {T : HTree} (hT : T.WellTimed h) (hl : T.leafs = univ)
    {s : QuartetTree (Fin 4)} {a b c d : Fin 4} (hs : s.val = {{a, b}, {c, d}})
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ({a, b} : Finset (Fin 4)) ≠ {c, d}) :
    (TimedTree.toGeneTreeData (T.toTimed h)).cherryLength s =
      (2 * T.mrca h {a, b} - h a - h b) + (2 * T.mrca h {c, d} - h c - h d) := by
  rw [GeneTreeData.cherryLength, hs, sum_pair hne, hT.pairLength hab (by simp [hl])
    (by simp [hl]), hT.pairLength hcd (by simp [hl]) (by simp [hl])]

/-- A cluster of a term is a set of its taxa. -/
theorem subset_leafs_of_mem_clusters {T : HTree} {C : Finset (Fin 4)} (hC : C ∈ T.clusters) :
    C ⊆ T.leafs := by
  induction T with
  | leaf x =>
    rw [clusters_leaf, mem_singleton] at hC
    rw [hC, leafs_leaf]
  | node l r t ihl ihr =>
    rw [clusters_node, mem_insert, mem_union] at hC
    rw [leafs_node]
    rcases hC with rfl | hC | hC
    · exact subset_rfl
    · exact (ihl hC).trans subset_union_left
    · exact (ihr hC).trans subset_union_right

/-- The clusters of a well-timed term are nested or disjoint. -/
theorem WellTimed.laminar {T : HTree} (hT : T.WellTimed h) {C D : Finset (Fin 4)}
    (hC : C ∈ T.clusters) (hD : D ∈ T.clusters) : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  induction T with
  | leaf x =>
    rw [clusters_leaf, mem_singleton] at hC hD
    exact Or.inl (hC.trans hD.symm).subset
  | node l r t ihl ihr =>
    obtain ⟨hl, hr, hd, -, -⟩ := hT
    rw [clusters_node, mem_insert, mem_union] at hC hD
    have hsl : ∀ {E}, E ∈ l.clusters → E ⊆ l.leafs ∪ r.leafs := fun hE =>
      (subset_leafs_of_mem_clusters hE).trans subset_union_left
    have hsr : ∀ {E}, E ∈ r.clusters → E ⊆ l.leafs ∪ r.leafs := fun hE =>
      (subset_leafs_of_mem_clusters hE).trans subset_union_right
    rcases hC with rfl | hC | hC <;> rcases hD with rfl | hD | hD
    · exact Or.inl subset_rfl
    · exact Or.inr (Or.inl (hsl hD))
    · exact Or.inr (Or.inl (hsr hD))
    · exact Or.inl (hsl hC)
    · exact ihl hl hC hD
    · exact Or.inr (Or.inr (hd.mono (subset_leafs_of_mem_clusters hC)
        (subset_leafs_of_mem_clusters hD)))
    · exact Or.inl (hsr hC)
    · exact Or.inr (Or.inr (hd.symm.mono (subset_leafs_of_mem_clusters hC)
        (subset_leafs_of_mem_clusters hD)))
    · exact ihr hr hC hD

/-- The most recent common ancestor of a larger set is not lower. -/
theorem WellTimed.mrca_mono {T : HTree} (hT : T.WellTimed h) {S S' : Finset (Fin 4)}
    (hSS' : S ⊆ S') (hS : S.Nonempty) (hS' : S' ⊆ T.leafs) : T.mrca h S ≤ T.mrca h S' := by
  rw [← hT.mrcaHeight_toTimed (hSS'.trans hS') hS,
    ← hT.mrcaHeight_toTimed hS' (hS.mono hSS')]
  have hS'' : S' ⊆ (T.toTimed h).tree.leafSet := by rwa [leafSet_toTimed]
  obtain ⟨⟨C, hC, hSC, hCeq⟩, -⟩ := (T.toTimed h).mrcaHeight_spec hS''
  rw [← hCeq]
  exact ((T.toTimed h).mrcaHeight_spec (hSS'.trans hS'')).2 C hC (hSS'.trans hSC)

/-- **The taxa `x, y` coalesce first** in the gene tree of a well-timed term on the four taxa,
when the other two are `z, w`: `{x, y}` is a cluster, and if `{z, w}` is one too, it is not
lower. -/
theorem WellTimed.coalescesFirst_pair_iff {T : HTree} (hT : T.WellTimed h) (hl : T.leafs = univ)
    {x y z w : Fin 4} (hxy : x ≠ y) (hcompl : ({x, y} : Finset (Fin 4))ᶜ = {z, w}) :
    TimedTree.CoalescesFirst (T.toTimed h) {x, y} ↔
      {x, y} ∈ T.clusters ∧ ({z, w} ∈ T.clusters → T.mrca h {x, y} ≤ T.mrca h {z, w}) := by
  rw [hT.coalescesFirst_iff]
  refine and_congr_right fun hS => ⟨fun hle hzw => ?_, fun hle C hC hC2 => ?_⟩
  · refine hle _ hzw ?_
    have : ({z, w} : Finset (Fin 4)).card = 2 := by
      rw [← hcompl, card_compl, card_pair hxy]
      rfl
    omega
  · rcases hT.laminar hS hC with h1 | h1 | h1
    · exact hT.mrca_mono h1 (insert_nonempty _ _) (hl ▸ subset_univ _)
    · have : C = {x, y} := by
        refine eq_of_subset_of_card_le h1 ?_
        rw [card_pair hxy]
        exact hC2
      rw [this]
    · have hCzw : C ⊆ {z, w} := by
        rw [← hcompl]
        intro v hv
        rw [mem_compl]
        exact fun hv' => disjoint_left.1 h1 hv' hv
      have : C = {z, w} := by
        refine eq_of_subset_of_card_le hCzw ?_
        have : ({z, w} : Finset (Fin 4)).card ≤ 2 := card_le_two
        omega
      rw [this] at hC ⊢
      exact hle hC

/-- The length weight (equation (4)) of a quartet tree `ab|cd` in the gene tree of a well-timed
term on the four taxa, with all lengths multiplied by `lam` (the naive model). -/
theorem WellTimed.weightLength_scaleLength {T : HTree} (hT : T.WellTimed h) (hl : T.leafs = univ)
    (lam : ℝ) {s : QuartetTree (Fin 4)} {a b c d : Fin 4} (hs : s.val = {{a, b}, {c, d}})
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ({a, b} : Finset (Fin 4)) ≠ {c, d}) :
    ((TimedTree.toGeneTreeData (T.toTimed h)).scaleLength lam).weightLength s =
      Real.exp (-(lam * ((2 * T.mrca h {a, b} - h a - h b) + (2 * T.mrca h {c, d} - h c - h d)))) *
        (if ∃ C ∈ T.clusters, C ∩ s.taxa ∈ s.val then 1 else 0) := by
  have hc : ((TimedTree.toGeneTreeData (T.toTimed h)).scaleLength lam).cherryLength s =
      lam * (TimedTree.toGeneTreeData (T.toTimed h)).cherryLength s := by
    simp only [GeneTreeData.cherryLength, GeneTreeData.pairLength, GeneTreeData.scaleLength,
      GeneTreeData.edges, mul_sum]
  rw [GeneTreeData.weightLength, hc, hT.cherryLength hl hs hab hcd hne]
  congr 1
  simp only [GeneTreeData.delta, GeneTreeData.scaleLength]
  have := displays_toTimed_iff (h := h) T s
  simp only [GeneTreeData.Displays, GeneTreeData.leafSet, hl, subset_univ, true_and] at this ⊢
  simp only [this]

theorem WellTimed.mrca_singleton {T : HTree} (hT : T.WellTimed h) {x : Fin 4} (hx : x ∈ T.leafs) :
    T.mrca h {x} = h x := by
  rw [← hT.mrcaHeight_toTimed (singleton_subset_iff.2 hx) (singleton_nonempty x),
    ← hT.height_singleton hx]
  refine TimedTree.mrcaHeight_eq_of ⟨{x}, ?_, subset_rfl, rfl⟩ fun C hC hxC => ?_
  · rw [clusters_toTimed]
    rw [← clusters_toTimed h]
    exact GeneTree.singleton_mem_clusters (by rwa [leafSet_toTimed])
  · exact hT.built.height_mono (GeneTree.singleton_mem_clusters (by rwa [leafSet_toTimed])) hC
      hxC

/-- The most recent common ancestor of a set of taxa is not below any of them. -/
theorem WellTimed.le_mrca {T : HTree} (hT : T.WellTimed h) {S : Finset (Fin 4)} {x : Fin 4}
    (hx : x ∈ S) (hS : S ⊆ T.leafs) : h x ≤ T.mrca h S := by
  rw [← hT.mrca_singleton (hS hx)]
  exact hT.mrca_mono (singleton_subset_iff.2 hx) (singleton_nonempty x) hS

/-! ### Terms depending measurably on parameters -/

section Measurable

open MeasureTheory

variable {V : Type*} [MeasurableSpace V]

/-- A family of terms indexed by `V` built from constant leaves, nodes at measurable heights and
case distinctions on measurable sets. -/
inductive MeasTerm : (V → HTree) → Prop
  | leaf (x : Fin 4) : MeasTerm fun _ => leaf x
  | node {F G : V → HTree} {t : V → ℝ} : MeasTerm F → MeasTerm G → Measurable t →
      MeasTerm fun v => HTree.node (F v) (G v) (t v)
  | ite {F G : V → HTree} {p : V → Prop} [DecidablePred p] : MeasurableSet {v | p v} →
      MeasTerm F → MeasTerm G → MeasTerm fun v => if p v then F v else G v

theorem MeasTerm.measurableSet_leafs {F : V → HTree} (hF : MeasTerm F) (L : Finset (Fin 4)) :
    MeasurableSet {v | (F v).leafs = L} := by
  induction hF generalizing L with
  | leaf x => exact MeasurableSet.const _
  | @node F G t _ _ _ ihF ihG =>
    have : {v | (HTree.node (F v) (G v) (t v)).leafs = L} =
        ⋃ A : Finset (Fin 4), ⋃ B : Finset (Fin 4), ⋃ (_ : A ∪ B = L),
          {v | (F v).leafs = A} ∩ {v | (G v).leafs = B} := by
      ext v
      simp only [leafs_node, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      exact ⟨fun h => ⟨_, _, h, rfl, rfl⟩, fun ⟨A, B, h, hA, hB⟩ => hA ▸ hB ▸ h⟩
    rw [this]
    exact MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun B =>
      MeasurableSet.iUnion fun _ => (ihF A).inter (ihG B)
  | @ite F G p _ hp _ _ ihF ihG =>
    have : {v | (if p v then F v else G v).leafs = L} =
        ({v | p v} ∩ {v | (F v).leafs = L}) ∪ ({v | p v}ᶜ ∩ {v | (G v).leafs = L}) := by
      ext v
      by_cases hv : p v <;> simp [hv]
    rw [this]
    exact (hp.inter (ihF L)).union (hp.compl.inter (ihG L))

theorem MeasTerm.measurableSet_mem_clusters {F : V → HTree} (hF : MeasTerm F)
    (C : Finset (Fin 4)) : MeasurableSet {v | C ∈ (F v).clusters} := by
  induction hF with
  | leaf x => exact MeasurableSet.const _
  | @node F G t hF hG _ ihF ihG =>
    have : {v | C ∈ (HTree.node (F v) (G v) (t v)).clusters} =
        (⋃ A : Finset (Fin 4), ⋃ B : Finset (Fin 4), ⋃ (_ : A ∪ B = C),
          {v | (F v).leafs = A} ∩ {v | (G v).leafs = B}) ∪
          ({v | C ∈ (F v).clusters} ∪ {v | C ∈ (G v).clusters}) := by
      ext v
      simp only [clusters_node, mem_insert, mem_union, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · rintro (h | h | h)
        · exact Or.inl ⟨_, _, h.symm, rfl, rfl⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (⟨A, B, h, hA, hB⟩ | h | h)
        · exact Or.inl (by rw [hA, hB, h])
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    rw [this]
    exact (MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun B =>
      MeasurableSet.iUnion fun _ =>
        (hF.measurableSet_leafs A).inter (hG.measurableSet_leafs B)).union
      (ihF.union ihG)
  | @ite F G p _ hp _ _ ihF ihG =>
    have : {v | C ∈ (if p v then F v else G v).clusters} =
        ({v | p v} ∩ {v | C ∈ (F v).clusters}) ∪ ({v | p v}ᶜ ∩ {v | C ∈ (G v).clusters}) := by
      ext v
      by_cases hv : p v <;> simp [hv]
    rw [this]
    exact (hp.inter ihF).union (hp.compl.inter ihG)

theorem MeasTerm.measurableSet_subset_leafs {F : V → HTree} (hF : MeasTerm F)
    (S : Finset (Fin 4)) : MeasurableSet {v | S ⊆ (F v).leafs} := by
  have : {v | S ⊆ (F v).leafs} = ⋃ L : Finset (Fin 4), ⋃ (_ : S ⊆ L), {v | (F v).leafs = L} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨L, h, hL⟩ => hL ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun _ => hF.measurableSet_leafs L

theorem MeasTerm.measurable_mrca {F : V → HTree} (hF : MeasTerm F) (h : Fin 4 → ℝ)
    (S : Finset (Fin 4)) : Measurable fun v => (F v).mrca h S := by
  induction hF with
  | leaf x => exact measurable_const
  | @node F G t hF hG ht ihF ihG =>
    simp only [mrca_node]
    exact Measurable.ite (hF.measurableSet_subset_leafs S) ihF
      (Measurable.ite (hG.measurableSet_subset_leafs S) ihG ht)
  | @ite F G p _ hp _ _ ihF ihG =>
    have : (fun v => (if p v then F v else G v).mrca h S) =
        fun v => if p v then (F v).mrca h S else (G v).mrca h S := by
      funext v
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite hp ihF ihG

end Measurable

end HTree

end Wastral
