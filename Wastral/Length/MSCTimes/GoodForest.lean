module

public import Wastral.Length.MSCTimes.Forest
public import Mathlib.Tactic.DeriveCountable

/-!
# Measurability of random forests of lineages

A random list of timed trees is *good* (`GoodForest`) when the list of its trees has measurable
fibers and its heights are measurable. Kingman's coalescent in one population keeps random lists
good (`GoodForest.popRun`), and the forest that a good list induces on the marked taxa is a
measurable function (`GoodForest.measurable_forestObs_restrictForest`). This is the
measurability of `Wastral.Length.Proposition3.Measurable`, with the trees in place of their
shapes, so that the forest induced on the marked taxa, which depends on the trees, is measurable.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

deriving instance Countable for GeneTree

section GoodForest

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [DecidableEq X] [Countable X]

/-- A random timed tree is good when its tree has measurable fibers and its heights are
measurable. -/
structure GoodTimedTree (T : Ω → TimedTree X) : Prop where
  tree : ∀ t, MeasurableSet {ω | (T ω).tree = t}
  height : ∀ C, Measurable fun ω => (T ω).height C

/-- A random list of timed trees is good when the list of its trees has measurable fibers and its
heights are measurable. -/
structure GoodForest (L : Ω → List (TimedTree X)) : Prop where
  tree : ∀ ts, MeasurableSet {ω | (L ω).map TimedTree.tree = ts}
  height : ∀ i C, Measurable fun ω => ((L ω).map fun T => T.height C).getD i 0

namespace GoodForest

omit [DecidableEq X] in
/-- Any property of the trees of a good list defines a measurable set. -/
theorem measurableSet_trees {L : Ω → List (TimedTree X)} (hL : GoodForest L)
    (P : List (GeneTree X) → Prop) : MeasurableSet {ω | P ((L ω).map TimedTree.tree)} :=
  measurableSet_preimage_of_countable_fibers hL.tree {s | P s}

omit [DecidableEq X] in
/-- The length of a good list has measurable fibers. -/
theorem measurableSet_length {L : Ω → List (TimedTree X)} (hL : GoodForest L) (n : ℕ) :
    MeasurableSet {ω | (L ω).length = n} := by
  have := hL.measurableSet_trees fun s => s.length = n
  simpa using this

omit [DecidableEq X] [Countable X] in
/-- A constant list is good. -/
theorem const (ls : List (TimedTree X)) : GoodForest fun _ : Ω => ls :=
  ⟨fun _ => MeasurableSet.const _, fun _ _ => measurable_const⟩

omit [DecidableEq X] [Countable X] in
/-- A list chosen among countably many good lists along measurable fibers is good. -/
theorem comp_countable {β : Type*} [Countable β] {N : Ω → β}
    (hN : ∀ b, MeasurableSet {ω | N ω = b}) {L : β → Ω → List (TimedTree X)}
    (hL : ∀ b, GoodForest (L b)) : GoodForest fun ω => L (N ω) ω :=
  ⟨fun s => measurableSet_of_countable_fibers hN fun b => (hL b).tree s,
    fun i C => measurable_of_countable_fibers hN fun b => (hL b).height i C⟩

omit [DecidableEq X] [Countable X] in
/-- An alternative along a measurable set between two good lists is good. -/
theorem ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {L₁ L₂ : Ω → List (TimedTree X)} (h₁ : GoodForest L₁) (h₂ : GoodForest L₂) :
    GoodForest fun ω => if p ω then L₁ ω else L₂ ω := by
  have hN : ∀ b : Bool, MeasurableSet {ω | decide (p ω) = b} := by
    intro b; cases b
    · convert hp.compl using 1; ext ω; simp
    · convert hp using 1; ext ω; simp
  have := comp_countable hN (L := fun b ω => if b then L₁ ω else L₂ ω)
    (fun b => by cases b <;> simpa)
  simpa using this

omit [DecidableEq X] in
/-- Erasing a fixed index keeps a list good. -/
theorem eraseIdx {L : Ω → List (TimedTree X)} (hL : GoodForest L) (j : ℕ) :
    GoodForest fun ω => (L ω).eraseIdx j := by
  refine ⟨fun s => ?_, fun i C => ?_⟩
  · simp_rw [← List.eraseIdx_map]
    exact hL.measurableSet_trees fun s' => s'.eraseIdx j = s
  · simp_rw [← List.eraseIdx_map, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
    by_cases hij : i < j
    · simpa [hij, List.getD_eq_getElem?_getD] using hL.height i C
    · simpa [hij, List.getD_eq_getElem?_getD] using hL.height (i + 1) C

omit [DecidableEq X] in
/-- The concatenation of two good lists is good. -/
theorem append {L₁ L₂ : Ω → List (TimedTree X)} (h₁ : GoodForest L₁) (h₂ : GoodForest L₂) :
    GoodForest fun ω => L₁ ω ++ L₂ ω := by
  refine ⟨fun s => ?_, fun i C => ?_⟩
  · have hN : ∀ b : List (GeneTree X) × List (GeneTree X),
        MeasurableSet {ω | ((L₁ ω).map TimedTree.tree, (L₂ ω).map TimedTree.tree) = b} := by
      intro b
      simp only [Prod.ext_iff, Set.ofPred_and]
      exact (h₁.tree _).inter (h₂.tree _)
    have := measurableSet_preimage_of_countable_fibers hN {b | b.1 ++ b.2 = s}
    simpa [List.map_append] using this
  · have hN := h₁.measurableSet_length
    have := measurable_of_countable_fibers hN (g := fun n ω => if i < n then
      ((L₁ ω).map fun T => T.height C).getD i 0 else ((L₂ ω).map fun T => T.height C).getD
        (i - n) 0) fun n => by
      by_cases hi : i < n
      · simpa [hi] using h₁.height i C
      · simpa [hi] using h₂.height (i - n) C
    convert this using 1
    funext ω
    simp only [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append,
      List.length_map]
    split_ifs <;> rfl

omit [DecidableEq X] in
/-- The lineage at a fixed position of a good list (a leaf at height `0` past its end) is
good. -/
theorem getD {L : Ω → List (TimedTree X)} (hL : GoodForest L) (i : ℕ) (x : X) :
    GoodTimedTree fun ω => (L ω).getD i (.leaf x 0) := by
  refine ⟨fun s => ?_, fun C => ?_⟩
  · have := hL.measurableSet_trees fun s' => s'.getD i (TimedTree.leaf x 0).tree = s
    have e : ∀ ω, ((L ω).getD i (.leaf x 0)).tree =
        ((L ω).map TimedTree.tree).getD i (TimedTree.leaf x 0).tree := by
      intro ω
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (L ω)[i]? <;> rfl
    simp_rw [e]
    exact this
  · have := hL.height i C
    have e : ∀ ω, ((L ω).getD i (.leaf x 0)).height C =
        ((L ω).map fun T => T.height C).getD i 0 := by
      intro ω
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (L ω)[i]? <;> rfl
    simp_rw [e]
    exact this

end GoodForest

namespace GoodTimedTree

omit [DecidableEq X] in
/-- A good tree alone is a good list. -/
theorem singleton {T : Ω → TimedTree X} (hT : GoodTimedTree T) :
    GoodForest fun ω => [T ω] := by
  refine ⟨fun s => ?_, fun i C => ?_⟩
  · have := measurableSet_preimage_of_countable_fibers hT.tree {s' | [s'] = s}
    simpa using this
  · rcases i with _ | i
    · simpa using hT.height C
    · simp

/-- Joining two good trees at a measurable height gives a good tree. -/
theorem join {u v : Ω → TimedTree X} (hu : GoodTimedTree u) (hv : GoodTimedTree v) {t : Ω → ℝ}
    (ht : Measurable t) : GoodTimedTree fun ω => (u ω).join (v ω) (t ω) := by
  have hN : ∀ b : GeneTree X × GeneTree X,
      MeasurableSet {ω | ((u ω).tree, (v ω).tree) = b} := by
    intro b
    have : {ω | ((u ω).tree, (v ω).tree) = b} =
        {ω | (u ω).tree = b.1} ∩ {ω | (v ω).tree = b.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [this]
    exact (hu.tree _).inter (hv.tree _)
  refine ⟨fun s => ?_, fun C => ?_⟩
  · have := measurableSet_preimage_of_countable_fibers hN {b | GeneTree.node b.1 b.2 = s}
    simpa using this
  · have := measurable_of_countable_fibers hN (g := fun b ω => if C = b.1.leafSet ∪ b.2.leafSet
      then t ω else if C ∈ b.1.clusters then (u ω).height C else (v ω).height C) fun b => by
      by_cases h1 : C = b.1.leafSet ∪ b.2.leafSet
      · simpa [h1] using ht
      · by_cases h2 : C ∈ b.1.clusters
        · simpa [h1, h2] using hu.height C
        · simpa [h1, h2] using hv.height C
    convert this using 1
    funext ω
    rfl

end GoodTimedTree

namespace GoodForest

/-- Merging the lineages at two fixed positions at a measurable height keeps a list good. -/
theorem merge {L : Ω → List (TimedTree X)} (hL : GoodForest L) (i j : ℕ) {t : Ω → ℝ}
    (ht : Measurable t) (x : X) : GoodForest fun ω => mergeLineages (L ω) i j (t ω) := by
  simp_rw [mergeLineages_eq_ite _ i j _ x]
  have hB : MeasurableSet {ω | i < (L ω).length ∧ j < (L ω).length} := by
    simpa using hL.measurableSet_trees fun s => i < s.length ∧ j < s.length
  exact GoodForest.ite (p := fun ω => i < (L ω).length ∧ j < (L ω).length) hB
    (((hL.eraseIdx j).eraseIdx i).append ((hL.getD i x).join (hL.getD j x) ht).singleton) hL

/-- One population of the coalescent, run for at most `k` coalescences, keeps lists good. -/
theorem coalesceIn {wait : Ω → ℕ → ℝ} (hw : ∀ n, Measurable fun ω => wait ω n)
    {pick : Ω → ℕ → ℕ} (hp : ∀ n m, MeasurableSet {ω | pick ω n = m}) (top : WithTop ℝ)
    (x : X) : ∀ (k : ℕ) {t : Ω → ℝ}, Measurable t → ∀ {L : Ω → List (TimedTree X)},
      GoodForest L → GoodForest fun ω => Wastral.coalesceIn (wait ω) (pick ω) top k (t ω) (L ω)
  | 0, t, ht, L, hL => by simpa [Wastral.coalesceIn] using hL
  | k + 1, t, ht, L, hL => by
    have hN : ∀ b : ℕ × ℕ,
        MeasurableSet {ω | ((L ω).length, pick ω (L ω).length) = b} := by
      intro b
      have : {ω | ((L ω).length, pick ω (L ω).length) = b} =
          {ω | (L ω).length = b.1} ∩ {ω | pick ω b.1 = b.2} := by
        ext ω
        simp only [Prod.ext_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
      rw [this]
      exact (hL.measurableSet_length _).inter (hp _ _)
    have key := GoodForest.comp_countable hN
      (L := fun b ω => if 2 ≤ b.1 ∧ ((t ω + wait ω b.1 : ℝ) : WithTop ℝ) < top then
        Wastral.coalesceIn (wait ω) (pick ω) top k (t ω + wait ω b.1)
          (mergeLineages (L ω) ((lineagePairs b.1).getD b.2 (0, 1)).1
            ((lineagePairs b.1).getD b.2 (0, 1)).2 (t ω + wait ω b.1))
      else L ω) fun b => by
        refine GoodForest.ite ?_ ?_ hL
        · by_cases hb : 2 ≤ b.1
          · simpa [hb] using measurableSet_coe_lt_top (ht.add (hw b.1)) top
          · simp [hb]
        · exact coalesceIn hw hp top x k (ht.add (hw b.1)) (hL.merge _ _ (ht.add (hw b.1)) x)
    convert key using 2 with ω
    simp [Wastral.coalesceIn]

/-- One population of the coalescent keeps lists good. -/
theorem coalescePopulation {wait : Ω → ℕ → ℝ} (hw : ∀ n, Measurable fun ω => wait ω n)
    {pick : Ω → ℕ → ℕ} (hp : ∀ n m, MeasurableSet {ω | pick ω n = m}) (top : WithTop ℝ)
    (x : X) {t : Ω → ℝ} (ht : Measurable t) {L : Ω → List (TimedTree X)}
    (hL : GoodForest L) :
    GoodForest fun ω => Wastral.coalescePopulation (wait ω) (pick ω) top (t ω) (L ω) :=
  GoodForest.comp_countable hL.measurableSet_length
    (L := fun n ω => Wastral.coalesceIn (wait ω) (pick ω) top n (t ω) (L ω))
    fun n => coalesceIn hw hp top x n ht hL

/-- Kingman's coalescent in one population, read from measurable sources, keeps lists good. -/
theorem popRun {N : ℕ} {s : Ω → PopSources N} (hs : Measurable s) (top : WithTop ℝ) (x : X)
    {t : Ω → ℝ} (ht : Measurable t) {L : Ω → List (TimedTree X)} (hL : GoodForest L) :
    GoodForest fun ω => Wastral.popRun top (t ω) (L ω) (s ω) :=
  coalescePopulation (fun n => (PopSources.measurable_wait n).comp hs)
    (fun n m => hs (PopSources.measurableSet_pick n m)) top x ht hL

end GoodForest

end GoodForest

section Restrict

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

namespace TimedTree

/-- The tree of an induced timed tree does not depend on the heights. -/
theorem map_tree_induceAux (g : X → Option Y) (h h' : Finset X → ℝ) :
    ∀ t : GeneTree X, (induceAux g h t).map TimedTree.tree = (induceAux g h' t).map TimedTree.tree
  | .leaf x => by
    simp only [induceAux]
    cases g x <;> rfl
  | .node l r => by
    have hl := map_tree_induceAux g h h' l
    have hr := map_tree_induceAux g h h' r
    rw [induceAux_node, induceAux_node]
    rcases el : induceAux g h l with _ | a <;> rcases el' : induceAux g h' l with _ | a' <;>
      rcases er : induceAux g h r with _ | b <;> rcases er' : induceAux g h' r with _ | b' <;>
      rw [el, el'] at hl <;> rw [er, er'] at hr <;> simp_all [joinOpt]

/-- The heights of an induced timed tree are heights of the original tree at clusters that
depend only on its tree. -/
theorem exists_height_induceAux (g : X → Option Y) :
    ∀ t : GeneTree X, ∃ sel : Finset Y → Finset X, ∀ (h : Finset X → ℝ) (T' : TimedTree Y),
      induceAux g h t = some T' → ∀ D, T'.height D = h (sel D)
  | .leaf x => by
    refine ⟨fun _ => {x}, fun h T' hT' D => ?_⟩
    simp only [induceAux, Option.map_eq_some_iff] at hT'
    obtain ⟨y, -, rfl⟩ := hT'
    rfl
  | .node l r => by
    obtain ⟨sl, hsl⟩ := exists_height_induceAux g l
    obtain ⟨sr, hsr⟩ := exists_height_induceAux g r
    let itl := (induceAux g 0 l).map TimedTree.tree
    let itr := (induceAux g 0 r).map TimedTree.tree
    refine ⟨fun D => match itl, itr with
      | some tl, some tr => if D = tl.leafSet ∪ tr.leafSet then l.leafSet ∪ r.leafSet
          else if D ∈ tl.clusters then sl D else sr D
      | some _, none => sl D
      | none, _ => sr D, fun h T' hT' D => ?_⟩
    have hl := map_tree_induceAux g h 0 l
    have hr := map_tree_induceAux g h 0 r
    rw [induceAux_node] at hT'
    rcases el : induceAux g h l with _ | a <;> rcases er : induceAux g h r with _ | b <;>
      rw [el] at hT' hl <;> rw [er] at hT' hr <;> simp only [joinOpt] at hT'
    · exact absurd hT' (by simp)
    · obtain rfl := Option.some_injective _ hT'
      have hitl : itl = none := by simpa [itl] using hl.symm
      simp only [hitl]
      exact hsr h _ er D
    · obtain rfl := Option.some_injective _ hT'
      have hitl : itl = some a.tree := by simpa [itl] using hl.symm
      have hitr : itr = none := by simpa [itr] using hr.symm
      simp only [hitl, hitr]
      exact hsl h _ el D
    · obtain rfl := Option.some_injective _ hT'
      have hitl : itl = some a.tree := by simpa [itl] using hl.symm
      have hitr : itr = some b.tree := by simpa [itr] using hr.symm
      simp only [hitl, hitr]
      rw [TimedTree.height_join]
      split_ifs
      · rfl
      · exact hsl h _ el D
      · exact hsr h _ er D

end TimedTree

/-- What a lineage contributes to the height of the set `D` in the restricted forest. -/
def restrictHeight (g : X → Option Y) (c : ℝ) (D : Finset Y) (t : GeneTree X)
    (h : Finset X → ℝ) : ℝ :=
  match TimedTree.induceAux g (fun C => h C - c) t with
  | some T' => if D ∈ T'.tree.clusters then T'.height D else 0
  | none => 0

/-- What a lineage contributes to the height of `D` in the restricted forest is measurable in its
heights. -/
theorem measurable_restrictHeight [Fintype X] (g : X → Option Y) (c : ℝ) (D : Finset Y)
    (t : GeneTree X) : Measurable fun h : Finset X → ℝ => restrictHeight g c D t h := by
  obtain ⟨sel, hsel⟩ := TimedTree.exists_height_induceAux g t
  rcases e : (TimedTree.induceAux g (fun _ => (0 : ℝ)) t).map TimedTree.tree with _ | t'
  · have : ∀ h : Finset X → ℝ, TimedTree.induceAux g (fun C => h C - c) t = none := by
      intro h
      have := TimedTree.map_tree_induceAux g (fun C => h C - c) (fun _ => 0) t
      rw [e] at this
      simpa using this
    simp only [restrictHeight, this]
    exact measurable_const
  · by_cases hD : D ∈ t'.clusters
    · have : ∀ h : Finset X → ℝ, restrictHeight g c D t h = h (sel D) - c := by
        intro h
        have ht := TimedTree.map_tree_induceAux g (fun C => h C - c) (fun _ => 0) t
        rw [e] at ht
        obtain ⟨T', hT', hT't⟩ := Option.map_eq_some_iff.1 ht
        simp only [restrictHeight, hT', hT't, hD, ite_true]
        exact hsel _ T' hT' D
      simp_rw [this]
      exact (measurable_pi_apply (X := fun _ : Finset X => ℝ) (sel D)).sub_const c
    · have : ∀ h : Finset X → ℝ, restrictHeight g c D t h = 0 := by
        intro h
        have ht := TimedTree.map_tree_induceAux g (fun C => h C - c) (fun _ => 0) t
        rw [e] at ht
        obtain ⟨T', hT', hT't⟩ := Option.map_eq_some_iff.1 ht
        simp only [restrictHeight, hT', hT't, hD, ite_false]
      simp_rw [this]
      exact measurable_const

/-- The trees of the restricted forest. -/
def restrictTrees (g : X → Option Y) (ts : List (GeneTree X)) : List (GeneTree Y) :=
  ts.filterMap fun t => (TimedTree.induceAux g (fun _ => (0 : ℝ)) t).map TimedTree.tree

/-- The trees of the restricted forest depend only on the trees of the forest. -/
theorem map_tree_restrictForest (g : X → Option Y) (c : ℝ) (L : List (TimedTree X)) :
    (restrictForest g c L).map TimedTree.tree = restrictTrees g (L.map TimedTree.tree) := by
  induction L with
  | nil => rfl
  | cons T L ih =>
    have ht : (restrictLineage g c T).map TimedTree.tree =
        (TimedTree.induceAux g (fun _ => (0 : ℝ)) T.tree).map TimedTree.tree :=
      TimedTree.map_tree_induceAux g (fun C => T.height C - c) (fun _ => 0) T.tree
    simp only [restrictForest, restrictTrees, List.filterMap_cons, List.map_cons] at ih ⊢
    rw [← ht]
    rcases restrictLineage g c T with _ | T' <;> simpa using ih

/-- The roots and clusters of a forest, from its trees. -/
theorem forestObs_fst (L : List (TimedTree Y)) :
    (forestObs L).1 = (((L.map TimedTree.tree).map GeneTree.leafSet).toFinset,
      ((L.map TimedTree.tree).map GeneTree.clusters).toFinset.sup id) := by
  simp [forestObs, List.map_map, Function.comp_def]

/-- The heights of the restricted forest, summed over the lineages. -/
theorem forestObs_restrictForest_snd (g : X → Option Y) (c : ℝ) (L : List (TimedTree X))
    (D : Finset Y) :
    (forestObs (restrictForest g c L)).2 D =
      (L.map fun T => restrictHeight g c D T.tree T.height).sum := by
  have hT : ∀ T : TimedTree X, restrictHeight g c D T.tree T.height =
      match restrictLineage g c T with
      | some T' => if D ∈ T'.tree.clusters then T'.height D else 0
      | none => 0 := fun T => rfl
  simp only [forestObs]
  induction L with
  | nil => rfl
  | cons T L ih =>
    rw [List.map_cons, List.sum_cons, ← ih, hT, restrictForest, List.filterMap_cons]
    rcases restrictLineage g c T with _ | T'
    · simp [restrictForest]
    · simp [restrictForest]

/-- A sum over a list as a sum over its positions. -/
theorem List.sum_map_eq_sum_range {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i ∈ range l.length, (l[i]?).elim 0 f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- **The restricted forest of a good list is measurable.** -/
theorem GoodForest.measurable_forestObs_restrictForest {Ω : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] {L : Ω → List (TimedTree X)} (hL : GoodForest L)
    (g : X → Option Y) (c : ℝ) :
    Measurable fun ω => forestObs (restrictForest g c (L ω)) := by
  refine Measurable.prodMk (f := fun ω => (forestObs (restrictForest g c (L ω))).1)
    (g := fun ω => (forestObs (restrictForest g c (L ω))).2) ?_ (measurable_pi_iff.2 fun D => ?_)
  · have e : ∀ ω, (forestObs (restrictForest g c (L ω))).1 =
        (((restrictTrees g ((L ω).map TimedTree.tree)).map GeneTree.leafSet).toFinset,
          ((restrictTrees g ((L ω).map TimedTree.tree)).map GeneTree.clusters).toFinset.sup
            id) := by
      intro ω
      rw [forestObs_fst, map_tree_restrictForest]
    simp_rw [e]
    exact measurable_of_countable_fibers (N := fun ω => (L ω).map TimedTree.tree) hL.tree
      (g := fun ts _ => (((restrictTrees g ts).map GeneTree.leafSet).toFinset,
          ((restrictTrees g ts).map GeneTree.clusters).toFinset.sup id))
      fun _ => measurable_const
  · let hgt : ℕ → Ω → Finset X → ℝ := fun i ω C => ((L ω).map fun T => T.height C).getD i 0
    have hhgt : ∀ i, Measurable (hgt i) := fun i => measurable_pi_iff.2 fun C => hL.height i C
    have e : ∀ ω, (forestObs (restrictForest g c (L ω))).2 D =
        ∑ i ∈ range ((L ω).map TimedTree.tree).length,
          (((L ω).map TimedTree.tree)[i]?).elim 0 fun t => restrictHeight g c D t (hgt i ω) := by
      intro ω
      rw [forestObs_restrictForest_snd, List.sum_map_eq_sum_range, List.length_map]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by simpa using hi)]
      simp only [Option.elim_some, List.getElem_map]
      congr 1
      funext C
      simp only [hgt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]
    simp_rw [e]
    exact measurable_of_countable_fibers (N := fun ω => (L ω).map TimedTree.tree) hL.tree
      (g := fun ts ω => ∑ i ∈ range ts.length,
        (ts[i]?).elim 0 fun t => restrictHeight g c D t (hgt i ω))
      fun ts => Finset.measurable_sum _ fun i _ => by
        rcases ts[i]? with _ | t
        · exact measurable_const
        · exact (measurable_restrictHeight g c D t).comp (hhgt i)

end Restrict

end Wastral
