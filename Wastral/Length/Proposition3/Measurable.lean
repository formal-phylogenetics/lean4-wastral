module

public import Wastral.Length.Model
public import Wastral.Basic.MeasureTheory.CountablePiecewise
public import Mathlib.Data.List.InsertIdx

/-!
# Measurability of the gene tree of the coalescent with times

The true gene tree `QuartetSpeciesTree.geneTree S ω` is built from the sources `ω` by finitely
many comparisons of sums of waiting times and by the choices of the coalescing pairs. Its
*shape* (its set of taxa and its clusters) takes countably many values on measurable sets of
sources, and the height of each of its clusters is a measurable function of the sources
(`QuartetSpeciesTree.goodTree_geneTree`). The proof follows the construction: a list of
lineages is *good* when the list of their shapes has measurable fibers and their heights are
measurable, and each step of `coalesceIn` keeps lists good.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics
open scoped Classical

namespace Wastral

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- The shape of a timed tree: its set of taxa and its clusters. -/
def shape (T : TimedTree X) : Finset X × Finset (Finset X) := (T.tree.leafSet, T.tree.clusters)

theorem shape_join (u v : TimedTree X) (t : ℝ) :
    (u.join v t).shape = (u.shape.1 ∪ v.shape.1, insert (u.shape.1 ∪ v.shape.1)
      (u.shape.2 ∪ v.shape.2)) := by
  simp [shape, join, GeneTree.leafSet_node, GeneTree.clusters]

theorem height_join (u v : TimedTree X) (t : ℝ) (C : Finset X) :
    (u.join v t).height C =
      if C = u.shape.1 ∪ v.shape.1 then t else if C ∈ u.shape.2 then u.height C
      else v.height C := rfl

end TimedTree

open TimedTree

section Good

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [DecidableEq X] [Countable X]

/-- A random timed tree is good when its shape has measurable fibers and the height of each of
its clusters is measurable. -/
structure GoodTree (T : Ω → TimedTree X) : Prop where
  shape : ∀ s, MeasurableSet {ω | (T ω).shape = s}
  height : ∀ C, Measurable fun ω => (T ω).height C

/-- A random list of timed trees is good when the list of their shapes has measurable fibers
and their heights are measurable. -/
structure GoodLineages (L : Ω → List (TimedTree X)) : Prop where
  shape : ∀ s, MeasurableSet {ω | (L ω).map TimedTree.shape = s}
  height : ∀ i C, Measurable fun ω => ((L ω).map fun T => T.height C).getD i 0

namespace GoodLineages

/-- Any property of the shapes of a good list defines a measurable set. -/
theorem measurableSet_shape {L : Ω → List (TimedTree X)} (hL : GoodLineages L)
    (P : List (Finset X × Finset (Finset X)) → Prop) :
    MeasurableSet {ω | P ((L ω).map TimedTree.shape)} :=
  measurableSet_preimage_of_countable_fibers hL.shape {s | P s}

/-- The length of a good list has measurable fibers. -/
theorem measurableSet_length {L : Ω → List (TimedTree X)} (hL : GoodLineages L) (n : ℕ) :
    MeasurableSet {ω | (L ω).length = n} := by
  have := hL.measurableSet_shape fun s => s.length = n
  simpa using this

omit [Countable X] in
/-- A constant list is good. -/
theorem const (ls : List (TimedTree X)) : GoodLineages fun _ : Ω => ls :=
  ⟨fun _ => MeasurableSet.const _, fun _ _ => measurable_const⟩

omit [Countable X] in
/-- A list chosen among countably many good lists along measurable fibers is good. -/
theorem comp_countable {β : Type*} [Countable β] {N : Ω → β}
    (hN : ∀ b, MeasurableSet {ω | N ω = b}) {L : β → Ω → List (TimedTree X)}
    (hL : ∀ b, GoodLineages (L b)) : GoodLineages fun ω => L (N ω) ω :=
  ⟨fun s => measurableSet_of_countable_fibers hN fun b => (hL b).shape s,
    fun i C => measurable_of_countable_fibers hN fun b => (hL b).height i C⟩

omit [Countable X] in
/-- An alternative along a measurable set between two good lists is good. -/
theorem ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {L₁ L₂ : Ω → List (TimedTree X)} (h₁ : GoodLineages L₁) (h₂ : GoodLineages L₂) :
    GoodLineages fun ω => if p ω then L₁ ω else L₂ ω := by
  have hN : ∀ b : Bool, MeasurableSet {ω | decide (p ω) = b} := by
    intro b; cases b
    · convert hp.compl using 1; ext ω; simp
    · convert hp using 1; ext ω; simp
  have := comp_countable hN (L := fun b ω => if b then L₁ ω else L₂ ω)
    (fun b => by cases b <;> simpa)
  simpa using this

/-- Erasing a fixed index keeps a list good. -/
theorem eraseIdx {L : Ω → List (TimedTree X)} (hL : GoodLineages L) (j : ℕ) :
    GoodLineages fun ω => (L ω).eraseIdx j := by
  refine ⟨fun s => ?_, fun i C => ?_⟩
  · simp_rw [← List.eraseIdx_map]
    exact hL.measurableSet_shape fun s' => s'.eraseIdx j = s
  · simp_rw [← List.eraseIdx_map, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
    by_cases hij : i < j
    · simpa [hij, List.getD_eq_getElem?_getD] using hL.height i C
    · simpa [hij, List.getD_eq_getElem?_getD] using hL.height (i + 1) C

/-- The concatenation of two good lists is good. -/
theorem append {L₁ L₂ : Ω → List (TimedTree X)} (h₁ : GoodLineages L₁) (h₂ : GoodLineages L₂) :
    GoodLineages fun ω => L₁ ω ++ L₂ ω := by
  refine ⟨fun s => ?_, fun i C => ?_⟩
  · have hN : ∀ b : List (Finset X × Finset (Finset X)) × List (Finset X × Finset (Finset X)),
        MeasurableSet {ω | ((L₁ ω).map TimedTree.shape, (L₂ ω).map TimedTree.shape) = b} := by
      intro b
      simp only [Prod.ext_iff, Set.ofPred_and]
      exact (h₁.shape _).inter (h₂.shape _)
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

/-- The lineage at a fixed position of a good list (a leaf at height `0` past its end) is
good. -/
theorem getD {L : Ω → List (TimedTree X)} (hL : GoodLineages L) (i : ℕ) (x : X) :
    GoodTree fun ω => (L ω).getD i (.leaf x 0) := by
  refine ⟨fun s => ?_, fun C => ?_⟩
  · have := hL.measurableSet_shape fun s' => s'.getD i (TimedTree.leaf x 0).shape = s
    simpa [List.getD_eq_getElem?_getD, Option.getD_map] using this
  · have := hL.height i C
    have e : ∀ ω, ((L ω).getD i (.leaf x 0)).height C =
        ((L ω).map fun T => T.height C).getD i 0 := by
      intro ω
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (L ω)[i]? <;> rfl
    simp_rw [e]
    exact this

end GoodLineages

namespace GoodTree

/-- A good tree alone is a good list. -/
theorem singleton {T : Ω → TimedTree X} (hT : GoodTree T) : GoodLineages fun ω => [T ω] := by
  refine ⟨fun s => ?_, fun i C => ?_⟩
  · have := measurableSet_preimage_of_countable_fibers hT.shape {s' | [s'] = s}
    simpa using this
  · rcases i with _ | i
    · simpa using hT.height C
    · simp

/-- Joining two good trees at a measurable height gives a good tree. -/
theorem join {u v : Ω → TimedTree X} (hu : GoodTree u) (hv : GoodTree v) {t : Ω → ℝ}
    (ht : Measurable t) : GoodTree fun ω => (u ω).join (v ω) (t ω) := by
  have hN : ∀ b : (Finset X × Finset (Finset X)) × (Finset X × Finset (Finset X)),
      MeasurableSet {ω | ((u ω).shape, (v ω).shape) = b} := by
    intro b
    have : {ω | ((u ω).shape, (v ω).shape) = b} =
        {ω | (u ω).shape = b.1} ∩ {ω | (v ω).shape = b.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [this]
    exact (hu.shape _).inter (hv.shape _)
  refine ⟨fun s => ?_, fun C => ?_⟩
  · have := measurableSet_preimage_of_countable_fibers hN
      {b | (b.1.1 ∪ b.2.1, insert (b.1.1 ∪ b.2.1) (b.1.2 ∪ b.2.2)) = s}
    simpa [TimedTree.shape_join] using this
  · have := measurable_of_countable_fibers hN (g := fun b ω => if C = b.1.1 ∪ b.2.1 then t ω
      else if C ∈ b.1.2 then (u ω).height C else (v ω).height C) fun b => by
      by_cases h1 : C = b.1.1 ∪ b.2.1
      · simpa [h1] using ht
      · by_cases h2 : C ∈ b.1.2
        · simpa [h1, h2] using hu.height C
        · simpa [h1, h2] using hv.height C
    simpa [TimedTree.height_join] using this

end GoodTree

omit [Countable X] in
/-- `mergeLineages` as an alternative on the length of the list. -/
theorem mergeLineages_eq (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) (x : X) :
    mergeLineages ls i j t =
      if i < ls.length ∧ j < ls.length then
        (ls.eraseIdx j).eraseIdx i ++ [(ls.getD i (.leaf x 0)).join (ls.getD j (.leaf x 0)) t]
      else ls := by
  unfold mergeLineages
  by_cases hi : i < ls.length <;> by_cases hj : j < ls.length
  · simp [hi, hj, List.getD_eq_getElem?_getD]
  all_goals simp [hi, hj]

namespace GoodLineages

/-- Merging the lineages at two fixed positions at a measurable height keeps a list good. -/
theorem merge {L : Ω → List (TimedTree X)} (hL : GoodLineages L) (i j : ℕ) {t : Ω → ℝ}
    (ht : Measurable t) (x : X) : GoodLineages fun ω => mergeLineages (L ω) i j (t ω) := by
  simp_rw [mergeLineages_eq _ i j _ x]
  have hB : MeasurableSet {ω | i < (L ω).length ∧ j < (L ω).length} := by
    simpa using hL.measurableSet_shape fun s => i < s.length ∧ j < s.length
  exact GoodLineages.ite (p := fun ω => i < (L ω).length ∧ j < (L ω).length) hB
    (((hL.eraseIdx j).eraseIdx i).append ((hL.getD i x).join (hL.getD j x) ht).singleton) hL

/-- The measurable set where the next coalescence comes before the top of the population. -/
theorem _root_.Wastral.measurableSet_coe_lt_top {t : Ω → ℝ} (ht : Measurable t)
    (top : WithTop ℝ) : MeasurableSet {ω | ((t ω : ℝ) : WithTop ℝ) < top} := by
  cases top with
  | top => simp
  | coe y =>
    simp only [WithTop.coe_lt_coe]
    exact measurableSet_lt ht measurable_const

/-- One population of the coalescent, run for at most `k` coalescences, keeps lists good. -/
theorem coalesceIn {wait : Ω → ℕ → ℝ} (hw : ∀ n, Measurable fun ω => wait ω n)
    {pick : Ω → ℕ → ℕ} (hp : ∀ n m, MeasurableSet {ω | pick ω n = m}) (top : WithTop ℝ)
    (x : X) : ∀ (k : ℕ) {t : Ω → ℝ}, Measurable t → ∀ {L : Ω → List (TimedTree X)},
      GoodLineages L → GoodLineages fun ω => Wastral.coalesceIn (wait ω) (pick ω) top k (t ω) (L ω)
  | 0, t, ht, L, hL => by simpa [Wastral.coalesceIn] using hL
  | k + 1, t, ht, L, hL => by
    have hN : ∀ b : ℕ × ℕ,
        MeasurableSet {ω | ((L ω).length, pick ω (L ω).length) = b} := by
      intro b
      have : {ω | ((L ω).length, pick ω (L ω).length) = b} =
          {ω | (L ω).length = b.1} ∩ {ω | pick ω b.1 = b.2} := by
        ext ω
        simp only [Prod.ext_iff, Set.mem_setOf_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
      rw [this]
      exact (hL.measurableSet_length _).inter (hp _ _)
    have key := GoodLineages.comp_countable hN
      (L := fun b ω => if 2 ≤ b.1 ∧ ((t ω + wait ω b.1 : ℝ) : WithTop ℝ) < top then
        Wastral.coalesceIn (wait ω) (pick ω) top k (t ω + wait ω b.1)
          (mergeLineages (L ω) ((lineagePairs b.1).getD b.2 (0, 1)).1
            ((lineagePairs b.1).getD b.2 (0, 1)).2 (t ω + wait ω b.1))
      else L ω) fun b => by
        refine GoodLineages.ite ?_ ?_ hL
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
    (hL : GoodLineages L) :
    GoodLineages fun ω => Wastral.coalescePopulation (wait ω) (pick ω) top (t ω) (L ω) :=
  GoodLineages.comp_countable hL.measurableSet_length
    (L := fun n ω => Wastral.coalesceIn (wait ω) (pick ω) top n (t ω) (L ω))
    fun n => coalesceIn hw hp top x n ht hL

/-- The first lineage of a good list (a leaf at height `0` if it is empty) is good. -/
theorem headD {L : Ω → List (TimedTree X)} (hL : GoodLineages L) (x : X) :
    GoodTree fun ω => (L ω).headD (.leaf x 0) := by
  have e : ∀ ω, (L ω).headD (.leaf x 0) = (L ω).getD 0 (.leaf x 0) := by
    intro ω; cases L ω <;> rfl
  simp_rw [e]
  exact hL.getD 0 x

end GoodLineages

end Good

namespace Sources

/-- The waiting times are measurable functions of the sources. -/
theorem measurable_wait (P : Fin 3) (n : ℕ) : Measurable fun ω : Sources => ω.wait P n := by
  unfold wait clock
  fun_prop

/-- The choices of the coalescing pairs have measurable fibers. -/
theorem measurableSet_pick (P : Fin 3) (n m : ℕ) :
    MeasurableSet {ω : Sources | ω.pick P n = m} := by
  unfold pick pick3 pick4
  by_cases h3 : n = 3
  · simp only [h3, ↓reduceIte]
    exact measurableSet_preimage_of_countable_fibers (N := fun ω : Sources => ω.2.1 P)
      (fun b => measurableSet_eq_fun (by fun_prop) measurable_const) {k | (k : ℕ) = m}
  · by_cases h4 : n = 4
    · simp only [h3, h4, ↓reduceIte]
      exact measurableSet_preimage_of_countable_fibers (N := fun ω : Sources => ω.2.2 P)
        (fun b => measurableSet_eq_fun (by fun_prop) measurable_const) {k | (k : ℕ) = m}
    · simp only [h3, h4, ↓reduceIte]
      exact MeasurableSet.const _

end Sources

namespace QuartetSpeciesTree

/-- **The gene tree is a measurable function of the sources**: its shape has measurable fibers
and the heights of its clusters are measurable. -/
theorem goodTree_geneTree (S : QuartetSpeciesTree) : GoodTree S.geneTree := by
  have hw := Sources.measurable_wait
  have hp := Sources.measurableSet_pick
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    have pq := GoodLineages.coalescePopulation (hw 0) (hp 0) (f : WithTop ℝ) (0 : Fin 4)
      (t := fun _ => 0) measurable_const (GoodLineages.const (Ω := Sources) [.leaf 0 (-la), .leaf 1 (-lb)])
    have qr := GoodLineages.coalescePopulation (hw 1) (hp 1) ((f + y₀ : ℝ) : WithTop ℝ)
      (0 : Fin 4) (t := fun _ => f) measurable_const (pq.append (GoodLineages.const [.leaf 2 (f - lc)]))
    have r := GoodLineages.coalescePopulation (hw 2) (hp 2) ⊤ (0 : Fin 4)
      (t := fun _ => f + y₀) measurable_const (qr.append (GoodLineages.const [.leaf 3 (f + y₀ - ld)]))
    exact r.headD 0
  | balanced x₀ y₀ la lb lc ld =>
    have pr := GoodLineages.coalescePopulation (hw 0) (hp 0) (x₀ : WithTop ℝ) (0 : Fin 4)
      (t := fun _ => 0) measurable_const (GoodLineages.const (Ω := Sources) [.leaf 0 (-la), .leaf 1 (-lb)])
    have qr := GoodLineages.coalescePopulation (hw 1) (hp 1) (x₀ : WithTop ℝ) (0 : Fin 4)
      (t := fun _ => x₀ - y₀) measurable_const (GoodLineages.const (Ω := Sources)
        [.leaf 2 (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)])
    have r := GoodLineages.coalescePopulation (hw 2) (hp 2) ⊤ (0 : Fin 4)
      (t := fun _ => x₀) measurable_const (pr.append qr)
    exact r.headD 0

end QuartetSpeciesTree

end Wastral
