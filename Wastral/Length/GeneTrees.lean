module

public import Wastral.Length.HTree

/-!
# The gene trees of the coalescent on a four-taxon species tree, case by case

The gene tree `QuartetSpeciesTree.geneTree S ω` written as an explicit term (`HTree`) of the waiting
times and the choices of pairs it reads: `catHTree` for the caterpillar, `balHTree` for the
balanced tree. The cases are those of the process: whether `a` and `b` coalesce in their first
population, how many lineages leave the second, and which pairs coalesce above the root.
-/

@[expose] public noncomputable section

open Finset Phylogenetics

namespace Wastral

/-! ### One step of the coalescent in a population -/

section Steps

variable {X : Type*} [DecidableEq X]

theorem lineagePairs_two : lineagePairs 2 = [(0, 1)] := rfl

theorem lineagePairs_three : lineagePairs 3 = [(0, 1), (0, 2), (1, 2)] := rfl

theorem lineagePairs_four :
    lineagePairs 4 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)] := rfl

theorem coalesceIn_single (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (n : ℕ) (t : ℝ)
    (u : TimedTree X) : coalesceIn wait pick top n t [u] = [u] := by
  cases n <;> simp [coalesceIn]

theorem coalesceIn_pair (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (n : ℕ) (t : ℝ)
    (u v : TimedTree X) :
    coalesceIn (ω.wait P) (ω.pick P) top (n + 1) t [u, v] =
      if ((t + ω.clock P 0 : ℝ) : WithTop ℝ) < top then [u.join v (t + ω.clock P 0)]
      else [u, v] := by
  have hw : ω.wait P 2 = ω.clock P 0 := rfl
  by_cases h : ((t + ω.clock P 0 : ℝ) : WithTop ℝ) < top
  · simp only [coalesceIn, List.length_cons, List.length_nil, hw, h, and_true, ite_true]
    simp [Sources.pick, pairAt, lineagePairs_two, mergeLineages, coalesceIn_single]
  · simp only [coalesceIn, List.length_cons, List.length_nil, hw, h, and_false, ite_false]

/-- The lineages left after the pair `j` of three lineages coalesces at the height `s`. -/
def afterThree (u v w : TimedTree X) (s : ℝ) : Fin 3 → List (TimedTree X)
  | 0 => [w, u.join v s]
  | 1 => [v, u.join w s]
  | 2 => [u, v.join w s]

theorem coalesceIn_triple (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (n : ℕ) (t : ℝ)
    (u v w : TimedTree X) :
    coalesceIn (ω.wait P) (ω.pick P) top (n + 1) t [u, v, w] =
      if ((t + ω.clock P 1 : ℝ) : WithTop ℝ) < top then
        coalesceIn (ω.wait P) (ω.pick P) top n (t + ω.clock P 1)
          (afterThree u v w (t + ω.clock P 1) (ω.pick3 P))
      else [u, v, w] := by
  have hw : ω.wait P 3 = ω.clock P 1 := rfl
  have hp : ω.pick P 3 = ω.pick3 P := rfl
  by_cases h : ((t + ω.clock P 1 : ℝ) : WithTop ℝ) < top
  · simp only [coalesceIn, List.length_cons, List.length_nil, hw, hp, h, and_true, ite_true]
    generalize ω.pick3 P = p
    fin_cases p <;> simp [pairAt, lineagePairs_three, mergeLineages, afterThree]
  · simp only [coalesceIn, List.length_cons, List.length_nil, hw, h, and_false, ite_false]

/-- The lineages left after the pair `k` of four lineages coalesces at the height `s`. -/
def afterFour (u v w x : TimedTree X) (s : ℝ) : Fin 6 → List (TimedTree X)
  | 0 => [w, x, u.join v s]
  | 1 => [v, x, u.join w s]
  | 2 => [u, x, v.join w s]
  | 3 => [v, w, u.join x s]
  | 4 => [u, w, v.join x s]
  | 5 => [u, v, w.join x s]

theorem coalesceIn_quad (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (n : ℕ) (t : ℝ)
    (u v w x : TimedTree X) :
    coalesceIn (ω.wait P) (ω.pick P) top (n + 1) t [u, v, w, x] =
      if ((t + ω.clock P 2 : ℝ) : WithTop ℝ) < top then
        coalesceIn (ω.wait P) (ω.pick P) top n (t + ω.clock P 2)
          (afterFour u v w x (t + ω.clock P 2) (ω.pick4 P))
      else [u, v, w, x] := by
  have hw : ω.wait P 4 = ω.clock P 2 := rfl
  have hp : ω.pick P 4 = ω.pick4 P := rfl
  by_cases h : ((t + ω.clock P 2 : ℝ) : WithTop ℝ) < top
  · simp only [coalesceIn, List.length_cons, List.length_nil, hw, hp, h, and_true, ite_true]
    generalize ω.pick4 P = p
    fin_cases p <;> simp [pairAt, lineagePairs_four, mergeLineages, afterFour]
  · simp only [coalesceIn, List.length_cons, List.length_nil, hw, h, and_false, ite_false]

theorem coalescePopulation_pair (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (t : ℝ)
    (u v : TimedTree X) :
    coalescePopulation (ω.wait P) (ω.pick P) top t [u, v] =
      if ((t + ω.clock P 0 : ℝ) : WithTop ℝ) < top then [u.join v (t + ω.clock P 0)]
      else [u, v] :=
  coalesceIn_pair ω P top 1 t u v

theorem coalescePopulation_triple (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (t : ℝ)
    (u v w : TimedTree X) :
    coalescePopulation (ω.wait P) (ω.pick P) top t [u, v, w] =
      if ((t + ω.clock P 1 : ℝ) : WithTop ℝ) < top then
        coalesceIn (ω.wait P) (ω.pick P) top 2 (t + ω.clock P 1)
          (afterThree u v w (t + ω.clock P 1) (ω.pick3 P))
      else [u, v, w] :=
  coalesceIn_triple ω P top 2 t u v w

theorem coalescePopulation_quad (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (t : ℝ)
    (u v w x : TimedTree X) :
    coalescePopulation (ω.wait P) (ω.pick P) top t [u, v, w, x] =
      if ((t + ω.clock P 2 : ℝ) : WithTop ℝ) < top then
        coalesceIn (ω.wait P) (ω.pick P) top 3 (t + ω.clock P 2)
          (afterFour u v w x (t + ω.clock P 2) (ω.pick4 P))
      else [u, v, w, x] :=
  coalesceIn_quad ω P top 3 t u v w x

theorem coalesceIn_two (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (t : ℝ)
    (u v : TimedTree X) :
    coalesceIn (ω.wait P) (ω.pick P) top 2 t [u, v] =
      if ((t + ω.clock P 0 : ℝ) : WithTop ℝ) < top then [u.join v (t + ω.clock P 0)]
      else [u, v] :=
  coalesceIn_pair ω P top 1 t u v

theorem coalesceIn_three (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (t : ℝ)
    (u v w : TimedTree X) :
    coalesceIn (ω.wait P) (ω.pick P) top 3 t [u, v, w] =
      if ((t + ω.clock P 1 : ℝ) : WithTop ℝ) < top then
        coalesceIn (ω.wait P) (ω.pick P) top 2 (t + ω.clock P 1)
          (afterThree u v w (t + ω.clock P 1) (ω.pick3 P))
      else [u, v, w] :=
  coalesceIn_triple ω P top 2 t u v w

end Steps

/-! ### The explicit terms -/

namespace HTree

/-- The two lineages left after the pair `j` of three lineages coalesces at the height `s`. -/
def mergeThree (u v w : HTree) (s : ℝ) : Fin 3 → HTree × HTree
  | 0 => (w, u.node v s)
  | 1 => (v, u.node w s)
  | 2 => (u, v.node w s)

/-- Three lineages in the root population from the height `r`: the pair `j` coalesces after `e`,
the last two after `d` more. -/
def rootThree (u v w : HTree) (r e d : ℝ) (j : Fin 3) : HTree :=
  (mergeThree u v w (r + e) j).1.node (mergeThree u v w (r + e) j).2 (r + e + d)

/-- The three lineages left after the pair `k` of four lineages coalesces at the height `s`. -/
def mergeFour (u v w x : HTree) (s : ℝ) : Fin 6 → HTree × HTree × HTree
  | 0 => (w, x, u.node v s)
  | 1 => (v, x, u.node w s)
  | 2 => (u, x, v.node w s)
  | 3 => (v, w, u.node x s)
  | 4 => (u, w, v.node x s)
  | 5 => (u, v, w.node x s)

/-- Four lineages in the root population from the height `r`: the pair `k` coalesces after `g`,
then three lineages as in `rootThree`. -/
def rootFour (u v w x : HTree) (r g e d : ℝ) (k : Fin 6) (j : Fin 3) : HTree :=
  rootThree (mergeFour u v w x (r + g) k).1 (mergeFour u v w x (r + g) k).2.1
    (mergeFour u v w x (r + g) k).2.2 (r + g) e d j

end HTree

open HTree

/-- **The gene tree of the caterpillar** `(((a, b) p, c) q, d) r` as an explicit term of the
waiting times `a₀` (`p–q`, two lineages), `b₀`, `c₀` (`q–r`, two and three lineages), `d₀`, `e₀`,
`g₀` (root, two, three and four lineages) and the pairs `i` (`q–r`), `j`, `k` (root, among three
and four lineages). Heights from `p`. -/
def catHTree (f y₀ a₀ b₀ c₀ d₀ e₀ g₀ : ℝ) (i j : Fin 3) (k : Fin 6) : HTree :=
  if a₀ < f then
    if b₀ < y₀ then
      ((((leaf 0).node (leaf 1) a₀).node (leaf 2) (f + b₀)).node (leaf 3) (f + y₀ + d₀))
    else rootThree ((leaf 0).node (leaf 1) a₀) (leaf 2) (leaf 3) (f + y₀) e₀ d₀ j
  else if c₀ < y₀ then
    if c₀ + b₀ < y₀ then
      (((mergeThree (leaf 0) (leaf 1) (leaf 2) (f + c₀) i).1.node
        (mergeThree (leaf 0) (leaf 1) (leaf 2) (f + c₀) i).2 (f + c₀ + b₀)).node (leaf 3)
          (f + y₀ + d₀))
    else rootThree (mergeThree (leaf 0) (leaf 1) (leaf 2) (f + c₀) i).1
      (mergeThree (leaf 0) (leaf 1) (leaf 2) (f + c₀) i).2 (leaf 3) (f + y₀) e₀ d₀ j
  else rootFour (leaf 0) (leaf 1) (leaf 2) (leaf 3) (f + y₀) g₀ e₀ d₀ k j

/-- The heights of the leaves of the caterpillar, from `p`. -/
def catLeafHeight (f y₀ la lb lc ld : ℝ) : Fin 4 → ℝ := ![-la, -lb, f - lc, f + y₀ - ld]

/-- **The gene tree of the balanced tree** `((a, b) p, (c, d) q) r` as an explicit term of the
waiting times `a₀` (`p–r`, two lineages), `b₀` (`q–r`, two lineages), `d₀`, `e₀`, `g₀` (root, two,
three and four lineages) and the pairs `j`, `k` (root, among three and four lineages). Heights from
`p`. -/
def balHTree (x₀ y₀ a₀ b₀ d₀ e₀ g₀ : ℝ) (j : Fin 3) (k : Fin 6) : HTree :=
  if a₀ < x₀ then
    if b₀ < y₀ then
      ((leaf 0).node (leaf 1) a₀).node ((leaf 2).node (leaf 3) (x₀ - y₀ + b₀)) (x₀ + d₀)
    else rootThree ((leaf 0).node (leaf 1) a₀) (leaf 2) (leaf 3) x₀ e₀ d₀ j
  else if b₀ < y₀ then
    rootThree (leaf 0) (leaf 1) ((leaf 2).node (leaf 3) (x₀ - y₀ + b₀)) x₀ e₀ d₀ j
  else rootFour (leaf 0) (leaf 1) (leaf 2) (leaf 3) x₀ g₀ e₀ d₀ k j

/-- The heights of the leaves of the balanced tree, from `p`. -/
def balLeafHeight (x₀ y₀ la lb lc ld : ℝ) : Fin 4 → ℝ :=
  ![-la, -lb, x₀ - y₀ - lc, x₀ - y₀ - ld]

/-! ### The terms are well timed -/

namespace HTree

variable {h : Fin 4 → ℝ}

theorem leafs_rootThree (u v w : HTree) (r e d : ℝ) (j : Fin 3) :
    (rootThree u v w r e d j).leafs = u.leafs ∪ v.leafs ∪ w.leafs := by
  fin_cases j <;> simp only [rootThree, mergeThree, leafs_node] <;> ext x <;> simp <;> tauto

theorem wellTimed_rootThree {u v w : HTree} (hu : u.WellTimed h) (hv : v.WellTimed h)
    (hw : w.WellTimed h) (huv : Disjoint u.leafs v.leafs) (huw : Disjoint u.leafs w.leafs)
    (hvw : Disjoint v.leafs w.leafs) {r e d : ℝ} (htu : u.top h ≤ r) (htv : v.top h ≤ r)
    (htw : w.top h ≤ r) (he : 0 ≤ e) (hd : 0 ≤ d) (j : Fin 3) :
    (rootThree u v w r e d j).WellTimed h := by
  have := huv.symm
  have := huw.symm
  have := hvw.symm
  fin_cases j <;>
    simp only [rootThree, mergeThree, wellTimed_node_iff, top_node, leafs_node,
      disjoint_union_right] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try constructorm* _ ∧ _) <;>
    first | assumption | linarith

theorem leafs_rootFour (u v w x : HTree) (r g e d : ℝ) (k : Fin 6) (j : Fin 3) :
    (rootFour u v w x r g e d k j).leafs = u.leafs ∪ v.leafs ∪ w.leafs ∪ x.leafs := by
  fin_cases k <;> simp only [rootFour, mergeFour, leafs_rootThree, leafs_node] <;> ext y <;>
    simp <;> tauto

theorem wellTimed_rootFour {u v w x : HTree} (hu : u.WellTimed h) (hv : v.WellTimed h)
    (hw : w.WellTimed h) (hx : x.WellTimed h) (huv : Disjoint u.leafs v.leafs)
    (huw : Disjoint u.leafs w.leafs) (hux : Disjoint u.leafs x.leafs)
    (hvw : Disjoint v.leafs w.leafs) (hvx : Disjoint v.leafs x.leafs)
    (hwx : Disjoint w.leafs x.leafs) {r g e d : ℝ} (htu : u.top h ≤ r) (htv : v.top h ≤ r)
    (htw : w.top h ≤ r) (htx : x.top h ≤ r) (hg : 0 ≤ g) (he : 0 ≤ e) (hd : 0 ≤ d)
    (k : Fin 6) (j : Fin 3) :
    (rootFour u v w x r g e d k j).WellTimed h := by
  have := huv.symm
  have := huw.symm
  have := hux.symm
  have := hvw.symm
  have := hvx.symm
  have := hwx.symm
  fin_cases k <;> simp only [rootFour, mergeFour] <;>
    refine wellTimed_rootThree ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he hd j <;>
    (try simp only [wellTimed_node_iff, top_node, leafs_node, disjoint_union_right]) <;>
    (try constructorm* _ ∧ _) <;>
    first | assumption | linarith

end HTree

theorem catHTree_wellTimed {f y₀ la lb lc ld : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y₀) (hla : 0 ≤ la)
    (hlb : 0 ≤ lb) (hlc : 0 ≤ lc) (hld : 0 ≤ ld) {a b c d e g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hg : 0 < g) (i j : Fin 3) (k : Fin 6) :
    (catHTree f y₀ a b c d e g i j k).WellTimed (catLeafHeight f y₀ la lb lc ld) := by
  have h0 : catLeafHeight f y₀ la lb lc ld 0 = -la := rfl
  have h1 : catLeafHeight f y₀ la lb lc ld 1 = -lb := rfl
  have h2 : catLeafHeight f y₀ la lb lc ld 2 = f - lc := rfl
  have h3 : catLeafHeight f y₀ la lb lc ld 3 = f + y₀ - ld := rfl
  unfold catHTree
  split_ifs with h1' h2' h3' h4'
  · simp only [wellTimed_node_iff, wellTimed_leaf, top_node, top_leaf, leafs_node, leafs_leaf,
      h0, h1, h2, h3]
    constructorm* _ ∧ _ <;> first | trivial | linarith
  · refine HTree.wellTimed_rootThree ?_ (wellTimed_leaf _ _) (wellTimed_leaf _ _) ?_ ?_ ?_ ?_ ?_ ?_
      he.le hd.le j <;>
    simp only [wellTimed_node_iff, wellTimed_leaf, top_node, top_leaf, leafs_node, leafs_leaf,
      h0, h1, h2, h3] <;>
    (try constructorm* _ ∧ _) <;> first | trivial | linarith
  · fin_cases i <;> simp only [mergeThree, wellTimed_node_iff, wellTimed_leaf, top_node, top_leaf,
      leafs_node, leafs_leaf, h0, h1, h2, h3] <;>
    constructorm* _ ∧ _ <;> first | trivial | linarith
  · fin_cases i <;> simp only [mergeThree] <;>
    refine HTree.wellTimed_rootThree ?_ ?_ (wellTimed_leaf _ _) ?_ ?_ ?_ ?_ ?_ ?_
      he.le hd.le j <;>
    simp only [wellTimed_node_iff, wellTimed_leaf, top_node, top_leaf, leafs_node, leafs_leaf,
      h0, h1, h2, h3] <;>
    (try constructorm* _ ∧ _) <;> first | trivial | linarith
  · refine HTree.wellTimed_rootFour (wellTimed_leaf _ _) (wellTimed_leaf _ _) (wellTimed_leaf _ _)
      (wellTimed_leaf _ _) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ hg.le he.le hd.le k j <;>
    simp only [top_leaf, h0, h1, h2, h3] <;> linarith

theorem catHTree_leafs (f y₀ a b c d e g : ℝ) (i j : Fin 3) (k : Fin 6) :
    (catHTree f y₀ a b c d e g i j k).leafs = univ := by
  unfold catHTree
  split_ifs <;> fin_cases i <;>
    simp only [mergeThree, HTree.leafs_rootThree, HTree.leafs_rootFour, leafs_node, leafs_leaf] <;>
    decide

theorem balHTree_wellTimed {x₀ y₀ la lb lc ld : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ y₀) (hla : 0 ≤ la)
    (hlb : 0 ≤ lb) (hlc : 0 ≤ lc) (hld : 0 ≤ ld) {a b d e g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e) (hg : 0 < g) (j : Fin 3) (k : Fin 6) :
    (balHTree x₀ y₀ a b d e g j k).WellTimed (balLeafHeight x₀ y₀ la lb lc ld) := by
  have h0 : balLeafHeight x₀ y₀ la lb lc ld 0 = -la := rfl
  have h1 : balLeafHeight x₀ y₀ la lb lc ld 1 = -lb := rfl
  have h2 : balLeafHeight x₀ y₀ la lb lc ld 2 = x₀ - y₀ - lc := rfl
  have h3 : balLeafHeight x₀ y₀ la lb lc ld 3 = x₀ - y₀ - ld := rfl
  unfold balHTree
  split_ifs with h1' h2' h3'
  · simp only [wellTimed_node_iff, wellTimed_leaf, top_node, top_leaf, leafs_node, leafs_leaf,
      h0, h1, h2, h3]
    constructorm* _ ∧ _ <;> first | trivial | linarith
  · refine HTree.wellTimed_rootThree ?_ (wellTimed_leaf _ _) (wellTimed_leaf _ _) ?_ ?_ ?_ ?_ ?_ ?_
      he.le hd.le j <;>
    simp only [wellTimed_node_iff, wellTimed_leaf, top_node, top_leaf, leafs_node, leafs_leaf,
      h0, h1, h2, h3] <;>
    (try constructorm* _ ∧ _) <;> first | trivial | linarith
  · refine HTree.wellTimed_rootThree (wellTimed_leaf _ _) (wellTimed_leaf _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      he.le hd.le j <;>
    simp only [wellTimed_node_iff, wellTimed_leaf, top_node, top_leaf, leafs_node, leafs_leaf,
      h0, h1, h2, h3] <;>
    (try constructorm* _ ∧ _) <;> first | trivial | linarith
  · refine HTree.wellTimed_rootFour (wellTimed_leaf _ _) (wellTimed_leaf _ _) (wellTimed_leaf _ _)
      (wellTimed_leaf _ _) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ hg.le he.le hd.le k j <;>
    simp only [top_leaf, h0, h1, h2, h3] <;> linarith

theorem balHTree_leafs (x₀ y₀ a b d e g : ℝ) (j : Fin 3) (k : Fin 6) :
    (balHTree x₀ y₀ a b d e g j k).leafs = univ := by
  unfold balHTree
  split_ifs <;>
    simp only [HTree.leafs_rootThree, HTree.leafs_rootFour, leafs_node, leafs_leaf] <;>
    decide

/-! ### The terms depend measurably on the waiting times -/

section Measurable

open MeasureTheory

variable {V : Type*} [MeasurableSpace V]

theorem HTree.MeasTerm.rootThree {F G H : V → HTree} (hF : MeasTerm F) (hG : MeasTerm G)
    (hH : MeasTerm H) {r e d : V → ℝ} (hr : Measurable r) (he : Measurable e) (hd : Measurable d)
    (j : Fin 3) : MeasTerm fun v => HTree.rootThree (F v) (G v) (H v) (r v) (e v) (d v) j := by
  fin_cases j <;> simp only [HTree.rootThree, mergeThree] <;>
    refine MeasTerm.node ?_ (MeasTerm.node ?_ ?_ (hr.add he)) ((hr.add he).add hd) <;> assumption

theorem HTree.MeasTerm.rootFour {F G H K : V → HTree} (hF : MeasTerm F) (hG : MeasTerm G)
    (hH : MeasTerm H) (hK : MeasTerm K) {r g e d : V → ℝ} (hr : Measurable r)
    (hg : Measurable g) (he : Measurable e) (hd : Measurable d) (k : Fin 6) (j : Fin 3) :
    MeasTerm fun v => HTree.rootFour (F v) (G v) (H v) (K v) (r v) (g v) (e v) (d v) k j := by
  fin_cases k <;> simp only [HTree.rootFour, mergeFour] <;>
    refine MeasTerm.rootThree ?_ ?_ ?_ (hr.add hg) he hd j <;>
    first | assumption | exact MeasTerm.node (by assumption) (by assumption) (hr.add hg)

theorem measTerm_catHTree (f y₀ : ℝ) (i j : Fin 3) (k : Fin 6) :
    HTree.MeasTerm fun v : Fin 6 → ℝ =>
      catHTree f y₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k := by
  have m : ∀ n : Fin 6, Measurable fun v : Fin 6 → ℝ => v n := fun n => measurable_pi_apply n
  unfold catHTree
  refine MeasTerm.ite (measurableSet_lt (m 0) measurable_const) ?_ ?_
  · refine MeasTerm.ite (measurableSet_lt (m 1) measurable_const) ?_ ?_
    · exact MeasTerm.node (MeasTerm.node (MeasTerm.node (MeasTerm.leaf 0) (MeasTerm.leaf 1) (m 0))
        (MeasTerm.leaf 2) (measurable_const.add (m 1))) (MeasTerm.leaf 3)
        (measurable_const.add (m 3))
    · exact MeasTerm.rootThree (MeasTerm.node (MeasTerm.leaf 0) (MeasTerm.leaf 1) (m 0))
        (MeasTerm.leaf 2) (MeasTerm.leaf 3) measurable_const (m 4) (m 3) j
  · refine MeasTerm.ite (measurableSet_lt (m 2) measurable_const) ?_ ?_
    · refine MeasTerm.ite (measurableSet_lt ((m 2).add (m 1)) measurable_const) ?_ ?_
      · fin_cases i <;> simp only [mergeThree] <;>
          exact MeasTerm.node (MeasTerm.node (MeasTerm.leaf _) (MeasTerm.node (MeasTerm.leaf _)
            (MeasTerm.leaf _) (measurable_const.add (m 2)))
            ((measurable_const.add (m 2)).add (m 1)))
            (MeasTerm.leaf 3) (measurable_const.add (m 3))
      · fin_cases i <;> simp only [mergeThree] <;>
          exact MeasTerm.rootThree (MeasTerm.leaf _) (MeasTerm.node (MeasTerm.leaf _)
            (MeasTerm.leaf _) (measurable_const.add (m 2))) (MeasTerm.leaf 3) measurable_const (m 4)
            (m 3) j
    · exact MeasTerm.rootFour (MeasTerm.leaf 0) (MeasTerm.leaf 1) (MeasTerm.leaf 2)
        (MeasTerm.leaf 3) measurable_const (m 5) (m 4) (m 3) k j

theorem measTerm_balHTree (x₀ y₀ : ℝ) (j : Fin 3) (k : Fin 6) :
    HTree.MeasTerm fun v : Fin 6 → ℝ => balHTree x₀ y₀ (v 0) (v 1) (v 3) (v 4) (v 5) j k := by
  have m : ∀ n : Fin 6, Measurable fun v : Fin 6 → ℝ => v n := fun n => measurable_pi_apply n
  unfold balHTree
  refine MeasTerm.ite (measurableSet_lt (m 0) measurable_const) ?_ ?_
  · refine MeasTerm.ite (measurableSet_lt (m 1) measurable_const) ?_ ?_
    · exact MeasTerm.node (MeasTerm.node (MeasTerm.leaf 0) (MeasTerm.leaf 1) (m 0))
        (MeasTerm.node (MeasTerm.leaf 2) (MeasTerm.leaf 3) (measurable_const.add (m 1)))
        (measurable_const.add (m 3))
    · exact MeasTerm.rootThree (MeasTerm.node (MeasTerm.leaf 0) (MeasTerm.leaf 1) (m 0))
        (MeasTerm.leaf 2) (MeasTerm.leaf 3) measurable_const (m 4) (m 3) j
  · refine MeasTerm.ite (measurableSet_lt (m 1) measurable_const) ?_ ?_
    · exact MeasTerm.rootThree (MeasTerm.leaf 0) (MeasTerm.leaf 1)
        (MeasTerm.node (MeasTerm.leaf 2) (MeasTerm.leaf 3) (measurable_const.add (m 1)))
        measurable_const (m 4) (m 3) j
    · exact MeasTerm.rootFour (MeasTerm.leaf 0) (MeasTerm.leaf 1) (MeasTerm.leaf 2)
        (MeasTerm.leaf 3) measurable_const (m 5) (m 4) (m 3) k j

end Measurable

namespace QuartetSpeciesTree

theorem geneTree_caterpillar (f y₀ la lb lc ld : ℝ) (ω : Sources) :
    (caterpillar f y₀ la lb lc ld).geneTree ω =
      (catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0) (ω.clock 2 1)
        (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)).toTimed
        (catLeafHeight f y₀ la lb lc ld) := by
  simp only [geneTree, coalescePopulation_pair, catHTree]
  -- the lemmas that run the root population
  have hroot3 : ∀ (t : ℝ) (u v w : TimedTree (Fin 4)) (j : Fin 3),
      coalesceIn (ω.wait 2) (ω.pick 2) ⊤ 2 (t + ω.clock 2 1)
          (afterThree u v w (t + ω.clock 2 1) j) =
        [(afterThree u v w (t + ω.clock 2 1) j).headD u |>.join
          ((afterThree u v w (t + ω.clock 2 1) j).getD 1 u) (t + ω.clock 2 1 + ω.clock 2 0)] := by
    intro t u v w j
    fin_cases j <;> simp only [afterThree, coalesceIn_two, WithTop.coe_lt_top, ite_true] <;> rfl
  have hroot4 : ∀ (t : ℝ) (u v w x : TimedTree (Fin 4)) (k : Fin 6),
      coalesceIn (ω.wait 2) (ω.pick 2) ⊤ 3 (t + ω.clock 2 2)
          (afterFour u v w x (t + ω.clock 2 2) k) =
        coalesceIn (ω.wait 2) (ω.pick 2) ⊤ 2 (t + ω.clock 2 2 + ω.clock 2 1)
          (afterThree ((afterFour u v w x (t + ω.clock 2 2) k).headD u)
            ((afterFour u v w x (t + ω.clock 2 2) k).getD 1 u)
            ((afterFour u v w x (t + ω.clock 2 2) k).getD 2 u)
            (t + ω.clock 2 2 + ω.clock 2 1) (ω.pick3 2)) := by
    intro t u v w x k
    fin_cases k <;> simp only [afterFour, coalesceIn_three, WithTop.coe_lt_top, ite_true] <;> rfl
  by_cases ha : ω.clock 0 0 < f
  · simp only [zero_add, WithTop.coe_lt_coe, ha, ite_true, List.cons_append, List.nil_append,
      coalescePopulation_pair, add_lt_add_iff_left]
    by_cases hb : ω.clock 1 0 < y₀
    · simp [hb, coalescePopulation_pair, toTimed, catLeafHeight]
    · simp only [hb, ite_false, List.cons_append, List.nil_append, coalescePopulation_triple,
        WithTop.coe_lt_top, ite_true, hroot3]
      generalize ω.pick3 2 = j
      fin_cases j <;> simp [afterThree, rootThree, mergeThree, toTimed, catLeafHeight]
  · simp only [zero_add, WithTop.coe_lt_coe, ha, ite_false, List.cons_append, List.nil_append,
      coalescePopulation_triple, add_lt_add_iff_left]
    by_cases hc : ω.clock 1 1 < y₀
    · simp only [hc, ite_true]
      by_cases hcb : ω.clock 1 1 + ω.clock 1 0 < y₀
      · have hcb' : f + ω.clock 1 1 + ω.clock 1 0 < f + y₀ := by linarith
        simp only [hcb, ite_true]
        generalize ω.pick3 1 = i
        fin_cases i <;> simp only [afterThree, mergeThree, coalesceIn_two, WithTop.coe_lt_coe,
          hcb', ite_true, List.cons_append, List.nil_append, coalescePopulation_pair,
          WithTop.coe_lt_top] <;> simp [toTimed, catLeafHeight]
      · have hcb' : ¬ f + ω.clock 1 1 + ω.clock 1 0 < f + y₀ := by linarith
        simp only [hcb, ite_false]
        generalize ω.pick3 1 = i
        fin_cases i <;> simp only [afterThree, mergeThree, coalesceIn_two, hcb',
          WithTop.coe_lt_coe, ite_false, List.cons_append, List.nil_append,
          coalescePopulation_triple, WithTop.coe_lt_top, ite_true] <;>
        · generalize ω.pick3 2 = j
          fin_cases j <;> simp [rootThree, mergeThree, toTimed, catLeafHeight, coalesceIn_two]
    · simp only [hc, ite_false, List.cons_append, List.nil_append, coalescePopulation_quad,
        WithTop.coe_lt_top, ite_true, hroot4, rootFour]
      generalize ω.pick3 2 = j
      generalize ω.pick4 2 = k
      fin_cases k <;> fin_cases j <;>
        simp [afterFour, mergeFour, afterThree, rootThree, mergeThree, coalesceIn_two, toTimed,
          catLeafHeight]

theorem geneTree_balanced (x₀ y₀ la lb lc ld : ℝ) (ω : Sources) :
    (balanced x₀ y₀ la lb lc ld).geneTree ω =
      (balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
        (ω.pick3 2) (ω.pick4 2)).toTimed (balLeafHeight x₀ y₀ la lb lc ld) := by
  simp only [geneTree, coalescePopulation_pair, balHTree]
  have hroot3 : ∀ (t : ℝ) (u v w : TimedTree (Fin 4)) (j : Fin 3),
      coalesceIn (ω.wait 2) (ω.pick 2) ⊤ 2 (t + ω.clock 2 1)
          (afterThree u v w (t + ω.clock 2 1) j) =
        [(afterThree u v w (t + ω.clock 2 1) j).headD u |>.join
          ((afterThree u v w (t + ω.clock 2 1) j).getD 1 u) (t + ω.clock 2 1 + ω.clock 2 0)] := by
    intro t u v w j
    fin_cases j <;> simp only [afterThree, coalesceIn_two, WithTop.coe_lt_top, ite_true] <;> rfl
  have hroot4 : ∀ (t : ℝ) (u v w x : TimedTree (Fin 4)) (k : Fin 6),
      coalesceIn (ω.wait 2) (ω.pick 2) ⊤ 3 (t + ω.clock 2 2)
          (afterFour u v w x (t + ω.clock 2 2) k) =
        coalesceIn (ω.wait 2) (ω.pick 2) ⊤ 2 (t + ω.clock 2 2 + ω.clock 2 1)
          (afterThree ((afterFour u v w x (t + ω.clock 2 2) k).headD u)
            ((afterFour u v w x (t + ω.clock 2 2) k).getD 1 u)
            ((afterFour u v w x (t + ω.clock 2 2) k).getD 2 u)
            (t + ω.clock 2 2 + ω.clock 2 1) (ω.pick3 2)) := by
    intro t u v w x k
    fin_cases k <;> simp only [afterFour, coalesceIn_three, WithTop.coe_lt_top, ite_true] <;> rfl
  have hb' : ((x₀ - y₀ + ω.clock 1 0 : ℝ) : WithTop ℝ) < (x₀ : WithTop ℝ) ↔ ω.clock 1 0 < y₀ := by
    rw [WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith
  simp only [zero_add, WithTop.coe_lt_coe, hb']
  by_cases ha : ω.clock 0 0 < x₀ <;> by_cases hb : ω.clock 1 0 < y₀ <;>
    simp only [ha, hb, ite_true, ite_false, List.cons_append, List.nil_append,
      coalescePopulation_pair, coalescePopulation_triple, coalescePopulation_quad,
      WithTop.coe_lt_top, hroot3, hroot4, rootThree, rootFour]
  · simp [toTimed, balLeafHeight]
  · generalize ω.pick3 2 = j
    fin_cases j <;> simp [afterThree, mergeThree, toTimed, balLeafHeight]
  · generalize ω.pick3 2 = j
    fin_cases j <;> simp [afterThree, mergeThree, toTimed, balLeafHeight]
  · generalize ω.pick3 2 = j
    generalize ω.pick4 2 = k
    fin_cases k <;> fin_cases j <;>
      simp [afterFour, mergeFour, afterThree, mergeThree, toTimed, balLeafHeight]

end QuartetSpeciesTree

end Wastral
