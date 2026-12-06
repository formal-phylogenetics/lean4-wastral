module

public import Wastral.Algorithm.NaivePlacement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Running times (Propositions 4 and 7, Corollary 2)

Zhang, Mirarab 2022, Methods "Dynamic Programming" (Proposition 4 and the remark after it) and the
proof of Proposition 4 in the supplement (Proposition 7, Corollary 2).

## The cost model

Operations are counted as the paper counts them: one unit for each gene tree node that
`UpdateCounters` visits (the leaf, then each node of the walk of `RecursiveUpdate`, so a call on the
gene tree `G` costs at most `H_G + 1`, `H_G = treeHeight G` the height), and one unit for each table
entry that a dynamic program can examine (`dpCost`). The paper's analysis leaves the dynamic
programs out; they are counted here, and they do not change the bounds. The counters are the fields
`calls` and `visits` of the state, and the field `cost` of the outputs of `Place` and
`NaivePlacement`.

## The claims

* `updateCounters_visits_le`: `UpdateCounters` on `G` takes `O(H_G)` time.
* Proposition 7 (`colorNode_calls_le`): `ColorNode` on a node `w` calls `UpdateCounters` at most
  `C |L_w| (log |L_w| + 1)` times on each gene tree, with `C = 9 ≥ 6 / log 2` (natural logarithm),
  so at most `9 k |L_w| (log |L_w| + 1)` times in all and in `O(k H |L_w| log |L_w|)` time.
* Corollary 2 (`placeSpecies_cost_le`): `Place` on a tree with `n` species takes
  `O(Σ_G (H_G + 1) n log n)` time.
* Proposition 4 (`naivePlacement_cost_le`): `NaivePlacement` takes `O(r Σ_G (H_G + 1) n² log n)`
  time on `n` species; with `H_G = O(log n)` (balanced gene trees) this is `O(r k n² log² n)`, and
  always `O(r k n³ log n)` (`H_G < n`).

The bounds assume that every species is a leaf of some gene tree: otherwise `Place` can fail to
return a tree (`placeState_dpScore_eq_bot`), and the following rounds run on what it returns.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*}

/-- The height `H_G` of a rooted gene tree: the largest number of edges from the root to a leaf. -/
def treeHeight : GeneTree X → ℕ
  | .leaf _ => 0
  | .node l r => max (treeHeight l) (treeHeight r) + 1

/-- The height of a gene tree is less than its number of leaves. -/
theorem treeHeight_lt_length_leaves (t : GeneTree X) : treeHeight t < t.leaves.length := by
  induction t with
  | leaf x => simp [treeHeight, GeneTree.leaves]
  | node l r ihl ihr =>
    have := l.one_le_length_leaves
    have := r.one_le_length_leaves
    simp only [treeHeight, GeneTree.leaves, List.length_append]
    omega

variable [DecidableEq X] {k : ℕ}

/-- A gene tree with distinct leaf labels has height less than its number of leaves. -/
theorem treeHeight_lt_card_leafSet {G : GeneTreeData X} (hG : G.tree.leaves.Nodup) :
    treeHeight G.tree < G.leafSet.card := by
  rw [GeneTreeData.leafSet, GeneTree.leafSet, List.toFinset_card_of_nodup hG]
  exact treeHeight_lt_length_leaves _

/-- Lines 28-40 at one node leave the counts of calls and visits unchanged. -/
theorem lineStep_visits (G : GeneTreeData X) (g : Fin k) (b : Bool) (l r : GeneTree X)
    (σ : State X k) (x : Color) : (lineStep G g b l r σ x).visits = σ.visits := rfl

theorem lineStep_calls (G : GeneTreeData X) (g : Fin k) (b : Bool) (l r : GeneTree X)
    (σ : State X k) (x : Color) : (lineStep G g b l r σ x).calls = σ.calls := rfl

/-- A node step visits one node and calls nothing. -/
theorem nodeStep_visits (G : GeneTreeData X) (g : Fin k) (b : Bool) (l r : GeneTree X)
    (σ : State X k) : (nodeStep G g b l r σ).visits = σ.visits + 1 := rfl

theorem nodeStep_calls (G : GeneTreeData X) (g : Fin k) (b : Bool) (l r : GeneTree X)
    (σ : State X k) : (nodeStep G g b l r σ).calls = σ.calls := rfl

/-- `RecursiveUpdate` in the subtree `t` visits at most `height t` nodes. -/
theorem recursiveUpdate_visits_le (G : GeneTreeData X) (g : Fin k) (j : X) :
    ∀ (b : Bool) (t : GeneTree X) (σ : State X k),
      (recursiveUpdate G g j b t σ).visits ≤ σ.visits + treeHeight t
  | b, .leaf _, σ => by simp [recursiveUpdate]
  | b, .node l r, σ => by
    have hl := recursiveUpdate_visits_le G g j false l σ
    have hr := recursiveUpdate_visits_le G g j false r σ
    rw [recursiveUpdate]
    simp only [treeHeight]
    split_ifs
    · rw [nodeStep_visits]; omega
    · rw [nodeStep_visits]; omega
    · omega

/-- `RecursiveUpdate` makes no call to `UpdateCounters`. -/
theorem recursiveUpdate_calls (G : GeneTreeData X) (g : Fin k) (j : X) :
    ∀ (b : Bool) (t : GeneTree X) (σ : State X k), (recursiveUpdate G g j b t σ).calls = σ.calls
  | b, .leaf _, σ => by simp [recursiveUpdate]
  | b, .node l r, σ => by
    rw [recursiveUpdate]
    split_ifs
    · rw [nodeStep_calls, recursiveUpdate_calls G g j false l σ]
    · rw [nodeStep_calls, recursiveUpdate_calls G g j false r σ]
    · rfl

/-- **`UpdateCounters` takes `O(H_G)` time** (proof of Proposition 7): it visits the leaf and the
nodes from its parent to the root, at most `H_G + 1` nodes. -/
theorem updateCounters_visits_le (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color)
    (σ : State X k) :
    (updateCounters G g j x σ).visits ≤ σ.visits + treeHeight G.tree + 1 := by
  rw [updateCounters]
  refine (recursiveUpdate_visits_le G g j true G.tree _).trans ?_
  simp only
  omega

/-- `UpdateCounters` on the gene tree `g` is one call on `g`. -/
theorem updateCounters_calls (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color)
    (σ : State X k) :
    (updateCounters G g j x σ).calls = Function.update σ.calls g (σ.calls g + 1) := by
  rw [updateCounters, recursiveUpdate_calls]

/-- `Σ_G calls_G (H_G + 1)`: the node visits that the calls to `UpdateCounters` of a state may
make. -/
def callWeight (𝒢 : Fin k → GeneTreeData X) (σ : State X k) : ℕ :=
  ∑ g, σ.calls g * (treeHeight (𝒢 g).tree + 1)

/-- `σ'` is reached from `σ` with at most `H_G + 1` node visits for each call to `UpdateCounters` on
the gene tree `G`. -/
def VisitsBounded (𝒢 : Fin k → GeneTreeData X) (σ σ' : State X k) : Prop :=
  σ'.visits + callWeight 𝒢 σ ≤ σ.visits + callWeight 𝒢 σ'

omit [DecidableEq X] in
theorem VisitsBounded.refl (𝒢 : Fin k → GeneTreeData X) (σ : State X k) : VisitsBounded 𝒢 σ σ :=
  le_refl _

omit [DecidableEq X] in
theorem VisitsBounded.trans {𝒢 : Fin k → GeneTreeData X} {σ₁ σ₂ σ₃ : State X k}
    (h₁ : VisitsBounded 𝒢 σ₁ σ₂) (h₂ : VisitsBounded 𝒢 σ₂ σ₃) : VisitsBounded 𝒢 σ₁ σ₃ := by
  unfold VisitsBounded at *
  omega

/-- One call to `UpdateCounters` on the gene tree `G` visits at most `H_G + 1` nodes. -/
theorem visitsBounded_updateCounters (𝒢 : Fin k → GeneTreeData X) (g : Fin k) (j : X) (x : Color)
    (σ : State X k) : VisitsBounded 𝒢 σ (updateCounters (𝒢 g) g j x σ) := by
  have hv := updateCounters_visits_le (𝒢 g) g j x σ
  have hc : callWeight 𝒢 (updateCounters (𝒢 g) g j x σ) =
      callWeight 𝒢 σ + (treeHeight (𝒢 g).tree + 1) := by
    unfold callWeight
    rw [updateCounters_calls]
    have : ∀ g', Function.update σ.calls g (σ.calls g + 1) g' * (treeHeight (𝒢 g').tree + 1) =
        σ.calls g' * (treeHeight (𝒢 g').tree + 1) +
          if g' = g then treeHeight (𝒢 g').tree + 1 else 0 := by
      intro g'
      by_cases h : g' = g
      · subst h; simp [add_mul]
      · simp [h]
    rw [Finset.sum_congr rfl fun g' _ => this g', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  unfold VisitsBounded
  omega

/-- The nodes visited by a computation are at most `H_G + 1` for each call to `UpdateCounters` on
the gene tree `G`: this holds for `ColorLeafSet`, hence for every procedure of Algorithm S1. -/
theorem colorLeafSet_visits_le (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) :
    (colorLeafSet 𝒢 L x T σ).visits + ∑ g, σ.calls g * (treeHeight (𝒢 g).tree + 1) ≤
      σ.visits + ∑ g, (colorLeafSet 𝒢 L x T σ).calls g * (treeHeight (𝒢 g).tree + 1) := by
  change VisitsBounded 𝒢 σ (colorLeafSet 𝒢 L x T σ)
  unfold colorLeafSet
  generalize List.finRange k = gs
  induction gs generalizing σ with
  | nil => exact VisitsBounded.refl 𝒢 σ
  | cons g gs ih =>
    rw [List.foldl_cons]
    refine VisitsBounded.trans ?_ (ih _)
    generalize (L ∩ (𝒢 g).leafSet).toList = js
    induction js generalizing σ with
    | nil => exact VisitsBounded.refl 𝒢 σ
    | cons j js ihj =>
      rw [List.foldl_cons]
      refine VisitsBounded.trans ?_ (ihj _)
      cases T with
      | none => exact visitsBounded_updateCounters 𝒢 g j x σ
      | some t => exact visitsBounded_updateCounters 𝒢 g j x σ

variable [Fintype X]

/-! ### Proposition 7 -/

/-- `childPair` returns a pair of children, the larger first. -/
theorem isChildPair_childPair {R : Finset (Finset X)} {w : Finset X} (h : HasChildPair R w) :
    IsChildPair R w (childPair R w).1 (childPair R w).2 := by
  rw [childPair, dite_eq_left h]
  exact h.choose_spec.choose_spec

/-- In a laminar family, two children of a node are disjoint. -/
theorem IsChildPair.disjoint {R : Finset (Finset X)} {w u v : Finset X}
    (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) (h : IsChildPair R w u v) :
    Disjoint u v := by
  obtain ⟨hu, hv, huv, -⟩ := h
  rw [mem_childClusters] at hu hv
  rcases hlam u hu.1 v hv.1 with h | h | h
  · exact absurd hv.2.1 (hu.2.2 v hv.1 (ssubset_of_subset_of_ne h huv))
  · exact absurd hu.2.1 (hv.2.2 u hu.1 (ssubset_of_subset_of_ne h (Ne.symm huv)))
  · exact h

/-- The inequality of the induction step of Proposition 7: for children of sizes `a ≥ b ≥ 1` of a
node of size `n ≥ a + b`, `C a (log a + 1) + C b (log b + 1) + 3 (b + 1) ≤ C n (log n + 1)` with
`C = 9 ≥ 6 / log 2`. -/
theorem prop7_step_le {a b n : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (hn : a + b ≤ n) :
    9 * (a : ℝ) * (Real.log a + 1) + 9 * b * (Real.log b + 1) + 3 * (b + 1) ≤
      9 * n * (Real.log n + 1) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hn' : (a : ℝ) + b ≤ n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) < a := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hloga : Real.log a ≤ Real.log n := Real.log_le_log ha0 (by linarith)
  have hlogb : Real.log b + Real.log 2 ≤ Real.log n := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have e1 : 9 * (a : ℝ) * (Real.log a + 1) ≤ 9 * a * (Real.log n + 1) := by gcongr
  have e2 : 9 * (b : ℝ) * (Real.log b + 1) ≤ 9 * b * (Real.log n - Real.log 2 + 1) := by
    gcongr
    linarith
  have e3 : 9 * ((a : ℝ) + b) * (Real.log n + 1) ≤ 9 * n * (Real.log n + 1) := by gcongr
  have e4 : 6 * (b : ℝ) ≤ 9 * b * Real.log 2 := by nlinarith
  nlinarith

/-- A node of size `m` costs at most `9 m (log m + 1)`, at least `m`. -/
theorem le_nine_mul_log (m : ℕ) : (m : ℝ) ≤ 9 * m * (Real.log m + 1) := by
  have := Real.log_natCast_nonneg m
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith

/-- **Proposition 7** (`supp:prop7`), for any laminar family of nonempty clusters and a set `I` of
at most one new species: `ColorNode` on `w` calls `UpdateCounters` on each gene tree at most
`9 |w| (log |w| + 1)` times. -/
theorem colorNode_calls_le_of_laminar (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    (hne : ∀ U ∈ R, U.Nonempty) (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    (LS : Finset X) {I : Finset X} (hI : I.card ≤ 1) (g : Fin k) (w : Finset X)
    (σ : State X k) :
    ((colorNode 𝒢 R LS I w σ).calls g : ℝ) ≤ σ.calls g + 9 * w.card * (Real.log w.card + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, w.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w σ with | _ n ih =>
  rw [colorNode]
  split_ifs with h
  · have hp := isChildPair_childPair h
    have hdisj := hp.disjoint hlam
    obtain ⟨hu, hv, -, hcard⟩ := hp
    rw [mem_childClusters] at hu hv
    set u := (childPair R w).1
    set v := (childPair R w).2
    have hvne : 1 ≤ v.card := card_pos.2 (hne v hv.1)
    have huvw : u.card + v.card ≤ w.card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset hu.2.1.subset hv.2.1.subset)
    have h1 := ih v.card (hn ▸ card_lt_card hv.2.1) v σ rfl
    have h3 := ih u.card (hn ▸ card_lt_card hu.2.1) u
      (colorLeafSet 𝒢 v 2 none (colorNode 𝒢 R LS I v σ)) rfl
    have hvL : ∀ L : Finset X, ((v ∩ L).card : ℝ) ≤ v.card := fun L => by
      exact_mod_cast card_le_card inter_subset_left
    have hIL : ∀ L : Finset X, ((I ∩ L).card : ℝ) ≤ 1 := fun L => by
      exact_mod_cast (card_le_card inter_subset_left).trans hI
    dsimp only
    simp only [colorLeafSet_calls, Nat.cast_add] at h3 ⊢
    have := prop7_step_le hvne hcard huvw
    have := hvL (𝒢 g).leafSet
    have := hIL (𝒢 g).leafSet
    linarith
  · rw [colorLeafSet_calls, Nat.cast_add]
    have : ((w ∩ (𝒢 g).leafSet).card : ℝ) ≤ w.card := by
      exact_mod_cast card_le_card inter_subset_left
    have := le_nine_mul_log w.card
    rw [hn] at *
    linarith

omit [Fintype X] in
/-- `ColorLeafSet` visits at most `H_G + 1` nodes for each of its calls to `UpdateCounters` on
`G`. -/
theorem visitsBounded_colorLeafSet (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) :
    VisitsBounded 𝒢 σ (colorLeafSet 𝒢 L x T σ) :=
  colorLeafSet_visits_le 𝒢 L x T σ

/-- `ColorNode` visits at most `H_G + 1` nodes for each of its calls to `UpdateCounters` on `G`. -/
theorem visitsBounded_colorNode (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X))
    (LS I w : Finset X) (σ : State X k) : VisitsBounded 𝒢 σ (colorNode 𝒢 R LS I w σ) := by
  obtain ⟨n, hn⟩ : ∃ n, w.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w σ with | _ n ih =>
  rw [colorNode]
  split_ifs with h
  · obtain ⟨hu, hv, -, -⟩ := isChildPair_childPair h
    rw [mem_childClusters] at hu hv
    dsimp only
    set u := (childPair R w).1
    set v := (childPair R w).2
    have s1 := ih v.card (hn ▸ card_lt_card hv.2.1) v σ rfl
    set σ₁ := colorNode 𝒢 R LS I v σ
    have s2 := visitsBounded_colorLeafSet 𝒢 v 2 none σ₁
    set σ₂ := colorLeafSet 𝒢 v 2 none σ₁
    have s3 := ih u.card (hn ▸ card_lt_card hu.2.1) u σ₂ rfl
    set σ₃ := colorNode 𝒢 R LS I u σ₂
    have s4 := visitsBounded_colorLeafSet 𝒢 v 1 (some (u, I ∪ v, LS \ w)) σ₃
    set σ₄ := colorLeafSet 𝒢 v 1 (some (u, I ∪ v, LS \ w)) σ₃
    have s5 := visitsBounded_colorLeafSet 𝒢 I 0 (some (I ∪ u, v, LS \ w)) σ₄
    set σ₅ := colorLeafSet 𝒢 I 0 (some (I ∪ u, v, LS \ w)) σ₄
    have s6 := visitsBounded_colorLeafSet 𝒢 I 2 (some (u, v, I ∪ (LS \ w))) σ₅
    set σ₆ := colorLeafSet 𝒢 I 2 (some (u, v, I ∪ (LS \ w))) σ₅
    have s7 := visitsBounded_colorLeafSet 𝒢 I 1 none σ₆
    set σ₇ := colorLeafSet 𝒢 I 1 none σ₆
    have s8 := visitsBounded_colorLeafSet 𝒢 v 0 (some (w, I, LS \ w)) σ₇
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
  · exact visitsBounded_colorLeafSet _ _ _ _ _

/-- **Proposition 7** (`supp:prop7`, the running time), for any laminar family of nonempty clusters
and at most one new species: the running time of `ColorNode` from the number of its calls to
`UpdateCounters`. -/
theorem colorNode_visits_le_of_laminar (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    (hne : ∀ U ∈ R, U.Nonempty) (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    (LS : Finset X) {I : Finset X} (hI : I.card ≤ 1) (w : Finset X) (σ : State X k) :
    ((colorNode 𝒢 R LS I w σ).visits : ℝ) ≤
      σ.visits +
        (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (9 * w.card * (Real.log w.card + 1)) := by
  have hb : ((colorNode 𝒢 R LS I w σ).visits + callWeight 𝒢 σ : ℝ) ≤
      σ.visits + callWeight 𝒢 (colorNode 𝒢 R LS I w σ) := by
    exact_mod_cast visitsBounded_colorNode 𝒢 R LS I w σ
  have hc : (callWeight 𝒢 (colorNode 𝒢 R LS I w σ) : ℝ) ≤
      callWeight 𝒢 σ +
        (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (9 * w.card * (Real.log w.card + 1)) := by
    unfold callWeight
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have := colorNode_calls_le_of_laminar 𝒢 hne hlam LS hI g w σ
    have h0 : (0 : ℝ) ≤ (treeHeight (𝒢 g).tree : ℝ) + 1 := by positivity
    nlinarith
  linarith

/-- **Proposition 7** (`supp:prop7`), on one gene tree. `ColorNode` on the node `w` of a rooted
binary tree `S` calls `UpdateCounters` on each gene tree at most `C |L_w| (log |L_w| + 1)` times,
with `C = 9 ≥ 6 / log 2`: by induction, `3(|L_v| + 1)` calls besides those of the two recursive
calls, `v` the smaller child. -/
theorem colorNode_calls_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)} {LS : Finset X}
    (hR : IsBinaryClusterTree univ LS R) {w : Finset X} (hw : w ∈ R) (i : X) (σ : State X k)
    (g : Fin k) :
    ((colorNode 𝒢 R LS {i} w σ).calls g : ℝ) ≤
      σ.calls g + 9 * w.card * (Real.log w.card + 1) := by
  have _ := hw
  exact colorNode_calls_le_of_laminar 𝒢 hR.nonempty hR.laminar LS (card_singleton i).le g w σ

/-- **Proposition 7** (`supp:prop7`). `ColorNode` on the node `w` calls `UpdateCounters` at most
`9 k |L_w| (log |L_w| + 1)` times. -/
theorem colorNode_calls_sum_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) {w : Finset X} (hw : w ∈ R) (i : X)
    (σ : State X k) :
    ((∑ g, (colorNode 𝒢 R LS {i} w σ).calls g : ℕ) : ℝ) ≤
      ∑ g, (σ.calls g : ℝ) + 9 * k * w.card * (Real.log w.card + 1) := by
  push_cast
  have : (9 * k * w.card * (Real.log w.card + 1) : ℝ) =
      ∑ _g : Fin k, 9 * (w.card : ℝ) * (Real.log w.card + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [this, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => colorNode_calls_le 𝒢 hR hw i σ g

/-- **Proposition 7** (`supp:prop7`), the running time: `ColorNode` on the node `w` takes
`O(k H |L_w| log |L_w|)` time, at most `Σ_G (H_G + 1) · 9 |L_w| (log |L_w| + 1)` node visits. -/
theorem colorNode_visits_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)} {LS : Finset X}
    (hR : IsBinaryClusterTree univ LS R) {w : Finset X} (hw : w ∈ R) (i : X) (σ : State X k) :
    ((colorNode 𝒢 R LS {i} w σ).visits : ℝ) ≤
      σ.visits +
        (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (9 * w.card * (Real.log w.card + 1)) := by
  have _ := hw
  exact colorNode_visits_le_of_laminar 𝒢 hR.nonempty hR.laminar LS (card_singleton i).le w σ

/-! ### Corollary 2 -/

/-- The tripartitions that `ColorNode` records at the node `w`: those of lines 20, 21, 22 and 24 for
an internal node, that of line 14 for a leaf. -/
def nodeEntries (R : Finset (Finset X)) (LS I w : Finset X) : Finset (Tripartition X) :=
  if HasChildPair R w then
    {((childPair R w).1, I ∪ (childPair R w).2, LS \ w),
      (I ∪ (childPair R w).1, (childPair R w).2, LS \ w),
      ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)),
      (w, I, LS \ w)}
  else {(w, I, LS \ w)}

theorem placeEntries_eq_biUnion (R : Finset (Finset X)) (LS I : Finset X) :
    placeEntries R LS I = R.biUnion (nodeEntries R LS I) := rfl

theorem card_nodeEntries_le (R : Finset (Finset X)) (LS I w : Finset X) :
    (nodeEntries R LS I w).card ≤ 4 := by
  unfold nodeEntries
  split_ifs
  · exact card_le_four
  · simp

/-- `ColorLeafSet` assigns the table only at its tripartition. -/
theorem colorLeafSet_W_isSome_of_mem (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    {T : Option (Tripartition X)} {σ : State X k} {E : Finset (Tripartition X)}
    (hT : ∀ t', T = some t' → t' ∈ E) {t : Tripartition X}
    (h : ((colorLeafSet 𝒢 L x T σ).W t).isSome) : (σ.W t).isSome ∨ t ∈ E := by
  by_cases hTt : T = some t
  · exact Or.inr (hT t hTt)
  · rw [colorLeafSet_W_of_ne 𝒢 L x T σ hTt] at h
    exact Or.inl h

/-- The entries that `ColorNode` on `w` assigns are among the entries of `w` and of the nodes of
`R`. -/
theorem colorNode_W_isSome (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X))
    (LS I w : Finset X) (σ : State X k) {t : Tripartition X}
    (h : ((colorNode 𝒢 R LS I w σ).W t).isSome) :
    (σ.W t).isSome ∨ t ∈ (insert w R).biUnion (nodeEntries R LS I) := by
  obtain ⟨n, hn⟩ : ∃ n, w.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w σ with | _ n ih =>
  rw [colorNode] at h
  split_ifs at h with hc
  · obtain ⟨hu, hv, -, -⟩ := isChildPair_childPair hc
    rw [mem_childClusters] at hu hv
    dsimp only at h
    set u := (childPair R w).1
    set v := (childPair R w).2
    set E := (insert w R).biUnion (nodeEntries R LS I)
    have hw : ∀ t', t' ∈ nodeEntries R LS I w → t' ∈ E := fun t' ht' =>
      mem_biUnion.2 ⟨w, mem_insert_self _ _, ht'⟩
    have hent : nodeEntries R LS I w =
        {(u, I ∪ v, LS \ w), (I ∪ u, v, LS \ w), (u, v, I ∪ (LS \ w)), (w, I, LS \ w)} := by
      simp only [nodeEntries, hc, ↓reduceIte, u, v]
    have hsub : ∀ c ∈ R, (insert c R).biUnion (nodeEntries R LS I) ⊆ E := fun c hc => by
      rw [insert_eq_of_mem hc]
      exact biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _)
    have hnone : ∀ t', (none : Option (Tripartition X)) = some t' → t' ∈ E := by simp
    have hsome : ∀ s ∈ nodeEntries R LS I w, ∀ t', some s = some t' → t' ∈ E := by
      rintro s hs t' ⟨⟩
      exact hw s hs
    rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ (hsome _ (by rw [hent]; simp)) h with h | h
    swap; · exact Or.inr h
    rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ hnone h with h | h
    swap; · exact Or.inr h
    rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ (hsome _ (by rw [hent]; simp)) h with h | h
    swap; · exact Or.inr h
    rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ (hsome _ (by rw [hent]; simp)) h with h | h
    swap; · exact Or.inr h
    rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ (hsome _ (by rw [hent]; simp)) h with h | h
    swap; · exact Or.inr h
    rcases ih u.card (hn ▸ card_lt_card hu.2.1) u _ h rfl with h | h
    swap; · exact Or.inr (hsub u hu.1 h)
    rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ hnone h with h | h
    swap; · exact Or.inr h
    rcases ih v.card (hn ▸ card_lt_card hv.2.1) v _ h rfl with h | h
    · exact Or.inl h
    · exact Or.inr (hsub v hv.1 h)
  · refine colorLeafSet_W_isSome_of_mem 𝒢 _ _ ?_ h
    rintro t' ⟨⟩
    exact mem_biUnion.2 ⟨w, mem_insert_self _ _, by simp [nodeEntries, hc]⟩

/-- The entries of the table of `Place` are among the entries of the root `L_S` and of the nodes
of `R`. -/
theorem placeState_W_isSome (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X))
    (LS I : Finset X) {t : Tripartition X} (h : ((placeState 𝒢 R LS I).W t).isSome) :
    t ∈ (insert LS R).biUnion (nodeEntries R LS I) := by
  rcases colorNode_W_isSome 𝒢 R LS I LS _ h with h | h
  · rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ (E := ∅) (by simp) h with h | h
    · rcases colorLeafSet_W_isSome_of_mem 𝒢 _ _ (E := ∅) (by simp) h with h | h
      · simp [State.init] at h
      · simp at h
    · simp at h
  · exact h

/-- The table of `Place` has at most four entries per node of `R` and four for the root. -/
theorem card_dom_placeState_le (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X))
    (LS I : Finset X) :
    (univ.filter fun t => ((placeState 𝒢 R LS I).W t).isSome).card ≤ 4 * (insert LS R).card := by
  calc (univ.filter fun t => ((placeState 𝒢 R LS I).W t).isSome).card
      ≤ ((insert LS R).biUnion (nodeEntries R LS I)).card :=
        card_le_card fun t ht => placeState_W_isSome 𝒢 R LS I (mem_filter.1 ht).2
    _ ≤ ∑ w ∈ insert LS R, (nodeEntries R LS I w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ insert LS R, 4 := sum_le_sum fun w _ => card_nodeEntries_le R LS I w
    _ = 4 * (insert LS R).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The dynamic program examines at most the entries of the table. -/
theorem dpCost_le_card_dom (W : Table X) (L : Finset X) :
    dpCost W L ≤ (univ.filter fun t => (W t).isSome).card :=
  card_le_card fun _ ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.1⟩

omit [Fintype X] in
/-- A rooted binary tree on `m` species has `2 m - 1` clusters. -/
theorem card_add_one_of_isBinaryClusterTree {𝒞 R : Finset (Finset X)} {C : Finset X}
    (h : IsBinaryClusterTree 𝒞 C R) : R.card + 1 = 2 * C.card := by
  induction h with
  | leaf x => simp
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hdisj : Disjoint RA RB := disjoint_left.2 fun U hUA hUB => by
      obtain ⟨x, hx⟩ := hRA.nonempty U hUA
      exact disjoint_left.1 hAB (hRA.subset U hUA hx) (hRB.subset U hUB hx)
    have hnot : A ∪ B ∉ RA ∪ RB := by
      intro hm
      rcases mem_union.1 hm with hm | hm
      · obtain ⟨y, hy⟩ := hBne
        exact disjoint_left.1 hAB (hRA.subset _ hm (mem_union_right _ hy)) hy
      · obtain ⟨y, hy⟩ := hAne
        exact disjoint_left.1 hAB hy (hRB.subset _ hm (mem_union_left _ hy))
    rw [card_insert_of_notMem hnot, card_union_of_disjoint hdisj, card_union_of_disjoint hAB]
    omega

/-- The table of `Place` has at most four entries per node of `S`, fewer than `8 n` for `n`
species, and so its dynamic program examines fewer than `8 n` entries. -/
theorem dpCost_placeState_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) (i : X) :
    dpCost (placeState 𝒢 R LS {i}).W (LS ∪ {i}) ≤ 8 * LS.card := by
  have h1 := dpCost_le_card_dom (placeState 𝒢 R LS {i}).W (LS ∪ {i})
  have h2 := card_dom_placeState_le 𝒢 R LS {i}
  have h3 := card_add_one_of_isBinaryClusterTree hR
  rw [insert_eq_of_mem hR.self_mem] at h2
  omega

/-- `Place(I, S, 𝒢)` for a laminar family `R` of nonempty clusters and at most one new species: at
most `Σ_G (H_G + 1) (|L_S| + 1 + 9 |L_S| (log |L_S| + 1))` node visits (lines 3-5, Proposition 7)
and at most four table entries per node of `R` and for the root (line 6). -/
theorem placeProc_cost_le_of_laminar (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    (hne : ∀ U ∈ R, U.Nonempty) (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    (LS : Finset X) {I : Finset X} (hI : I.card ≤ 1) :
    ((placeProc 𝒢 R LS I).cost : ℝ) ≤
      (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) *
          (LS.card + 1 + 9 * LS.card * (Real.log LS.card + 1)) +
        4 * (insert LS R).card := by
  set σ₀ := colorLeafSet 𝒢 I 1 none (colorLeafSet 𝒢 LS 2 none (State.init : State X k))
  have hcost : (placeProc 𝒢 R LS I).cost =
      (colorNode 𝒢 R LS I LS σ₀).visits + dpCost (placeState 𝒢 R LS I).W (LS ∪ I) := rfl
  have hv0 : VisitsBounded 𝒢 State.init σ₀ :=
    (visitsBounded_colorLeafSet 𝒢 LS 2 none _).trans (visitsBounded_colorLeafSet 𝒢 I 1 none _)
  have hcalls : ∀ g, σ₀.calls g = (LS ∩ (𝒢 g).leafSet).card + (I ∩ (𝒢 g).leafSet).card := by
    intro g
    simp [σ₀, colorLeafSet_calls, State.init]
  have hv0' : (σ₀.visits : ℝ) ≤
      ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) * (LS.card + 1) := by
    have h : σ₀.visits ≤ callWeight 𝒢 σ₀ := by
      have := hv0
      unfold VisitsBounded at this
      simpa [State.init, callWeight] using this
    refine (Nat.cast_le.2 h).trans ?_
    unfold callWeight
    push_cast
    refine sum_le_sum fun g _ => ?_
    rw [hcalls g, mul_comm]
    have h1 : ((LS ∩ (𝒢 g).leafSet).card : ℝ) ≤ LS.card := by
      exact_mod_cast card_le_card inter_subset_left
    have h2 : ((I ∩ (𝒢 g).leafSet).card : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card inter_subset_left).trans hI
    push_cast
    gcongr
  have hv1 := colorNode_visits_le_of_laminar 𝒢 hne hlam LS hI LS σ₀
  have hdp : (dpCost (placeState 𝒢 R LS I).W (LS ∪ I) : ℝ) ≤ 4 * (insert LS R).card := by
    exact_mod_cast (dpCost_le_card_dom _ _).trans (card_dom_placeState_le 𝒢 R LS I)
  rw [hcost]
  push_cast
  rw [mul_add, sum_mul]
  linarith

/-- **Corollary 2** (`supp:cor2`). For a rooted binary tree `S` with `n` species, `Place` on `S`
takes `O(k H n log n)` time: at most `Σ_G (H_G + 1) · 11 n (log n + 1)` node visits (`n` calls per
gene tree in line 3, one in line 4, Proposition 7 in line 5) and at most `8 n` entries for the
dynamic program. -/
theorem placeSpecies_cost_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) (i : X) :
    ((placeSpecies 𝒢 R LS i).cost : ℝ) ≤
      (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * LS.card * (Real.log LS.card + 1)) +
        8 * LS.card := by
  have h := placeProc_cost_le_of_laminar 𝒢 hR.nonempty hR.laminar LS (card_singleton i).le
  rw [insert_eq_of_mem hR.self_mem] at h
  have hc := card_add_one_of_isBinaryClusterTree hR
  have hLS : (1 : ℝ) ≤ LS.card := by
    have : 1 ≤ LS.card := card_pos.2 ⟨_, (hR.nonempty LS hR.self_mem).choose_spec⟩
    exact_mod_cast this
  have hlog := Real.log_natCast_nonneg LS.card
  have hH : (0 : ℝ) ≤ ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) := sum_nonneg fun g _ => by positivity
  have hR' : (R.card : ℝ) + 1 = 2 * LS.card := by exact_mod_cast hc
  have hle : (LS.card : ℝ) + 1 + 9 * LS.card * (Real.log LS.card + 1) ≤
      11 * LS.card * (Real.log LS.card + 1) := by nlinarith
  have : (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) *
      ((LS.card : ℝ) + 1 + 9 * LS.card * (Real.log LS.card + 1)) ≤
      (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * LS.card * (Real.log LS.card + 1)) :=
    mul_le_mul_of_nonneg_left hle hH
  unfold placeSpecies
  linarith

/-! ### Proposition 4 -/

/-- `m (log m + 1)` is monotone on the natural numbers. -/
theorem natCast_mul_log_add_one_le {m n : ℕ} (h : m ≤ n) :
    (m : ℝ) * (Real.log m + 1) ≤ n * (Real.log n + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := Real.log_natCast_nonneg n
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
    have := Real.log_le_log hm' hmn
    have := Real.log_natCast_nonneg m
    gcongr

/-- The tree on three species of line 5 of Algorithm S2 is a rooted binary tree. -/
theorem isBinaryClusterTree_threeLeafTree {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsBinaryClusterTree univ {a, b, c} (threeLeafTree a b c) := by
  have h₁ : IsBinaryClusterTree univ ({a} ∪ {b}) (insert ({a} ∪ {b}) ({{a}} ∪ {{b}})) :=
    .node (mem_univ _) (mem_univ _) (disjoint_singleton.2 hab) (.leaf a) (.leaf b)
  have h₂ := IsBinaryClusterTree.node (mem_univ _) (mem_univ _) ?_ h₁ (.leaf c)
  · have e1 : ({a} ∪ {b} : Finset X) = {a, b} := by ext; simp
    have e2 : ({a, b} ∪ {c} : Finset X) = {a, b, c} := by ext; simp
    rw [e1, e2] at h₂
    convert h₂ using 1
    ext U
    simp only [threeLeafTree, mem_insert, mem_union, mem_singleton]
    tauto
  · rw [disjoint_singleton_right]
    simp [hac.symm, hbc.symm]

/-- The output of `Place` is a rooted binary tree on `L_S ∪ {i}`, when every species of
`L_S ∪ {i}` is a leaf of some gene tree: some placement is in the search space of the dynamic
program, which then returns a tree of its search space. -/
theorem placeSpecies_isBinaryClusterTree {𝒢 : Fin k → GeneTreeData X} {R : Finset (Finset X)}
    {LS : Finset X} {i : X} (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) :
    IsBinaryClusterTree univ (LS ∪ {i}) (placeSpecies 𝒢 R LS i).tree := by
  have hdom := placeState_W_isSome_iff hR hi hcov
  have hP : place R LS i ∈ placements R i := mem_image_of_mem _ hR.self_mem
  obtain ⟨v, hv⟩ := (isTableTree_iff_mem_placements hR hi hdom _).2 hP
  obtain ⟨v', hv', -⟩ := optimalTreeDP_spec _ _ ⟨_, _, hv⟩
  exact hv'.isBinaryClusterTree

/-- The entries of a table: the tripartitions at which it is assigned. -/
def tableDom (W : Table X) : Finset (Tripartition X) := univ.filter fun t => (W t).isSome

/-- The table of a call to `Place` on a rooted binary tree with `m` species has fewer than `8 m`
entries. -/
theorem card_tableDom_placeSpecies_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) (i : X) :
    (tableDom (placeSpecies 𝒢 R LS i).table).card ≤ 8 * LS.card := by
  have h2 := card_dom_placeState_le 𝒢 R LS {i}
  have h3 := card_add_one_of_isBinaryClusterTree hR
  rw [insert_eq_of_mem hR.self_mem] at h2
  change (tableDom (placeState 𝒢 R LS {i}).W).card ≤ _
  unfold tableDom
  omega

/-- Lines 6-7 of Algorithm S2: placing the species of `rest` one by one on a rooted binary tree,
each call to `Place` costs at most `B = Σ_G (H_G + 1) · 11 |T| (log |T| + 1) + 8 |T|` (Corollary 2),
the tree stays a rooted binary tree on species of `T`, and the last table has at most `8 |T|`
entries. -/
theorem placeAll_cost_spec (𝒢 : Fin k → GeneTreeData X) {T : Finset X}
    (hcov : ∀ j ∈ T, ∃ g, j ∈ (𝒢 g).leafSet) :
    ∀ (rest : List X) (ρ : RoundState X), IsBinaryClusterTree univ ρ.taxa ρ.tree →
      ρ.taxa ⊆ T → rest.Nodup → (∀ j ∈ rest, j ∈ T ∧ j ∉ ρ.taxa) →
      (tableDom ρ.table).card ≤ 8 * T.card →
      IsBinaryClusterTree univ (placeAll 𝒢 ρ rest).taxa (placeAll 𝒢 ρ rest).tree ∧
        (placeAll 𝒢 ρ rest).taxa ⊆ T ∧
        ((placeAll 𝒢 ρ rest).cost : ℝ) ≤ ρ.cost + rest.length *
          ((∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * T.card * (Real.log T.card + 1)) +
            8 * T.card) ∧
        (tableDom (placeAll 𝒢 ρ rest).table).card ≤ 8 * T.card
  | [], ρ, hR, hT, _, _, hW => by simpa [placeAll] using ⟨hR, hT, hW⟩
  | j :: rest, ρ, hR, hT, hnd, hrest, _ => by
    obtain ⟨hjT, hjρ⟩ := hrest j (List.mem_cons_self ..)
    rw [List.nodup_cons] at hnd
    have hcov' : ∀ x ∈ ρ.taxa ∪ {j}, ∃ g, x ∈ (𝒢 g).leafSet := fun x hx =>
      hcov x (union_subset hT (singleton_subset_iff.2 hjT) hx)
    have hbin := placeSpecies_isBinaryClusterTree hR hjρ hcov'
    rw [union_comm, ← insert_eq] at hbin
    have hρT : ρ.taxa.card ≤ T.card := card_le_card hT
    have hc := placeSpecies_cost_le 𝒢 hR j
    have hW := card_tableDom_placeSpecies_le 𝒢 hR j
    have ih := placeAll_cost_spec 𝒢 hcov rest
      ⟨(placeSpecies 𝒢 ρ.tree ρ.taxa j).tree, insert j ρ.taxa,
        (placeSpecies 𝒢 ρ.tree ρ.taxa j).table, ρ.cost + (placeSpecies 𝒢 ρ.tree ρ.taxa j).cost⟩
      hbin (insert_subset hjT hT) hnd.2
      (fun x hx => ⟨(hrest x (List.mem_cons_of_mem _ hx)).1, by
        rw [mem_insert, not_or]
        exact ⟨fun h => hnd.1 (h ▸ hx), (hrest x (List.mem_cons_of_mem _ hx)).2⟩⟩)
      (hW.trans (by omega))
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨h1, h2, ?_, h4⟩
    rw [placeAll, List.foldl_cons]
    refine h3.trans ?_
    have hH : (0 : ℝ) ≤ ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) :=
      sum_nonneg fun g _ => by positivity
    have hm := natCast_mul_log_add_one_le hρT
    have hρT' : (ρ.taxa.card : ℝ) ≤ T.card := by exact_mod_cast hρT
    have hB : ((placeSpecies 𝒢 ρ.tree ρ.taxa j).cost : ℝ) ≤
        (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * T.card * (Real.log T.card + 1)) +
          8 * T.card := by
      refine hc.trans ?_
      have : (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) *
          (11 * ρ.taxa.card * (Real.log ρ.taxa.card + 1)) ≤
          (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * T.card * (Real.log T.card + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hH
        nlinarith
      linarith
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- One round of Algorithm S2 on a shuffle of `T` costs at most `|T| B` and its table has at most
`8 |T|` entries. -/
theorem naiveRound_cost_spec (𝒢 : Fin k → GeneTreeData X) {T : Finset X}
    (hcov : ∀ j ∈ T, ∃ g, j ∈ (𝒢 g).leafSet) {π : List X} (hπ : π.Nodup ∧ π.toFinset = T) :
    ((naiveRound 𝒢 π).cost : ℝ) ≤ T.card *
        ((∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * T.card * (Real.log T.card + 1)) +
          8 * T.card) ∧
      (tableDom (naiveRound 𝒢 π).table).card ≤ 8 * T.card := by
  have hB : (0 : ℝ) ≤ (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) *
      (11 * T.card * (Real.log T.card + 1)) + 8 * T.card := by
    have := Real.log_natCast_nonneg T.card
    have : (0 : ℝ) ≤ ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) := sum_nonneg fun g _ => by positivity
    positivity
  obtain ⟨hnd, hT⟩ := hπ
  have hlen : π.length = T.card := by rw [← hT, List.toFinset_card_of_nodup hnd]
  have hsmall : ((⟨∅, ∅, fun _ => none, 0⟩ : RoundState X).cost : ℝ) ≤ T.card *
        ((∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * T.card * (Real.log T.card + 1)) +
          8 * T.card) ∧
      (tableDom (⟨∅, ∅, fun _ => none, 0⟩ : RoundState X).table).card ≤ 8 * T.card :=
    ⟨by simpa using mul_nonneg (Nat.cast_nonneg _) hB, by simp [tableDom]⟩
  rcases π with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact hsmall
  · exact hsmall
  · exact hsmall
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hsub : ∀ x ∈ a :: b :: c :: rest, x ∈ T := fun x hx => hT ▸ List.mem_toFinset.2 hx
  have hR := isBinaryClusterTree_threeLeafTree hnd.1.1 hnd.1.2.1 hnd.2.1.1
  have := placeAll_cost_spec 𝒢 hcov rest ⟨threeLeafTree a b c, {a, b, c}, fun _ => none, 0⟩ hR
    (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hsub _ (by simp))
    hnd.2.2.2
    (fun x hx => ⟨hsub x (by simp [hx]), by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hnd.1.2.2 (h ▸ hx), fun h => hnd.2.1.2 (h ▸ hx),
        fun h => hnd.2.2.1 (h ▸ hx)⟩⟩)
    (by simp [tableDom])
  obtain ⟨-, -, h3, h4⟩ := this
  refine ⟨h3.trans ?_, h4⟩
  simp only [List.length_cons] at hlen
  have : (rest.length : ℝ) ≤ T.card := by exact_mod_cast (by omega : rest.length ≤ T.card)
  simp only [Nat.cast_zero, zero_add]
  exact mul_le_mul_of_nonneg_right this hB

omit [DecidableEq X] [Fintype X] in
/-- The entries of `W*` are entries of the tables of the rounds. -/
theorem exists_isSome_of_collectTables_isSome {r : ℕ} (W : Fin r → Table X) {t : Tripartition X}
    (h : (collectTables W t).isSome) : ∃ i, (W i t).isSome := by
  unfold collectTables at h
  suffices ∀ (l : List (Fin r)) (acc : Table X),
      ((l.foldl (fun acc i t => (W i t).or (acc t)) acc) t).isSome →
        (acc t).isSome ∨ ∃ i, (W i t).isSome by
    rcases this _ _ h with h | h
    · simp at h
    · exact h
  intro l
  induction l with
  | nil => exact fun acc h => Or.inl h
  | cons i l ih =>
    intro acc h
    rcases ih _ h with h | h
    · rw [Option.isSome_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inr ⟨i, h⟩
      · exact Or.inl h
    · exact Or.inr h

/-- `W*` has at most as many entries as the tables of the rounds together. -/
theorem card_tableDom_collectTables_le {r : ℕ} (W : Fin r → Table X) :
    (tableDom (collectTables W)).card ≤ ∑ i, (tableDom (W i)).card := by
  calc (tableDom (collectTables W)).card ≤ (univ.biUnion fun i => tableDom (W i)).card := by
        refine card_le_card fun t ht => ?_
        obtain ⟨i, hi⟩ := exists_isSome_of_collectTables_isSome W (mem_filter.1 ht).2
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    _ ≤ ∑ i, (tableDom (W i)).card := card_biUnion_le

/-- **Proposition 4** (`prop:4`). `NaivePlacement(T, 𝒢, r)` takes `O(r k H |T|² log |T|)` time: it
makes `r (|T| - 3)` calls to `Place`, each on fewer than `|T|` species (Corollary 2), and its final
dynamic program examines at most `8 r |T|` entries. Every species of `T` is assumed to be a leaf of
some gene tree, so that every call to `Place` returns a tree (Theorem 3). -/
theorem naivePlacement_cost_le (𝒢 : Fin k → GeneTreeData X) {T : Finset X}
    (hcov : ∀ j ∈ T, ∃ g, j ∈ (𝒢 g).leafSet) (r : ℕ) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = T) :
    ((naivePlacement 𝒢 T r π).2 : ℝ) ≤
      r * T.card ^ 2 * (Real.log T.card + 1) *
        (11 * ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) + 16) := by
  set S := ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)
  have hS : 0 ≤ S := sum_nonneg fun g _ => by positivity
  have hlog := Real.log_natCast_nonneg T.card
  have hrounds : ∀ i, ((naiveRound 𝒢 (π i)).cost : ℝ) ≤ (T.card : ℝ) *
      (S * (11 * (T.card : ℝ) * (Real.log (T.card : ℝ) + 1)) +
      8 * (T.card : ℝ)) ∧ (tableDom (naiveRound 𝒢 (π i)).table).card ≤ 8 * T.card :=
    fun i => naiveRound_cost_spec 𝒢 hcov (hπ i)
  have hdp : (dpCost (collectTables fun i => (naiveRound 𝒢 (π i)).table) T : ℝ) ≤ r *
      (8 * (T.card : ℝ)) := by
    have h1 := dpCost_le_card_dom (collectTables fun i => (naiveRound 𝒢 (π i)).table) T
    have h2 := card_tableDom_collectTables_le fun i => (naiveRound 𝒢 (π i)).table
    have h3 : ∑ i : Fin r, (tableDom (naiveRound 𝒢 (π i)).table).card ≤ ∑ _i : Fin r, 8 * T.card :=
      sum_le_sum fun i _ => (hrounds i).2
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
    have : dpCost (collectTables fun i => (naiveRound 𝒢 (π i)).table) T ≤ r * (8 * T.card) :=
      h1.trans (h2.trans h3)
    exact_mod_cast this
  have hcost : (∑ i, ((naiveRound 𝒢 (π i)).cost : ℝ)) ≤ r *
      ((T.card : ℝ) * (S * (11 * (T.card : ℝ) * (Real.log (T.card : ℝ) + 1)) +
      8 * (T.card : ℝ))) := by
    have := sum_le_sum fun i (_ : i ∈ univ) => (hrounds i).1
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have heq : ((naivePlacement 𝒢 T r π).2 : ℝ) = ∑ i, ((naiveRound 𝒢 (π i)).cost : ℝ) +
      (dpCost (collectTables fun i => (naiveRound 𝒢 (π i)).table) T : ℝ) := by
    simp [naivePlacement]
  rw [heq]
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hn : (0 : ℝ) ≤ (T.card : ℝ) := T.card.cast_nonneg
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · have : (T.card : ℝ) = 0 := by simp [h0]
    rw [this] at hcost hdp ⊢
    simp only [mul_zero, zero_mul, add_zero] at hcost hdp ⊢
    linarith
  · have hn1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h0
    have key : r * ((T.card : ℝ) * (S * (11 * (T.card : ℝ) * (Real.log (T.card : ℝ) + 1)) + 8 *
        (T.card : ℝ))) + r * (8 * (T.card : ℝ)) ≤
        r * (T.card : ℝ) ^ 2 * (Real.log (T.card : ℝ) + 1) * (11 * S + 16) := by
      have e1 : 8 * (T.card : ℝ) ^ 2 + 8 * (T.card : ℝ) ≤ 16 * (T.card : ℝ) ^ 2 *
          (Real.log (T.card : ℝ) + 1) := by nlinarith
      have : r * ((T.card : ℝ) * (S * (11 * (T.card : ℝ) * (Real.log (T.card : ℝ) + 1)) + 8 *
          (T.card : ℝ))) + r * (8 * (T.card : ℝ)) =
          r * (T.card : ℝ) ^ 2 * (Real.log (T.card : ℝ) + 1) * (11 * S) + r *
          (8 * (T.card : ℝ) ^ 2 + 8 * (T.card : ℝ)) := by ring
      rw [this]
      have : r * (T.card : ℝ) ^ 2 * (Real.log (T.card : ℝ) + 1) * (11 * S + 16) =
          r * (T.card : ℝ) ^ 2 * (Real.log (T.card : ℝ) + 1) * (11 * S) + r *
          (16 * (T.card : ℝ) ^ 2 * (Real.log (T.card : ℝ) + 1)) := by ring
      rw [this]
      gcongr
    linarith

/-- **Proposition 4, balanced gene trees** (`prop4:worst`): when every gene tree has height at most
`c log |T|`, `NaivePlacement` takes `O(r k |T|² log² |T|)` time. -/
theorem naivePlacement_cost_le_of_height_le (𝒢 : Fin k → GeneTreeData X) {T : Finset X}
    (hcov : ∀ j ∈ T, ∃ g, j ∈ (𝒢 g).leafSet) {c : ℝ}
    (hH : ∀ g, (treeHeight (𝒢 g).tree : ℝ) ≤ c * Real.log T.card) (r : ℕ) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = T) :
    ((naivePlacement 𝒢 T r π).2 : ℝ) ≤
      r * T.card ^ 2 * (Real.log T.card + 1) * (11 * k * (c * Real.log T.card + 1) + 16) := by
  refine (naivePlacement_cost_le 𝒢 hcov r π hπ).trans ?_
  have hS : ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) ≤ k * (c * Real.log T.card + 1) := by
    have := sum_le_sum fun g (_ : g ∈ univ) =>
      (by linarith [hH g] : (treeHeight (𝒢 g).tree : ℝ) + 1 ≤ c * Real.log T.card + 1)
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have h0 : (0 : ℝ) ≤ r * T.card ^ 2 * (Real.log T.card + 1) := by
    have := Real.log_natCast_nonneg T.card
    positivity
  apply mul_le_mul_of_nonneg_left _ h0
  linarith

/-- **Proposition 4, any gene trees** (`prop4:worst`): a gene tree with distinct leaf labels on `n`
species has height less than `n` (a caterpillar has height `n - 1`), so `NaivePlacement` on the `n`
species takes `O(r k n³ log n)` time. -/
theorem naivePlacement_cost_le_of_nodup (𝒢 : Fin k → GeneTreeData X)
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet) (r : ℕ)
    (π : Fin r → List X) (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    ((naivePlacement 𝒢 univ r π).2 : ℝ) ≤
      r * (Fintype.card X : ℝ) ^ 2 * (Real.log (Fintype.card X) + 1) *
        (11 * k * Fintype.card X + 16) := by
  have h := naivePlacement_cost_le 𝒢 (fun j _ => hcov j) r π hπ
  rw [card_univ] at h
  refine h.trans ?_
  have hS : ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) ≤ k * Fintype.card X := by
    have : ∀ g, (treeHeight (𝒢 g).tree : ℝ) + 1 ≤ Fintype.card X := fun g => by
      have h1 := treeHeight_lt_card_leafSet (hG g)
      have h2 := card_le_univ (𝒢 g).leafSet
      exact_mod_cast (by omega : treeHeight (𝒢 g).tree + 1 ≤ Fintype.card X)
    have := sum_le_sum fun g (_ : g ∈ univ) => this g
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have h0 : (0 : ℝ) ≤ r * (Fintype.card X : ℝ) ^ 2 * (Real.log (Fintype.card X) + 1) := by
    have := Real.log_natCast_nonneg (Fintype.card X)
    positivity
  apply mul_le_mul_of_nonneg_left _ h0
  linarith

end Wastral
