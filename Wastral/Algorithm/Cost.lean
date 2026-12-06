module

public import Wastral.Algorithm.NaivePlacement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

variable [Fintype X] [DecidableEq X] {k : ℕ}

/-- A gene tree with distinct leaf labels has height less than its number of leaves. -/
theorem treeHeight_lt_card_leafSet {G : GeneTreeData X} (hG : G.tree.leaves.Nodup) :
    treeHeight G.tree < G.leafSet.card := by
  sorry

/-- **`UpdateCounters` takes `O(H_G)` time** (proof of Proposition 7): it visits the leaf and the
nodes from its parent to the root, at most `H_G + 1` nodes. -/
theorem updateCounters_visits_le (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color)
    (σ : State X k) :
    (updateCounters G g j x σ).visits ≤ σ.visits + treeHeight G.tree + 1 := by
  sorry

/-- `UpdateCounters` on the gene tree `g` is one call on `g`. -/
theorem updateCounters_calls (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color)
    (σ : State X k) :
    (updateCounters G g j x σ).calls = Function.update σ.calls g (σ.calls g + 1) := by
  sorry

/-- The nodes visited by a computation are at most `H_G + 1` for each call to `UpdateCounters` on
the gene tree `G`: this holds for `ColorLeafSet`, hence for every procedure of Algorithm S1. -/
theorem colorLeafSet_visits_le (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) :
    (colorLeafSet 𝒢 L x T σ).visits + ∑ g, σ.calls g * (treeHeight (𝒢 g).tree + 1) ≤
      σ.visits + ∑ g, (colorLeafSet 𝒢 L x T σ).calls g * (treeHeight (𝒢 g).tree + 1) := by
  sorry

/-- **Proposition 7** (`supp:prop7`), on one gene tree. `ColorNode` on the node `w` of a rooted
binary tree `S` calls `UpdateCounters` on each gene tree at most `C |L_w| (log |L_w| + 1)` times,
with `C = 9 ≥ 6 / log 2`: by induction, `3(|L_v| + 1)` calls besides those of the two recursive
calls, `v` the smaller child. -/
theorem colorNode_calls_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)} {LS : Finset X}
    (hR : IsBinaryClusterTree univ LS R) {w : Finset X} (hw : w ∈ R) (i : X) (σ : State X k)
    (g : Fin k) :
    ((colorNode 𝒢 R LS {i} w σ).calls g : ℝ) ≤
      σ.calls g + 9 * w.card * (Real.log w.card + 1) := by
  sorry

/-- **Proposition 7** (`supp:prop7`). `ColorNode` on the node `w` calls `UpdateCounters` at most
`9 k |L_w| (log |L_w| + 1)` times. -/
theorem colorNode_calls_sum_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) {w : Finset X} (hw : w ∈ R) (i : X)
    (σ : State X k) :
    ((∑ g, (colorNode 𝒢 R LS {i} w σ).calls g : ℕ) : ℝ) ≤
      ∑ g, (σ.calls g : ℝ) + 9 * k * w.card * (Real.log w.card + 1) := by
  sorry

/-- **Proposition 7** (`supp:prop7`), the running time: `ColorNode` on the node `w` takes
`O(k H |L_w| log |L_w|)` time, at most `Σ_G (H_G + 1) · 9 |L_w| (log |L_w| + 1)` node visits. -/
theorem colorNode_visits_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)} {LS : Finset X}
    (hR : IsBinaryClusterTree univ LS R) {w : Finset X} (hw : w ∈ R) (i : X) (σ : State X k) :
    ((colorNode 𝒢 R LS {i} w σ).visits : ℝ) ≤
      σ.visits +
        (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (9 * w.card * (Real.log w.card + 1)) := by
  sorry

/-- The table of `Place` has at most four entries per node of `S`, fewer than `8 n` for `n`
species, and so its dynamic program examines fewer than `8 n` entries. -/
theorem dpCost_placeState_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) (i : X) :
    dpCost (placeState 𝒢 R LS {i}).W (LS ∪ {i}) ≤ 8 * LS.card := by
  sorry

/-- **Corollary 2** (`supp:cor2`). For a rooted binary tree `S` with `n` species, `Place` on `S`
takes `O(k H n log n)` time: at most `Σ_G (H_G + 1) · 11 n (log n + 1)` node visits (`n` calls per
gene tree in line 3, one in line 4, Proposition 7 in line 5) and at most `8 n` entries for the
dynamic program. -/
theorem placeSpecies_cost_le (𝒢 : Fin k → GeneTreeData X) {R : Finset (Finset X)}
    {LS : Finset X} (hR : IsBinaryClusterTree univ LS R) (i : X) :
    ((placeSpecies 𝒢 R LS i).cost : ℝ) ≤
      (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) * (11 * LS.card * (Real.log LS.card + 1)) +
        8 * LS.card := by
  sorry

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
  sorry

/-- **Proposition 4, balanced gene trees** (`prop4:worst`): when every gene tree has height at most
`c log |T|`, `NaivePlacement` takes `O(r k |T|² log² |T|)` time. -/
theorem naivePlacement_cost_le_of_height_le (𝒢 : Fin k → GeneTreeData X) {T : Finset X}
    (hcov : ∀ j ∈ T, ∃ g, j ∈ (𝒢 g).leafSet) {c : ℝ}
    (hH : ∀ g, (treeHeight (𝒢 g).tree : ℝ) ≤ c * Real.log T.card) (r : ℕ) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = T) :
    ((naivePlacement 𝒢 T r π).2 : ℝ) ≤
      r * T.card ^ 2 * (Real.log T.card + 1) * (11 * k * (c * Real.log T.card + 1) + 16) := by
  sorry

/-- **Proposition 4, any gene trees** (`prop4:worst`): a gene tree with distinct leaf labels on `n`
species has height less than `n` (a caterpillar has height `n - 1`), so `NaivePlacement` on the `n`
species takes `O(r k n³ log n)` time. -/
theorem naivePlacement_cost_le_of_nodup (𝒢 : Fin k → GeneTreeData X)
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet) (r : ℕ)
    (π : Fin r → List X) (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    ((naivePlacement 𝒢 univ r π).2 : ℝ) ≤
      r * (Fintype.card X : ℝ) ^ 2 * (Real.log (Fintype.card X) + 1) *
        (11 * k * Fintype.card X + 16) := by
  sorry

end Wastral
