module

public import Wastral.Algorithm.Counters

/-!
# The dynamic program `OptimalTreeDP` (Algorithm S2, lines 10-25)

Zhang, Mirarab 2022, Supplementary Algorithm S2, procedure `OptimalTreeDP(P, L, W)`, and the claim
in the proof of Theorem 3 that it "uses a dynamic programming algorithm similar to the one
formulated by Mirarab and Warnow 2015 to compute `argmax_{Ŝ ∈ 𝒮} W(Ŝ, 𝒢)`" (`dp:correct`).

For a cluster `P` of the species `L`, with a lookup table `W` from tripartitions to reals:
`DPScore(P) = 0` and `DPTree(P)` the one-leaf tree when `|P| = 1`; otherwise `DPScore(P)` is the
largest `DPScore(A) + DPScore(P - A) + W[A|P - A|L - P]` over the `A` for which `W[A|P - A|L - P]`
has been computed (line 18), `-∞` when there is none, and `DPTree(P)` merges the trees of the best
`A` and `P - A` (lines 21-23). Memoization (lines 11-12) is not modeled: the functions below are
pure, and the running time counts each table entry once (`dpCost`).

* `dpSplits W L P`: the `A` of line 18. The loop runs over the `A` with an entry `W[A|P - A|L - P]`;
  those with `A = ∅` or `A = P` (which would make the recursion call itself) are left out. The
  tables of Algorithm S1 have no such entries with `P - A` or `A` empty among the entries the
  recursion reaches (their first two parts are nonempty).
* `dpScore W L P : WithBot ℝ`: `DPScore(P)`, with `⊥` for `-∞`.
* `dpOptimalSplits`, `IsDPTraceback`, `optimalTreeDP`: the splits attaining the maximum, the trees
  that lines 21-23 can return under any rule for breaking ties (the strict `>` of line 21 keeps the
  first maximum in the order of the loop, which the pseudo-code leaves unspecified), and one such
  rule.
* `IsTableTree W L P R v`: `R` is a rooted binary tree on `P`, every internal node of which, with
  children `A` and `U - A`, has its tripartition `A|U - A|L - U` in the table, and `v` is the sum of
  the table values at its nodes: the search space of the dynamic program.
* `dpCost W L`: the number of entries of `W` that the dynamic program can examine.
* `restrictWeight`, `IsWeightTable`: tables holding the true tripartition weights of quartet weights
  `w` restricted to the quartets on `L`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The `A` of line 18 of Algorithm S2: the nonempty `A ⊂ P` such that `W[A|P - A|L - P]` has been
computed. -/
def dpSplits (W : Table X) (L P : Finset X) : Finset (Finset X) :=
  P.powerset.filter fun A => A.Nonempty ∧ A ⊂ P ∧ (W (A, P \ A, L \ P)).isSome

omit [Fintype X] in
theorem card_lt_of_mem_dpSplits {W : Table X} {L P A : Finset X} (h : A ∈ dpSplits W L P) :
    A.card < P.card :=
  card_lt_card (mem_filter.1 h).2.2.1

omit [Fintype X] in
theorem card_sdiff_lt_of_mem_dpSplits {W : Table X} {L P A : Finset X} (h : A ∈ dpSplits W L P) :
    (P \ A).card < P.card := by
  obtain ⟨-, hne, hAP, -⟩ := mem_filter.1 h
  exact card_lt_card (sdiff_ssubset hAP.subset hne)

/-- `DPScore(P)` of Algorithm S2 (lines 13-24): `0` when `|P| = 1`, otherwise the largest
`DPScore(A) + DPScore(P - A) + W[A|P - A|L - P]` over `A ∈ dpSplits W L P`; `⊥` (`-∞`, line 17) when
no candidate has a finite score. -/
def dpScore (W : Table X) (L P : Finset X) : WithBot ℝ :=
  if P.card = 1 then 0 else
    (dpSplits W L P).attach.sup fun A =>
      dpScore W L A.1 + dpScore W L (P \ A.1) + (((W (A.1, P \ A.1, L \ P)).getD 0 : ℝ) : WithBot ℝ)
termination_by P.card
decreasing_by
  · exact card_lt_of_mem_dpSplits A.2
  · exact card_sdiff_lt_of_mem_dpSplits A.2

/-- The candidates of line 18 attaining `DPScore(P)`. -/
def dpOptimalSplits (W : Table X) (L P : Finset X) : Finset (Finset X) :=
  (dpSplits W L P).filter fun A =>
    dpScore W L P = dpScore W L A + dpScore W L (P \ A) +
      (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ)

/-- The trees `DPTree(P)` that lines 13-25 can return, for any rule breaking ties among the optimal
candidates: the one-leaf tree for `|P| = 1`, otherwise the merge at a root of the trees of `A` and
`P - A` for an optimal `A`. -/
inductive IsDPTraceback (W : Table X) (L : Finset X) : Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsDPTraceback W L {x} {{x}}
  | node {P A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ dpOptimalSplits W L P)
      (h₁ : IsDPTraceback W L A R₁) (h₂ : IsDPTraceback W L (P \ A) R₂) :
      IsDPTraceback W L P (insert P (R₁ ∪ R₂))

/-- `OptimalTreeDP(P, L, W)` (Algorithm S2, lines 10-25) with one rule for breaking ties: a rooted
tree on `P`, given by its clusters. When `DPScore(P) = -∞` the pseudo-code assigns no `DPTree(P)`;
the value here is then meaningless. -/
def optimalTreeDP (W : Table X) (L P : Finset X) : Finset (Finset X) :=
  if h : (dpOptimalSplits W L P).Nonempty then
    insert P (optimalTreeDP W L h.choose ∪ optimalTreeDP W L (P \ h.choose))
  else {P}
termination_by P.card
decreasing_by
  · exact card_lt_of_mem_dpSplits (mem_filter.1 h.choose_spec).1
  · exact card_sdiff_lt_of_mem_dpSplits (mem_filter.1 h.choose_spec).1

/-- The search space of `OptimalTreeDP(P, L, W)`: `R` is a rooted binary tree on `P` whose internal
nodes, each with children `A` and `U - A`, have their tripartitions `A|U - A|L - U` in the table,
and `v` is the sum of the table values at its internal nodes. -/
inductive IsTableTree (W : Table X) (L : Finset X) : Finset X → Finset (Finset X) → ℝ → Prop
  | leaf (x : X) : IsTableTree W L {x} {{x}} 0
  | node {P A : Finset X} {R₁ R₂ : Finset (Finset X)} {v₁ v₂ c : ℝ} (hA : A.Nonempty)
      (hAP : A ⊂ P) (hc : W (A, P \ A, L \ P) = some c) (h₁ : IsTableTree W L A R₁ v₁)
      (h₂ : IsTableTree W L (P \ A) R₂ v₂) :
      IsTableTree W L P (insert P (R₁ ∪ R₂)) (v₁ + v₂ + c)

/-- A tree of the search space is a rooted binary tree on `P`. -/
theorem IsTableTree.isBinaryClusterTree {W : Table X} {L P : Finset X} {R : Finset (Finset X)}
    {v : ℝ} (h : IsTableTree W L P R v) : IsBinaryClusterTree univ P R := by
  sorry

/-- `DPScore(P) ≠ -∞` exactly when the search space on `P` is nonempty. -/
theorem dpScore_ne_bot_iff {W : Table X} {L P : Finset X} :
    dpScore W L P ≠ ⊥ ↔ ∃ R v, IsTableTree W L P R v := by
  sorry

/-- What lines 21-23 return under any rule for breaking ties is in the search space, with value
`DPScore(P)`, and no tree of the search space has a larger value. -/
theorem IsDPTraceback.spec {W : Table X} {L P : Finset X} {R : Finset (Finset X)}
    (h : IsDPTraceback W L P R) :
    ∃ v : ℝ, IsTableTree W L P R v ∧ dpScore W L P = v ∧
      ∀ R' v', IsTableTree W L P R' v' → v' ≤ v := by
  sorry

/-- The rule of `optimalTreeDP` is one of the rules of lines 21-23, when `DPScore(P) ≠ -∞`. -/
theorem isDPTraceback_optimalTreeDP (W : Table X) (L : Finset X) {P : Finset X}
    (h : dpScore W L P ≠ ⊥) : IsDPTraceback W L P (optimalTreeDP W L P) := by
  sorry

/-- **Correctness of the dynamic program** (`dp:correct`). When some rooted binary tree on `P` has
all its node tripartitions in the table, `OptimalTreeDP(P, L, W)` returns such a tree, its value is
`DPScore(P)`, and it maximizes the sum of the table values over such trees. -/
theorem optimalTreeDP_spec (W : Table X) (L : Finset X) {P : Finset X}
    (h : ∃ R v, IsTableTree W L P R v) :
    ∃ v : ℝ, IsTableTree W L P (optimalTreeDP W L P) v ∧ dpScore W L P = v ∧
      ∀ R v', IsTableTree W L P R v' → v' ≤ v := by
  sorry

/-! ### Tables of true weights -/

/-- The weights `w` restricted to the quartet trees on the species `L`. -/
def restrictWeight (C : Finset X) (w : QuartetTree X → ℝ) (s : QuartetTree X) : ℝ :=
  if s.taxa ⊆ C then w s else 0

/-- The table holds true tripartition weights for the quartet weights `w` on the species `L`: each
value `W[A|B|C]` is the total weight `tripartitionWeight` of the quartet trees on `L` anchored at
`A|B|C`. -/
def IsWeightTable (w : QuartetTree X → ℝ) (L : Finset X) (W : Table X) : Prop :=
  ∀ t c, W t = some c → c = tripartitionWeight (restrictWeight L w) t.1 t.2.1 t.2.2

/-- On a table of true weights, the value of a tree of the search space on all of `L` is twice its
quartet score for the weights restricted to `L` (each quartet is anchored at two nodes). -/
theorem IsTableTree.value_eq {w : QuartetTree X → ℝ} {L : Finset X} {W : Table X}
    (hW : IsWeightTable w L W) {R : Finset (Finset X)} {v : ℝ} (h : IsTableTree W L L R v) :
    v = 2 * quartetSupport (restrictWeight L w) R := by
  sorry

/-! ### The running time of the dynamic program -/

/-- The number of entries of the table that `OptimalTreeDP(·, L, W)` can examine: the entries
`A|B|L - (A ∪ B)`. With memoization each cluster `P` is processed once, and its loop (line 18)
examines the entries with `A ∪ B = P`, so each entry at most once. -/
def dpCost (W : Table X) (L : Finset X) : ℕ :=
  (univ.filter fun t : Tripartition X => (W t).isSome ∧ t.2.2 = L \ (t.1 ∪ t.2.1)).card

end Wastral
