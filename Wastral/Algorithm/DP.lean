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

/-! ### Binary cluster trees -/

/-- A binary cluster tree with clusters in `𝒞` is one with clusters anywhere. -/
theorem isBinaryClusterTree_univ {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (h : IsBinaryClusterTree 𝒞 C R) : IsBinaryClusterTree univ C R := by
  induction h with
  | leaf x => exact .leaf x
  | node _ _ hAB _ _ ihA ihB => exact .node (mem_univ _) (mem_univ _) hAB ihA ihB

/-- Every nonempty set of taxa carries a binary cluster tree. -/
theorem exists_isBinaryClusterTree {S : Finset X} (hS : S.Nonempty) :
    ∃ R, IsBinaryClusterTree univ S R := by
  refine Finset.Nonempty.cons_induction (fun a => ⟨_, .leaf a⟩) (fun a s ha hs ih => ?_) hS
  · obtain ⟨R, hR⟩ := ih
    have h := IsBinaryClusterTree.node (mem_univ {a}) (mem_univ s)
      (disjoint_singleton_left.2 ha) (.leaf a) hR
    rw [cons_eq_insert, insert_eq]
    exact ⟨_, h⟩

omit [Fintype X] in
/-- In a laminar family of nonempty sets, a set strictly inside the union of two disjoint members
lies inside one of them. -/
theorem subset_or_subset_of_ssubset_union {R : Finset (Finset X)}
    (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) {B C E : Finset X} (hB : B ∈ R)
    (hC : C ∈ R) (hE : E ∈ R) (hBC : Disjoint B C) (hEBC : E ⊂ B ∪ C) : E ⊆ B ∨ E ⊆ C := by
  by_cases hEC : Disjoint E C
  · left
    intro y hy
    exact (mem_union.1 (hEBC.subset hy)).resolve_right (disjoint_left.1 hEC hy)
  by_cases hEB : Disjoint E B
  · right
    intro y hy
    exact (mem_union.1 (hEBC.subset hy)).resolve_left (disjoint_left.1 hEB hy)
  exfalso
  obtain ⟨y, hyE, hyB⟩ := not_disjoint_iff.1 hEB
  obtain ⟨z, hzE, hzC⟩ := not_disjoint_iff.1 hEC
  have hBE : B ⊆ E := by
    rcases hlam E hE B hB with h | h | h
    · exact absurd (h hzE) (disjoint_right.1 hBC hzC)
    · exact h
    · exact absurd hyB (disjoint_left.1 h hyE)
  have hCE : C ⊆ E := by
    rcases hlam E hE C hC with h | h | h
    · exact absurd (h hyE) (disjoint_left.1 hBC hyB)
    · exact h
    · exact absurd hzC (disjoint_left.1 h hzE)
  exact not_subset_of_ssubset hEBC (union_subset hBE hCE)

/-- In a laminar family of nonempty sets, two disjoint members are the children of their union. -/
theorem childClusters_eq_pair_of_laminar {R : Finset (Finset X)}
    (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) (hne : ∀ U ∈ R, U.Nonempty)
    {B C : Finset X} (hB : B ∈ R) (hC : C ∈ R) (hBC : Disjoint B C) :
    childClusters R (B ∪ C) = {B, C} := by
  have hBs : B ⊂ B ∪ C := by
    obtain ⟨x, hx⟩ := hne C hC
    exact (ssubset_iff_of_subset subset_union_left).2
      ⟨x, mem_union_right _ hx, fun h => disjoint_left.1 hBC h hx⟩
  have hCs : C ⊂ B ∪ C := by
    obtain ⟨x, hx⟩ := hne B hB
    exact (ssubset_iff_of_subset subset_union_right).2
      ⟨x, mem_union_left _ hx, fun h => disjoint_left.1 hBC hx h⟩
  ext V
  simp only [mem_childClusters, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hV, hVs, hmax⟩
    rcases subset_or_subset_of_ssubset_union hlam hB hC hV hBC hVs with h | h
    · left
      by_contra hVB
      exact hmax B hB (ssubset_of_subset_of_ne h hVB) hBs
    · right
      by_contra hVC
      exact hmax C hC (ssubset_of_subset_of_ne h hVC) hCs
  · rintro (h | h) <;> rw [h]
    · refine ⟨hB, hBs, fun D hD hVD hDs => ?_⟩
      rcases subset_or_subset_of_ssubset_union hlam hB hC hD hBC hDs with h | h
      · exact not_subset_of_ssubset hVD h
      · obtain ⟨x, hx⟩ := hne B hB
        exact disjoint_left.1 hBC hx (h (hVD.subset hx))
    · refine ⟨hC, hCs, fun D hD hVD hDs => ?_⟩
      rcases subset_or_subset_of_ssubset_union hlam hB hC hD hBC hDs with h | h
      · obtain ⟨x, hx⟩ := hne C hC
        exact disjoint_left.1 hBC (h (hVD.subset hx)) hx
      · exact not_subset_of_ssubset hVD h

/-- A singleton has no children in a family of nonempty sets. -/
theorem childClusters_singleton_eq_empty {R : Finset (Finset X)} (hne : ∀ U ∈ R, U.Nonempty)
    (x : X) : childClusters R {x} = ∅ := by
  ext V
  simp only [mem_childClusters, notMem_empty, iff_false, not_and]
  intro hV hVx
  obtain ⟨y, hy⟩ := hne V hV
  have := hVx.subset hy
  rw [mem_singleton] at this
  subst this
  exact absurd (singleton_subset_iff.2 hy) (not_subset_of_ssubset hVx)

omit [Fintype X] in
/-- Every cluster of a binary cluster tree with at least two taxa is the union of two disjoint
clusters of the tree. -/
theorem IsBinaryClusterTree.exists_split {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) :
    ∀ U ∈ R, 2 ≤ U.card → ∃ B ∈ R, ∃ D ∈ R, Disjoint B D ∧ B ∪ D = U := by
  induction h with
  | leaf x =>
    intro U hU hc
    rw [mem_singleton] at hU
    rw [hU, card_singleton] at hc
    omega
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    intro U hU hc
    rcases mem_insert.1 hU with rfl | hU
    · exact ⟨A, mem_insert_of_mem (mem_union_left _ hRA.self_mem), B,
        mem_insert_of_mem (mem_union_right _ hRB.self_mem), hAB, rfl⟩
    · rcases mem_union.1 hU with hU | hU
      · obtain ⟨B', hB', D', hD', h⟩ := ihA U hU hc
        exact ⟨B', mem_insert_of_mem (mem_union_left _ hB'), D',
          mem_insert_of_mem (mem_union_left _ hD'), h⟩
      · obtain ⟨B', hB', D', hD', h⟩ := ihB U hU hc
        exact ⟨B', mem_insert_of_mem (mem_union_right _ hB'), D',
          mem_insert_of_mem (mem_union_right _ hD'), h⟩

/-- The children of a cluster of a binary cluster tree are the same in every laminar family of
nonempty sets that contains the tree. -/
theorem IsBinaryClusterTree.childClusters_eq_of_subset {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) {R' : Finset (Finset X)}
    (hRR' : R ⊆ R') (hlam : ∀ U ∈ R', ∀ V ∈ R', U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    (hne : ∀ U ∈ R', U.Nonempty) {U : Finset X} (hU : U ∈ R) :
    childClusters R' U = childClusters R U := by
  by_cases hc : 2 ≤ U.card
  · obtain ⟨B, hB, D, hD, hBD, rfl⟩ := IsBinaryClusterTree.exists_split h U hU hc
    rw [childClusters_eq_pair_of_laminar hlam hne (hRR' hB) (hRR' hD) hBD,
      childClusters_eq_pair_of_laminar h.laminar h.nonempty hB hD hBD]
  · have h1 : U.card = 1 := by
      have := card_pos.2 (h.nonempty U hU)
      omega
    obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    rw [childClusters_singleton_eq_empty hne, childClusters_singleton_eq_empty h.nonempty]

/-- A tree of the search space is a rooted binary tree on `P`. -/
theorem IsTableTree.isBinaryClusterTree {W : Table X} {L P : Finset X} {R : Finset (Finset X)}
    {v : ℝ} (h : IsTableTree W L P R v) : IsBinaryClusterTree univ P R := by
  induction h with
  | leaf x => exact .leaf x
  | @node P A R₁ R₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    have := IsBinaryClusterTree.node (mem_univ A) (mem_univ (P \ A)) disjoint_sdiff ih₁ ih₂
    rwa [union_sdiff_of_subset hAP.subset] at this

omit [Fintype X] in
/-- `DPScore` of a singleton is `0` (line 14). -/
theorem dpScore_of_card_eq_one (W : Table X) (L : Finset X) {P : Finset X} (h : P.card = 1) :
    dpScore W L P = 0 := by
  rw [dpScore, ite_eq_left h]

omit [Fintype X] in
/-- `DPScore(P)` for `|P| ≠ 1`, as a supremum over the splits of line 18. -/
theorem dpScore_of_card_ne_one (W : Table X) (L : Finset X) {P : Finset X} (h : P.card ≠ 1) :
    dpScore W L P = (dpSplits W L P).sup fun A =>
      dpScore W L A + dpScore W L (P \ A) + (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ) := by
  rw [dpScore, ite_eq_right h]
  exact sup_attach (dpSplits W L P) fun A =>
    dpScore W L A + dpScore W L (P \ A) + (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ)

omit [Fintype X] in
/-- The value of a tree of the search space is at most `DPScore(P)`. -/
theorem IsTableTree.coe_le_dpScore {W : Table X} {L P : Finset X} {R : Finset (Finset X)} {v : ℝ}
    (h : IsTableTree W L P R v) : ((v : ℝ) : WithBot ℝ) ≤ dpScore W L P := by
  induction h with
  | leaf x =>
    rw [dpScore_of_card_eq_one W L (card_singleton x)]
    exact le_rfl
  | @node P A R₁ R₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    have hcard : P.card ≠ 1 := by
      intro h1
      have := card_lt_card hAP
      have := card_pos.2 hA
      omega
    have hmem : A ∈ dpSplits W L P :=
      mem_filter.2 ⟨mem_powerset.2 hAP.subset, hA, hAP, by rw [hc]; rfl⟩
    rw [dpScore_of_card_ne_one W L hcard]
    refine le_trans ?_ (le_sup hmem)
    rw [hc, Option.getD_some, WithBot.coe_add, WithBot.coe_add]
    exact add_le_add (add_le_add ih₁ ih₂) le_rfl

omit [Fintype X] in
/-- What lines 21-23 return under any rule for breaking ties is in the search space, with value
`DPScore(P)`, and no tree of the search space has a larger value. -/
theorem IsDPTraceback.spec {W : Table X} {L P : Finset X} {R : Finset (Finset X)}
    (h : IsDPTraceback W L P R) :
    ∃ v : ℝ, IsTableTree W L P R v ∧ dpScore W L P = v ∧
      ∀ R' v', IsTableTree W L P R' v' → v' ≤ v := by
  have key : ∃ v : ℝ, IsTableTree W L P R v ∧ dpScore W L P = v := by
    induction h with
    | leaf x => exact ⟨0, .leaf x, dpScore_of_card_eq_one W L (card_singleton x)⟩
    | @node P A R₁ R₂ hA _ _ ih₁ ih₂ =>
      obtain ⟨v₁, ht₁, hv₁⟩ := ih₁
      obtain ⟨v₂, ht₂, hv₂⟩ := ih₂
      obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
      obtain ⟨-, hne, hAP, hsome⟩ := mem_filter.1 hsplit
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
      refine ⟨v₁ + v₂ + c, .node hne hAP hc ht₁ ht₂, ?_⟩
      rw [hval, hv₁, hv₂, hc, Option.getD_some, WithBot.coe_add, WithBot.coe_add]
  obtain ⟨v, ht, hv⟩ := key
  refine ⟨v, ht, hv, fun R' v' h' => ?_⟩
  have := h'.coe_le_dpScore
  rw [hv] at this
  exact_mod_cast this

omit [Fintype X] in
/-- The rule of `optimalTreeDP` is one of the rules of lines 21-23, when `DPScore(P) ≠ -∞`. -/
theorem isDPTraceback_optimalTreeDP (W : Table X) (L : Finset X) {P : Finset X}
    (h : dpScore W L P ≠ ⊥) : IsDPTraceback W L P (optimalTreeDP W L P) := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases h1 : P.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
      have hemp : ¬ (dpOptimalSplits W L {x}).Nonempty := by
        rintro ⟨A, hA⟩
        obtain ⟨-, hne, hAP, -⟩ := mem_filter.1 (mem_filter.1 hA).1
        have h1' := card_lt_card hAP
        have h2' := card_pos.2 hne
        rw [card_singleton] at h1'
        omega
      rw [optimalTreeDP, dite_eq_right hemp]
      exact .leaf x
    · have hsup := dpScore_of_card_ne_one W L h1
      have hne : (dpSplits W L P).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        rw [he, sup_empty] at hsup
        exact h hsup
      obtain ⟨A₀, hA₀, hval₀⟩ := exists_mem_eq_sup (dpSplits W L P) hne fun A =>
        dpScore W L A + dpScore W L (P \ A) + (((W (A, P \ A, L \ P)).getD 0 : ℝ) : WithBot ℝ)
      have hopt : (dpOptimalSplits W L P).Nonempty :=
        ⟨A₀, mem_filter.2 ⟨hA₀, hsup.trans hval₀⟩⟩
      rw [optimalTreeDP, dite_eq_left hopt]
      have hA := hopt.choose_spec
      generalize hopt.choose = A at hA
      obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
      rw [hval] at h
      have hbot : dpScore W L A ≠ ⊥ ∧ dpScore W L (P \ A) ≠ ⊥ := by
        constructor
        · intro hb
          exact h (by rw [hb]; simp)
        · intro hb
          exact h (by rw [hb]; simp)
      exact .node hA
        (ih _ (hn ▸ card_lt_of_mem_dpSplits hsplit) hbot.1 rfl)
        (ih _ (hn ▸ card_sdiff_lt_of_mem_dpSplits hsplit) hbot.2 rfl)

omit [Fintype X] in
/-- `DPScore(P) ≠ -∞` exactly when the search space on `P` is nonempty. -/
theorem dpScore_ne_bot_iff {W : Table X} {L P : Finset X} :
    dpScore W L P ≠ ⊥ ↔ ∃ R v, IsTableTree W L P R v := by
  constructor
  · intro h
    obtain ⟨v, ht, -⟩ := (isDPTraceback_optimalTreeDP W L h).spec
    exact ⟨_, v, ht⟩
  · rintro ⟨R, v, hR⟩ hb
    have := hR.coe_le_dpScore
    rw [hb, le_bot_iff] at this
    exact WithBot.coe_ne_bot this

omit [Fintype X] in
/-- **Correctness of the dynamic program** (`dp:correct`). When some rooted binary tree on `P` has
all its node tripartitions in the table, `OptimalTreeDP(P, L, W)` returns such a tree, its value is
`DPScore(P)`, and it maximizes the sum of the table values over such trees. -/
theorem optimalTreeDP_spec (W : Table X) (L : Finset X) {P : Finset X}
    (h : ∃ R v, IsTableTree W L P R v) :
    ∃ v : ℝ, IsTableTree W L P (optimalTreeDP W L P) v ∧ dpScore W L P = v ∧
      ∀ R v', IsTableTree W L P R v' → v' ≤ v :=
  (isDPTraceback_optimalTreeDP W L (dpScore_ne_bot_iff.2 h)).spec

/-! ### Tables of true weights -/

/-- The weights `w` restricted to the quartet trees on the species `L`. -/
def restrictWeight (C : Finset X) (w : QuartetTree X → ℝ) (s : QuartetTree X) : ℝ :=
  if s.taxa ⊆ C then w s else 0

/-- The table holds true tripartition weights for the quartet weights `w` on the species `L`: each
value `W[A|B|C]` is the total weight `tripartitionWeight` of the quartet trees on `L` anchored at
`A|B|C`. -/
def IsWeightTable (w : QuartetTree X → ℝ) (L : Finset X) (W : Table X) : Prop :=
  ∀ t c, W t = some c → c = tripartitionWeight (restrictWeight L w) t.1 t.2.1 t.2.2

omit [Fintype X] in
/-- Whether a quartet tree is split by a tripartition depends only on the parts' taxa among its
own. -/
theorem isSplitBy_congr {A B C A' B' C' : Finset X} {s : QuartetTree X}
    (hA : ∀ x ∈ s.taxa, x ∈ A ↔ x ∈ A') (hB : ∀ x ∈ s.taxa, x ∈ B ↔ x ∈ B')
    (hC : ∀ x ∈ s.taxa, x ∈ C ↔ x ∈ C') : IsSplitBy A B C s ↔ IsSplitBy A' B' C' s := by
  have key : ∀ {A B C A' B' C' : Finset X}, (∀ x ∈ s.taxa, x ∈ A ↔ x ∈ A') →
      (∀ x ∈ s.taxa, x ∈ B ↔ x ∈ B') → (∀ x ∈ s.taxa, x ∈ C ↔ x ∈ C') →
      IsSplitBy A B C s → IsSplitBy A' B' C' s := by
    rintro A B C A' B' C' hA hB hC ⟨a, ha, b, hb, hm, hsub⟩
    have hab := s.subset_taxa hm
    refine ⟨a, (hA a (hab (by simp))).1 ha, b, (hB b (hab (by simp))).1 hb, hm,
      fun x hx => (hC x (mem_sdiff.1 hx).1).1 (hsub hx)⟩
  exact ⟨key hA hB hC, key (fun x hx => (hA x hx).symm) (fun x hx => (hB x hx).symm)
    (fun x hx => (hC x hx).symm)⟩

omit [Fintype X] in
/-- Whether a quartet tree is anchored at a tripartition depends only on the parts' taxa among its
own. -/
theorem isAnchoredAt_congr {A B C A' B' C' : Finset X} {s : QuartetTree X}
    (hA : ∀ x ∈ s.taxa, x ∈ A ↔ x ∈ A') (hB : ∀ x ∈ s.taxa, x ∈ B ↔ x ∈ B')
    (hC : ∀ x ∈ s.taxa, x ∈ C ↔ x ∈ C') : IsAnchoredAt A B C s ↔ IsAnchoredAt A' B' C' s := by
  unfold IsAnchoredAt
  rw [isSplitBy_congr hA hB hC, isSplitBy_congr hB hC hA, isSplitBy_congr hC hA hB]

omit [Fintype X] in
/-- The taxa of a quartet tree split by a tripartition lie in its parts. -/
theorem IsSplitBy.taxa_subset {A B C : Finset X} {s : QuartetTree X} (h : IsSplitBy A B C s) :
    s.taxa ⊆ A ∪ B ∪ C := by
  obtain ⟨a, ha, b, hb, -, hsub⟩ := h
  intro x hx
  by_cases hxab : x ∈ ({a, b} : Finset X)
  · rcases mem_insert.1 hxab with rfl | h
    · exact mem_union_left _ (mem_union_left _ ha)
    · rw [mem_singleton] at h
      subst h
      exact mem_union_left _ (mem_union_right _ hb)
  · exact mem_union_right _ (hsub (mem_sdiff.2 ⟨hx, hxab⟩))

omit [Fintype X] in
/-- The taxa of a quartet tree anchored at a tripartition lie in its parts. -/
theorem IsAnchoredAt.taxa_subset {A B C : Finset X} {s : QuartetTree X}
    (h : IsAnchoredAt A B C s) : s.taxa ⊆ A ∪ B ∪ C := by
  rcases h with h | h | h
  · exact IsSplitBy.taxa_subset h
  · refine (IsSplitBy.taxa_subset h).trans ?_
    intro x hx
    simp only [mem_union] at hx ⊢
    tauto
  · refine (IsSplitBy.taxa_subset h).trans ?_
    intro x hx
    simp only [mem_union] at hx ⊢
    tauto

omit [Fintype X] in
/-- A quartet tree anchored at a tripartition has a taxon in its first part. -/
theorem IsAnchoredAt.exists_mem_left {A B C : Finset X} {s : QuartetTree X}
    (h : IsAnchoredAt A B C s) : ∃ x ∈ s.taxa, x ∈ A := by
  rcases h with ⟨a, ha, b, -, hm, -⟩ | ⟨b, -, c, -, -, hsub⟩ | ⟨c, -, a, ha, hm, -⟩
  · exact ⟨a, s.subset_taxa hm (by simp), ha⟩
  · have hc : (s.taxa \ {b, c}).Nonempty := by
      rw [← card_pos]
      have h1 := s.card_taxa
      have h2 : ({b, c} : Finset X).card ≤ 2 := card_le_two
      have := le_card_sdiff ({b, c} : Finset X) s.taxa
      omega
    obtain ⟨x, hx⟩ := hc
    exact ⟨x, (mem_sdiff.1 hx).1, hsub hx⟩
  · exact ⟨a, s.subset_taxa hm (by simp), ha⟩

/-- For the weights restricted to the quartet trees on `L`, the weight of a tripartition depends
only on the parts' taxa in `L`. -/
theorem tripartitionWeight_restrictWeight_congr (w : QuartetTree X → ℝ)
    {L A B C A' B' C' : Finset X}
    (hA : ∀ x ∈ L, x ∈ A ↔ x ∈ A') (hB : ∀ x ∈ L, x ∈ B ↔ x ∈ B')
    (hC : ∀ x ∈ L, x ∈ C ↔ x ∈ C') :
    tripartitionWeight (restrictWeight L w) A B C =
      tripartitionWeight (restrictWeight L w) A' B' C' := by
  unfold tripartitionWeight
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.taxa ⊆ L
  · rw [isAnchoredAt_congr (fun x hx => hA x (hs hx)) (fun x hx => hB x (hs hx))
      (fun x hx => hC x (hs hx))]
  · simp [restrictWeight, hs]

/-- A tree and its unrooted tree display the same quartet trees. -/
theorem displays_unroot_iff {H : Finset (Finset X)} {s : QuartetTree X} :
    Displays (unroot H) s ↔ Displays H s := by
  constructor
  · rintro ⟨A, hA, hAs⟩
    rcases mem_unroot.1 hA with ⟨hA, -⟩ | ⟨hA, -⟩
    · exact ⟨A, hA, hAs⟩
    · refine ⟨Aᶜ, hA, ?_⟩
      have : Aᶜ ∩ s.taxa = s.taxa \ (A ∩ s.taxa) := by
        ext x
        simp only [mem_inter, mem_compl, mem_sdiff]
        tauto
      rw [this]
      exact s.sdiff_mem hAs
  · rintro ⟨A, hA, hAs⟩
    refine ⟨A, mem_unroot.2 (Or.inl ⟨hA, ?_⟩), hAs⟩
    rintro rfl
    have h1 := s.card_of_mem hAs
    rw [univ_inter, s.card_taxa] at h1
    omega

/-- A tree and its unrooted tree have the same quartet score. -/
theorem quartetSupport_unroot (w : QuartetTree X → ℝ) (H : Finset (Finset X)) :
    quartetSupport w (unroot H) = quartetSupport w H := by
  unfold quartetSupport
  simp only [displays_unroot_iff]

/-- The anchor identity for a rooted binary tree on `L` and the weights restricted to `L`: twice
the quartet score is the sum of the weights of the nodes. -/
theorem two_mul_quartetSupport_restrictWeight (w : QuartetTree X → ℝ) {L : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree univ L R) :
    2 * quartetSupport (restrictWeight L w) R = treeWeight (restrictWeight L w) R := by
  by_cases hL : L = univ
  · subst hL
    rw [← quartetSupport_unroot]
    exact hR.two_mul_quartetSupport _
  have hLc : (Lᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h
    exact hL h
  obtain ⟨R', hR'⟩ := exists_isBinaryClusterTree hLc
  have hH := IsBinaryClusterTree.node (mem_univ L) (mem_univ Lᶜ) disjoint_compl_right hR hR'
  have h2 := IsBinaryClusterTree.treeWeight_node (restrictWeight L w) hR hR' disjoint_compl_right
  rw [union_compl] at hH h2
  have h1 := hH.two_mul_quartetSupport (restrictWeight L w)
  rw [quartetSupport_unroot, h2, compl_univ, tripartitionWeight_empty] at h1
  have hR'0 : treeWeight (restrictWeight L w) R' = 0 := by
    refine sum_eq_zero fun U hU => sum_eq_zero fun s _ => ite_eq_right_iff.2 fun hs => ?_
    obtain ⟨A, hA, B, -, -, hAB⟩ := hs
    obtain ⟨x, hx, hxA⟩ := IsAnchoredAt.exists_mem_left hAB
    have hxL : x ∉ L := by
      have := hR'.subset U hU ((mem_childClusters.1 hA).2.1.subset hxA)
      simpa using this
    exact ite_eq_right fun h => hxL (h hx)
  have hqs : quartetSupport (restrictWeight L w) (insert univ (R ∪ R')) =
      quartetSupport (restrictWeight L w) R := by
    unfold quartetSupport
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.taxa ⊆ L
    · congr 1
      apply propext
      constructor
      · rintro ⟨A, hA, hAs⟩
        rcases mem_insert.1 hA with rfl | hA
        · have h1 := s.card_of_mem hAs
          rw [univ_inter, s.card_taxa] at h1
          omega
        rcases mem_union.1 hA with hA | hA
        · exact ⟨A, hA, hAs⟩
        · have : A ∩ s.taxa = ∅ := by
            refine eq_empty_of_forall_notMem fun x hx => ?_
            have := hR'.subset A hA (mem_inter.1 hx).1
            exact mem_compl.1 this (hs (mem_inter.1 hx).2)
          have h1 := s.card_of_mem hAs
          rw [this, card_empty] at h1
          omega
      · rintro ⟨A, hA, hAs⟩
        exact ⟨A, mem_insert_of_mem (mem_union_left _ hA), hAs⟩
    · simp [restrictWeight, hs]
  rw [hqs, hR'0, add_zero, add_zero] at h1
  exact h1

/-- On a table of true weights, the value of a tree of the search space on `P` is its weight, the
sum of the weights of its nodes. -/
theorem IsTableTree.value_eq_treeWeight {w : QuartetTree X → ℝ} {L : Finset X} {W : Table X}
    (hW : IsWeightTable w L W) {P : Finset X} {R : Finset (Finset X)} {v : ℝ}
    (h : IsTableTree W L P R v) : v = treeWeight (restrictWeight L w) R := by
  induction h with
  | leaf x => rw [IsBinaryClusterTree.treeWeight_leaf]
  | @node P A R₁ R₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    have hw := IsBinaryClusterTree.treeWeight_node (restrictWeight L w) h₁.isBinaryClusterTree
      h₂.isBinaryClusterTree disjoint_sdiff
    rw [union_sdiff_of_subset hAP.subset] at hw
    rw [hw, ← ih₁, ← ih₂, hW _ c hc]
    congr 1
    exact tripartitionWeight_restrictWeight_congr w (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      fun x hx => by simp [hx]

/-- On a table of true weights, the value of a tree of the search space on all of `L` is twice its
quartet score for the weights restricted to `L` (each quartet is anchored at two nodes). -/
theorem IsTableTree.value_eq {w : QuartetTree X → ℝ} {L : Finset X} {W : Table X}
    (hW : IsWeightTable w L W) {R : Finset (Finset X)} {v : ℝ} (h : IsTableTree W L L R v) :
    v = 2 * quartetSupport (restrictWeight L w) R := by
  rw [h.value_eq_treeWeight hW, two_mul_quartetSupport_restrictWeight w h.isBinaryClusterTree]

/-! ### The running time of the dynamic program -/

/-- The number of entries of the table that `OptimalTreeDP(·, L, W)` can examine: the entries
`A|B|L - (A ∪ B)`. With memoization each cluster `P` is processed once, and its loop (line 18)
examines the entries with `A ∪ B = P`, so each entry at most once. -/
def dpCost (W : Table X) (L : Finset X) : ℕ :=
  (univ.filter fun t : Tripartition X => (W t).isSome ∧ t.2.2 = L \ (t.1 ∪ t.2.1)).card

end Wastral
