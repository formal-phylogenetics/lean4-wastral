module

public import Wastral.Algorithm.Place
public import Wastral.Score.Condition6

/-!
# The base algorithm `NaivePlacement` (Algorithm S2; Corollary 1, Theorem 4)

Zhang, Mirarab 2022, Supplementary Algorithm S2 (procedure `NaivePlacement`), Methods "Dynamic
Programming" (Theorem 4, condition (6)) and the proof of Theorem 4 in the supplement (Corollary 1).

## The algorithm

`NaivePlacement(T, 𝒢, r)` runs `r` rounds. Round `i` shuffles `T` (line 4; the shuffle is an input
here, a list `π i` of the species of `T` without repetition), starts from the tree on
`T_1, T_2, T_3` (line 5), places `T_4, …, T_{|T|}` one by one with `Place` (lines 6-7), and adds the
table `W_i` of the last call to `Place` to `W*` (line 8, after the loop over `j`). The output is
`OptimalTreeDP(T, T, W*)` (line 9). When `|T| = 3` the loop of line 6 is empty and `W_i` is never
assigned; it is read as the empty table, and the dynamic program then has no tree on three species:
the algorithm needs `|T| ≥ 4`.

## Condition (6) and the claims

`GeneCondition6 w 𝒢 S*`: for every quartet tree `ab|cd` of `S*`,
`Σ_G w_G(ab|cd) > max(Σ_G w_G(ac|bd), Σ_G w_G(ad|bc))`. `Agrees R C T`: the rooted tree `R` and the
unrooted tree `T` display the same quartet trees on the species `C`, that is (for binary trees), `T`
restricted to `C` is the unrooted tree of `R`: the paper's "`S` is compatible with `S*`".

* Corollary 1 (`placeSpecies_agrees`): under (6), if `S` is compatible with `S*`, then so is the
  output `S'` of `Place`.
* Theorem 4 (`naivePlacement_agrees`, `naivePlacement_eq`): under (6), for every `r ≥ 1` and all
  shuffles, `NaivePlacement` outputs `S*`, restricted to `T`.
* Under (6), `S*` is the unique maximizer of the score among the binary trees
  (`score_lt_of_condition6`), and every species is a leaf of some gene tree
  (`GeneCondition6.exists_mem_leafSet`, when there are at least four species).
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Condition (6) -/

/-- **Condition (6)** of Theorem 4 for the weighting `w` (one of `weightUnweighted`,
`weightSupport`, `weightLength`, `weightHybrid`): for every quartet tree `ab|cd` of `S*`,
`Σ_{G ∈ 𝒢} w(ab|cd) > max(Σ_{G ∈ 𝒢} w(ac|bd), Σ_{G ∈ 𝒢} w(ad|bc))`. -/
def GeneCondition6 (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ} (𝒢 : Fin k → GeneTreeData X)
    (Sstar : Finset (Finset X)) : Prop :=
  Condition6 (fun s => ∑ g, w (𝒢 g) s) Sstar

/-- The rooted tree `R` and the unrooted tree `T` display the same quartet trees on the species
`C`: for binary trees, `T` restricted to `C` is the unrooted tree of `R`. -/
def Agrees (R : Finset (Finset X)) (C : Finset X) (T : Finset (Finset X)) : Prop :=
  ∀ s : QuartetTree X, s.taxa ⊆ C → (Displays R s ↔ Displays T s)

/-- **`S*` is the unique optimum** (proof of Theorem 5: "From the inequality (6), we can trivially
deduct that `S*` is the species tree topology that maximizes the weighted quartet score"): under
(6), every other binary tree has a smaller score. -/
theorem score_lt_of_condition6 (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ}
    {𝒢 : Fin k → GeneTreeData X} {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 w 𝒢 Sstar) {T : Finset (Finset X)} (hT : IsBinaryTree T) (hne : T ≠ Sstar) :
    score w 𝒢 T < score w 𝒢 Sstar := by
  sorry

/-- Under (6), with at least four species, every species is a leaf of some gene tree: a quartet tree
of `S*` containing a species in no gene tree would have weight `0`, as its alternatives. -/
theorem GeneCondition6.exists_mem_leafSet {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hX : 4 ≤ Fintype.card X) (j : X) :
    ∃ g, j ∈ (𝒢 g).leafSet := by
  sorry

/-! ### Corollary 1 -/

/-- **Corollary 1** (`supp:cor1`). Assume (6) for a binary tree `S*` on all the species, for the
hybrid weights of gene trees with distinct leaf labels. If the rooted binary tree `S` on `L_S` is
compatible with `S*`, then the output `S'` of `Place(i, S, 𝒢)` is a placement of `i` onto `S`
compatible with `S*`. Every species of `L_S ∪ {i}` is assumed to be a leaf of some gene tree (as for
Theorem 3); (6) implies it when there are at least four species
(`GeneCondition6.exists_mem_leafSet`). -/
theorem placeSpecies_agrees {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {R : Finset (Finset X)} {LS : Finset X}
    {i : X} (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) (hRS : Agrees R LS Sstar) :
    (placeSpecies 𝒢 R LS i).tree ∈ placements R i ∧
      Agrees (placeSpecies 𝒢 R LS i).tree (LS ∪ {i}) Sstar := by
  sorry

/-! ### `NaivePlacement` -/

/-- The rooted tree with leaves `a`, `b`, `c` (line 5), `((a, b), c)`. -/
def threeLeafTree (a b c : X) : Finset (Finset X) := {{a}, {b}, {c}, {a, b}, {a, b, c}}

/-- The state of a round of placements: the current tree `S_i` and its species, the table `W_i` of
the last call to `Place`, and the running time so far. -/
structure RoundState (X : Type*) where
  /-- The current tree. -/
  tree : Finset (Finset X)
  /-- Its species. -/
  taxa : Finset X
  /-- The table of the last call to `Place` (empty before the first). -/
  table : Table X
  /-- The running time of the calls to `Place` so far. -/
  cost : ℕ

/-- Lines 6-7 of Algorithm S2 (and lines 22-23 of Algorithm S3): `W_i, S_i, e ← Place(j, S_i, 𝒢)`
for the species `j` of `rest` in turn. -/
def placeAll {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (ρ : RoundState X) (rest : List X) :
    RoundState X :=
  rest.foldl (fun ρ j =>
    let out := placeSpecies 𝒢 ρ.tree ρ.taxa j
    ⟨out.tree, insert j ρ.taxa, out.table, ρ.cost + out.cost⟩) ρ

/-- One round of Algorithm S2 (lines 5-7) on the shuffled species `π`: the tree on the first three
species, then `Place` for each of the others. -/
def naiveRound {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (π : List X) : RoundState X :=
  match π with
  | a :: b :: c :: rest =>
    placeAll 𝒢 ⟨threeLeafTree a b c, {a, b, c}, fun _ => none, 0⟩ rest
  | _ => ⟨∅, ∅, fun _ => none, 0⟩

/-- "Add all elements of `W_i` to `W*`" for the rounds `i = 1, …, r` in turn, from the empty table
(lines 2 and 8); a later round overwrites an entry of an earlier one. -/
def collectTables {r : ℕ} (W : Fin r → Table X) : Table X :=
  (List.finRange r).foldl (fun acc i t => (W i t).or (acc t)) fun _ => none

/-- `NaivePlacement(T, 𝒢, r)` (Algorithm S2, lines 1-9), with the shuffles `π i` of line 4 as input:
the output tree `OptimalTreeDP(T, T, W*)`, and the running time (the calls to `Place`, and the
entries of `W*` the final dynamic program can examine). -/
def naivePlacement {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (T : Finset X) (r : ℕ)
    (π : Fin r → List X) : Finset (Finset X) × ℕ :=
  let Wstar := collectTables fun i => (naiveRound 𝒢 (π i)).table
  (optimalTreeDP Wstar T T, ∑ i, (naiveRound 𝒢 (π i)).cost + dpCost Wstar T)

/-! ### Theorem 4 -/

/-- **Theorem 4** (`thm:4`), on any set of species. If a binary tree `S*` on all the species
satisfies (6) for the hybrid weights of gene trees with distinct leaf labels, then for every set `T`
of at least four species, every `r ≥ 1` and all shuffles, `NaivePlacement(T, 𝒢, r)` returns a rooted
binary tree on `T` whose unrooted tree is `S*` restricted to `T`. Algorithm S3 uses it on subsets of
the species. On fewer than four species the dynamic program of line 9 has an empty table and returns
no tree. -/
theorem naivePlacement_agrees {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {T : Finset X} (hT : 4 ≤ T.card) {r : ℕ}
    (hr : 0 < r) (π : Fin r → List X) (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = T) :
    IsBinaryClusterTree univ T (naivePlacement 𝒢 T r π).1 ∧
      Agrees (naivePlacement 𝒢 T r π).1 T Sstar := by
  sorry

/-- **Theorem 4** (`thm:4`). If a binary tree `S*` on the species `L_S` satisfies (6) for the hybrid
weights of gene trees with distinct leaf labels, and there are at least four species, then for every
`r ≥ 1` and all shuffles the output of `NaivePlacement(L_S, 𝒢, r)` is `S*`. -/
theorem naivePlacement_eq {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hX : 4 ≤ Fintype.card X) {r : ℕ}
    (hr : 0 < r) (π : Fin r → List X) (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    unroot (naivePlacement 𝒢 univ r π).1 = Sstar := by
  sorry

/-- **Theorem 4 for the other weightings** (`thm:4`, with `hybrid:special`). The algorithm computes
hybrid weights; it computes the weighting `w` on the gene trees `φ G` whose hybrid weights are those
of `w` (`withLengthZero` for the support weights (3), `withSupportOne` for the length weights (4),
both for (2)). If `S*` satisfies (6) for `w`, `NaivePlacement` on the gene trees `φ G` outputs
`S*`. -/
theorem naivePlacement_eq_of_weighting (w : GeneTreeData X → QuartetTree X → ℝ)
    (φ : GeneTreeData X → GeneTreeData X) (hφ : ∀ G, (φ G).weightHybrid = w G ∧ (φ G).tree = G.tree)
    {k : ℕ} {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar) (h6 : GeneCondition6 w 𝒢 Sstar)
    (hX : 4 ≤ Fintype.card X) {r : ℕ} (hr : 0 < r) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    unroot (naivePlacement (fun g => φ (𝒢 g)) univ r π).1 = Sstar := by
  sorry

end Wastral
