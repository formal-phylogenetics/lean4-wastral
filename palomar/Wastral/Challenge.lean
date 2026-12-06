module

public import Mathlib

/-! # wASTRAL (Zhang, Mirarab 2022): the statements of record

C. Zhang, S. Mirarab, *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based
Species Trees*, Molecular Biology and Evolution 39(12) (2022) msac215,
<https://doi.org/10.1093/molbev/msac215>, with its Supplementary Material.

The paper's theoretical results on weighting, with `sorry` proofs, in Mathlib's vocabulary, in the
namespace `WastralChallenge`. This module imports only Lean and Mathlib. The definitions it uses are
in the block of shared definitions below (copied from `Wastral/Defs.lean`), whose docstring gives
their conventions. Where a printed statement is false, the theorem of record is the corrected one,
and a companion theorem refutes the printed one.

## Weighting by support

* `prop1_unweighted`, `prop1_weighted` (**Proposition 1**). For a quartet with species topology
  `ab|cd`, under the MSC+Error+Support model with quality law `μ` on `[0, 1]` (mean `ᾱ`, variance
  `σ²`), internal branch `θ = 1 - e^{-d}` and a bias vector with bias at most `β`, the expected gap
  between the species topology and each alternative is at least `θ ᾱ - (2/3)(1 - ᾱ) β` for
  unweighted ASTRAL and `(1/9) θ (3 + 2β)(ᾱ² + σ²) + (2/9)(3 - β) θ ᾱ - (4/9)(1 - ᾱ) β` for
  wASTRAL-s. The weighted bound needs `β ≤ 1`, which the paper assumes implicitly (its worst case
  has `3 p₁ = 1 - β ≥ 0`); it is false for `β ∈ (1, 2]` (`prop1_weighted_false`).
* `theorem1` (**Theorem 1**). The parameter families `(θ_Q, ᾱ_Q, σ_α, β_Q) ∈ [0, 1]⁴` under which
  Proposition 1 guarantees unweighted ASTRAL a nonnegative gap on every quartet form a proper subset
  of those under which it guarantees wASTRAL-s one.
* `theorem1_four_taxa` (**Theorem 1**, what it means): on four taxa, at the point of its proof
  (`θ = 1/4`, `ᾱ = 1/2`, worst-case bias `β = 2/5`), with genes drawn independently from the model,
  the probability that the species tree has the largest unweighted score tends to `0`, and the
  probability that it has the strictly largest support-weighted score tends to `1`.

## Weighting by length

The true gene tree of each gene follows the multispecies coalescent with times on a rooted species
tree on four taxa (`QuartetSpeciesTree`, `geneTree`, `sourcesLaw`); `quartet_probabilities` ties
this construction to the known quartet probabilities `1 - (2/3) e^{-f}` and `(1/3) e^{-f}`.

* `prop2`, `prop2_printed_false` (**Proposition 2**, naive model, multiplier `λ`). `Var[X_G]` is
  bounded above and below as `f → 0`, and `E[X_G]/sqrt(Var[X_G]) = c(λ) f + O(f²)` with
  `c(λ) = sqrt(1 + (4λ + 4λ²)/(3(1 + 2λ)²)) sqrt(3/2)`, the value that the paper's proof computes.
  The printed constant `(1 + 4λ)/(1 + 2λ) sqrt(3/2)` is false for every `λ > 0`.
* `prop3`, `prop3_printed_false` (**Proposition 3**, variable-rate model). With the bound `ε` on the
  standard deviations of the multipliers that the paper's proof uses,
  `ε = (e^{-λL}/C)(20(λ + λ²)/(9(1 + 2λ)²))^{3/2}`, the ratio is at least
  `sqrt(3/2)(1 - 4λ²/(1 + 4λ)²)^{-1/2} f + O(f²)`, the printed constant. With the printed bound
  `ε² = (e^{-λL}/C)(20(λ + λ²)/(9(1 + 2λ)²))³` the statement is false (`λ = 1`, `L = 10`, one
  multiplier shared by all branches, with a two-point law).
* `theorem2_naive`, `theorem2_variable`, `theorem2_printed_false` (**Theorem 2**). For `k` genes
  with `c₁/f² ≤ k ≤ c₂/f²` and `f` small enough, the probability that weighting by length ranks the
  alternative `ac|bd` at least as high as the species topology is at most the same probability for
  unweighted ASTRAL, under the naive model and under the variable-rate model with the proof's `ε`.
  Under the printed hypotheses of Proposition 3 the inequality is reversed, strictly, for `λ = 1`,
  `L = 10`.

## Not in the Challenge

The optimization algorithm (Algorithms S1-S3 of the supplement, Theorems 3-6, Propositions 4-8,
Remarks 1-2) is formalized in the library (`Wastral/Algorithm/`), with Algorithm S1's counters,
the dynamic program and the divide-and-conquer algorithm as programs. Restated in Mathlib's
vocabulary these programs would exceed the size that Palomar allows a Challenge, so its statements
of record are the theoretical results on weighting above.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace WastralChallenge

open Finset MeasureTheory ProbabilityTheory

/-! ### Weighting by support -/

/-- The law of the true quartet topology under the multispecies coalescent:
`((1 + 2θ)/3, (1 - θ)/3, (1 - θ)/3)`, the species tree's topology first. -/
def mscProb (θ : ℝ) : Fin 3 → ℝ := ![(1 + 2 * θ) / 3, (1 - θ) / 3, (1 - θ) / 3]

/-- The probability that the estimated topology is `e` given the quality `α` and the true topology
`t`, `α [e = t] + (1 - α) p_e`; by the model's assumption, also the support of the estimated
topology `e`. -/
def estProb (p : Fin 3 → ℝ) (α : ℝ) (t e : Fin 3) : ℝ :=
  α * (if e = t then 1 else 0) + (1 - α) * p e

/-- `p` is a probability vector on the three topologies with bias at most `β`:
`|3 p_i - 1| ≤ β` for every `i`. -/
structure IsBiasBounded (p : Fin 3 → ℝ) (β : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1
  abs_le : ∀ i, |3 * p i - 1| ≤ β

/-- The worst case of the paper's Table 1: `3 p_1 = 1 - β`, `3 p_2 = 1 + β`, `3 p_3 = 1`. -/
def worstP (β : ℝ) : Fin 3 → ℝ := ![(1 - β) / 3, (1 + β) / 3, 1 / 3]

/-- The MSC+Error+Support model for one quartet and one gene: the joint law of the quality `α`,
the true topology `t` and the estimated topology `e`. The quality has law `μ`; given `α`, the pair
`(t, e)` has probability `mscProb θ t * estProb p α t e`. -/
def supportModel (μ : Measure ℝ) (θ : ℝ) (p : Fin 3 → ℝ) : Measure (ℝ × Fin 3 × Fin 3) :=
  ∑ t : Fin 3, ∑ e : Fin 3,
    (μ.withDensity fun α => ENNReal.ofReal (mscProb θ t * estProb p α t e)).map
      fun α => (α, t, e)

/-- `δ_G(j)` on an outcome `(α, t, e)`: the estimated topology is `j`. -/
def deltaEst (j : Fin 3) (x : ℝ × Fin 3 × Fin 3) : ℝ := if x.2.2 = j then 1 else 0

/-- `w_G(j)` on an outcome `(α, t, e)`, the weight of the topology `j` under equation (3): the
support `estProb p α t j` if the estimated topology is `j`, and `0` otherwise. -/
def weightEst (p : Fin 3 → ℝ) (j : Fin 3) (x : ℝ × Fin 3 × Fin 3) : ℝ :=
  if x.2.2 = j then estProb p x.1 x.2.1 j else 0

/-- The lower bound of Proposition 1 for unweighted ASTRAL: `θ ᾱ - (2/3)(1 - ᾱ) β`. -/
def boundUnweighted (θ α β : ℝ) : ℝ := θ * α - 2 / 3 * (1 - α) * β

/-- The lower bound of Proposition 1 for wASTRAL-s, with `σ` the standard deviation of the quality:
`(1/9) θ (3 + 2β)(ᾱ² + σ²) + (2/9)(3 - β) θ ᾱ - (4/9)(1 - ᾱ) β`. -/
def boundWeighted (θ α σ β : ℝ) : ℝ :=
  1 / 9 * θ * (3 + 2 * β) * (α ^ 2 + σ ^ 2) + 2 / 9 * (3 - β) * θ * α - 4 / 9 * (1 - α) * β

/-- The parameters `(θ_Q, ᾱ_Q, σ_α, β_Q)` of a quartet, in `[0, 1]⁴`. -/
def unitCube4 : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Set.Icc 0 1 ∧ x.2.1 ∈ Set.Icc 0 1 ∧ x.2.2.1 ∈ Set.Icc 0 1 ∧ x.2.2.2 ∈ Set.Icc 0 1}

/-- `D'`: the families of parameters, one quadruple per quartet `Q : ι`, under which Proposition 1
guarantees unweighted ASTRAL a nonnegative expected gap on every quartet. -/
def Dprime (ι : Type*) : Set (ι → ℝ × ℝ × ℝ × ℝ) :=
  {π | ∀ q, π q ∈ unitCube4 ∧ 0 ≤ boundUnweighted (π q).1 (π q).2.1 (π q).2.2.2}

/-- `D`: the families of parameters under which Proposition 1 guarantees wASTRAL-s a nonnegative
expected gap on every quartet. -/
def D (ι : Type*) : Set (ι → ℝ × ℝ × ℝ × ℝ) :=
  {π | ∀ q, π q ∈ unitCube4 ∧ 0 ≤ boundWeighted (π q).1 (π q).2.1 (π q).2.2.1 (π q).2.2.2}

/-! ### Rooted trees with heights and branch lengths -/

/-- A rooted binary tree whose leaves are labelled by `X`. -/
inductive RootedTree (X : Type*) where
  | leaf (x : X)
  | node (l r : RootedTree X)

namespace RootedTree

variable {X : Type*} [DecidableEq X]

/-- The labels of the leaves, from left to right. -/
def leaves : RootedTree X → List X
  | leaf x => [x]
  | node l r => l.leaves ++ r.leaves

/-- The set of the labels of the leaves. -/
def leafSet (t : RootedTree X) : Finset X := t.leaves.toFinset

/-- The clusters: for each node, the set of the labels below it. -/
def clusters : RootedTree X → Finset (Finset X)
  | leaf x => {{x}}
  | node l r => insert (l.leafSet ∪ r.leafSet) (l.clusters ∪ r.clusters)

/-- The branches, by the clusters of their lower nodes: every cluster but the root's. -/
def edges (t : RootedTree X) : Finset (Finset X) := t.clusters.erase t.leafSet

/-- The tree displays the quartet tree with cherries `P`, `Q`: their four labels are leaves, and
some cluster meets them in `P` or in `Q`. -/
def Displays (t : RootedTree X) (P Q : Finset X) : Prop :=
  P ∪ Q ⊆ t.leafSet ∧ ∃ C ∈ t.clusters, C ∩ (P ∪ Q) = P ∨ C ∩ (P ∪ Q) = Q

/-- `l(x, y)` for the pair `P = {x, y}` and branch lengths `len`: the total length of the branches
whose cluster contains exactly one of `x`, `y`. -/
def pairLength (t : RootedTree X) (len : Finset X → ℝ) (P : Finset X) : ℝ :=
  ∑ C ∈ t.edges.filter (fun C => (C ∩ P).card = 1), len C

/-- `δ_G(PQ)`: `1` if the tree displays the quartet tree with cherries `P`, `Q`, else `0`. -/
def delta (t : RootedTree X) (P Q : Finset X) : ℝ := by
  classical exact if t.Displays P Q then 1 else 0

/-- The weight of the quartet tree with cherries `P = {a, b}`, `Q = {c, d}` by branch length
(equation (4)): `exp(-(l(a, b) + l(c, d))) δ_G(ab|cd)`. -/
def lengthWeight (t : RootedTree X) (len : Finset X → ℝ) (P Q : Finset X) : ℝ :=
  Real.exp (-(t.pairLength len P + t.pairLength len Q)) * t.delta P Q

end RootedTree

/-- A rooted binary tree with the height of each node (indexed by its cluster). -/
structure TimedTree (X : Type*) where
  /-- The rooted binary tree. -/
  tree : RootedTree X
  /-- The height of the node with cluster `C`. -/
  height : Finset X → ℝ

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- A single lineage sampled at height `h`. -/
def leaf (x : X) (h : ℝ) : TimedTree X := ⟨.leaf x, fun _ => h⟩

/-- Two lineages coalescing at height `t`: a new root above the roots of `u` and `v`. -/
def join (u v : TimedTree X) (t : ℝ) : TimedTree X where
  tree := .node u.tree v.tree
  height C :=
    if C = u.tree.leafSet ∪ v.tree.leafSet then t
    else if C ∈ u.tree.clusters then u.height C else v.height C

/-- The height of the parent of the node with cluster `C`: the lowest node whose cluster strictly
contains `C`. -/
def parentHeight (T : TimedTree X) (C : Finset X) : ℝ :=
  sInf (T.height '' {D | D ∈ T.tree.clusters ∧ C ⊂ D})

/-- The length of the branch above the node with cluster `C`: `parentHeight C - height C`. -/
def branchLength (T : TimedTree X) (C : Finset X) : ℝ := T.parentHeight C - T.height C

end TimedTree

/-! ### Kingman's coalescent in one population -/

section Population

variable {X : Type*} [DecidableEq X]

/-- The pairs `(i, j)`, `i < j < n`, of positions of `n` lineages, in a fixed order. -/
def lineagePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

/-- The lineages after the lineages at positions `i < j` of `ls` coalesce at height `t`: the two
are removed and the joined lineage is put last. -/
def mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) : List (TimedTree X) :=
  match ls[i]?, ls[j]? with
  | some u, some v => (ls.eraseIdx j).eraseIdx i ++ [u.join v t]
  | _, _ => ls

/-- Kingman's coalescent in one population, for at most `steps` coalescences. The lineages `ls`
are present at height `t`. With `n ≥ 2` lineages, the next coalescence comes after the waiting
time `wait n`; if it comes before the top `top` of the population, the pair number `pick n` of
`lineagePairs n` coalesces and the process continues from the new height; otherwise the
lineages leave the population unchanged. -/
def coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) :
    ℕ → ℝ → List (TimedTree X) → List (TimedTree X)
  | 0, _, ls => ls
  | steps + 1, t, ls =>
    if 2 ≤ ls.length ∧ ((t + wait ls.length : ℝ) : WithTop ℝ) < top then
      let p := (lineagePairs ls.length).getD (pick ls.length) (0, 1)
      coalesceIn wait pick top steps (t + wait ls.length)
        (mergeLineages ls p.1 p.2 (t + wait ls.length))
    else ls

/-- Kingman's coalescent in one population, entered by the lineages `ls` at height `t`, up to the
top `top` of the population. -/
def coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (TimedTree X)) : List (TimedTree X) :=
  coalesceIn wait pick top ls.length t ls

end Population

/-! ### The random sources -/

/-- The rate `C(n, 2)` at which `n` lineages coalesce. -/
def coalescenceRate (n : ℕ) : ℝ := (n.choose 2 : ℕ)

/-- The independent random sources of the coalescent of one gene on a four-taxon species tree:
for each population `P : Fin 3` and each number `k + 2` of lineages in it, a waiting time; for each
population the index of the coalescing pair among three lineages and among four lineages. -/
abbrev Sources : Type := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3) × (Fin 3 → Fin 6)

/-- The waiting time of population `P` while `n ∈ {2, 3, 4}` lineages are in it. -/
def Sources.wait (ω : Sources) (P : Fin 3) (n : ℕ) : ℝ :=
  ω.1 P ⟨(n - 2) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The index, in `lineagePairs n`, of the pair that coalesces in population `P` while `n`
lineages are in it. -/
def Sources.pick (ω : Sources) (P : Fin 3) (n : ℕ) : ℕ :=
  if n = 3 then (ω.2.1 P : ℕ) else if n = 4 then (ω.2.2 P : ℕ) else 0

theorem coalescenceRate_pos (k : ℕ) : 0 < coalescenceRate (k + 2) := by
  unfold coalescenceRate
  exact_mod_cast Nat.choose_pos (by omega)

instance (k : ℕ) : IsProbabilityMeasure (expMeasure (coalescenceRate (k + 2))) :=
  isProbabilityMeasure_expMeasure (coalescenceRate_pos k)

instance : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 3))) :=
  isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ

instance : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 6))) :=
  isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ

/-- The law of the sources: independent waiting times, the one of population `P` with `k + 2`
lineages exponential with rate `C(k + 2, 2)`, and independent uniform choices of pairs. -/
def sourcesLaw : Measure Sources :=
  (Measure.pi fun _ : Fin 3 => Measure.pi fun k : Fin 3 =>
      expMeasure (coalescenceRate ((k : ℕ) + 2))).prod
    ((Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 3))).prod
      (Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 6))))

instance : IsProbabilityMeasure sourcesLaw := by
  unfold sourcesLaw
  infer_instance

/-! ### The species trees and the gene tree -/

/-- A rooted species tree on the four taxa `a, b, c, d = 0, 1, 2, 3` with topology `ab|cd`, with
coalescent-unit branch lengths: the caterpillar rooted on the branch of `d`, or the balanced
tree. -/
inductive QuartetSpeciesTree where
  /-- `(((a, b) p, c) q, d) r`: `p–q` of length `f`, `q–r` of length `y₀`, the branches of `a`,
  `b` (to `p`), `c` (to `q`) and `d` (to `r`) of lengths `la`, `lb`, `lc`, `ld`. -/
  | caterpillar (f y₀ la lb lc ld : ℝ)
  /-- `((a, b) p, (c, d) q) r`: `p–r` of length `x₀`, `q–r` of length `y₀`, the branches of `a`,
  `b` (to `p`) and `c`, `d` (to `q`) of lengths `la`, `lb`, `lc`, `ld`. -/
  | balanced (x₀ y₀ la lb lc ld : ℝ)

namespace QuartetSpeciesTree

/-- `f`: the length of the internal branch of the unrooted quartet (between `p` and `q`). -/
def f : QuartetSpeciesTree → ℝ
  | caterpillar f .. => f
  | balanced x₀ y₀ .. => x₀ + y₀

/-- `L`: the total length of the other branches. -/
def L : QuartetSpeciesTree → ℝ
  | caterpillar _ y₀ la lb lc ld => la + lb + lc + y₀ + ld
  | balanced _ _ la lb lc ld => la + lb + lc + ld

/-- All branch lengths are nonnegative. -/
def IsValid : QuartetSpeciesTree → Prop
  | caterpillar f y₀ la lb lc ld => 0 ≤ f ∧ 0 ≤ y₀ ∧ 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ 0 ≤ ld
  | balanced x₀ y₀ la lb lc ld => 0 ≤ x₀ ∧ 0 ≤ y₀ ∧ 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ 0 ≤ ld

/-- The clusters of the rooted species tree. -/
def clusters : QuartetSpeciesTree → Finset (Finset (Fin 4))
  | caterpillar .. => {{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ}
  | balanced .. => {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ}

/-- The height, from `p`, of the species node with cluster `D` (the root for other sets). -/
def nodeHeight : QuartetSpeciesTree → Finset (Fin 4) → ℝ
  | caterpillar f y₀ la lb lc ld, D =>
    if D = {0} then -la else if D = {1} then -lb else if D = {2} then f - lc
    else if D = {3} then f + y₀ - ld else if D = {0, 1} then 0 else if D = {0, 1, 2} then f
    else f + y₀
  | balanced x₀ y₀ la lb lc ld, D =>
    if D = {0} then -la else if D = {1} then -lb else if D = {2} then x₀ - y₀ - lc
    else if D = {3} then x₀ - y₀ - ld else if D = {0, 1} then 0 else if D = {2, 3} then x₀ - y₀
    else x₀

/-- **The true gene tree** of one gene under the multispecies coalescent on `S`, with the heights
of its nodes, as a function of the sources: each population runs Kingman's coalescent from the
bottom of its branch to its top, and the lineages leaving it enter the population above. -/
def geneTree : QuartetSpeciesTree → Sources → TimedTree (Fin 4)
  | caterpillar f y₀ la lb lc ld, ω =>
    let pq := coalescePopulation (ω.wait 0) (ω.pick 0) (f : WithTop ℝ) 0
      [.leaf 0 (-la), .leaf 1 (-lb)]
    let qr := coalescePopulation (ω.wait 1) (ω.pick 1) ((f + y₀ : ℝ) : WithTop ℝ) f
      (pq ++ [.leaf 2 (f - lc)])
    (coalescePopulation (ω.wait 2) (ω.pick 2) ⊤ (f + y₀)
      (qr ++ [.leaf 3 (f + y₀ - ld)])).headD (.leaf 0 0)
  | balanced x₀ y₀ la lb lc ld, ω =>
    let pr := coalescePopulation (ω.wait 0) (ω.pick 0) (x₀ : WithTop ℝ) 0
      [.leaf 0 (-la), .leaf 1 (-lb)]
    let qr := coalescePopulation (ω.wait 1) (ω.pick 1) (x₀ : WithTop ℝ) (x₀ - y₀)
      [.leaf 2 (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)]
    (coalescePopulation (ω.wait 2) (ω.pick 2) ⊤ x₀ (pr ++ qr)).headD (.leaf 0 0)

/-- The branch of the species tree in which the lineage of the gene node with cluster `C` lies at
height `h`: the branch above the highest species node at or below `h` whose cluster contains `C`. -/
def branchAt (S : QuartetSpeciesTree) (C : Finset (Fin 4)) (h : ℝ) : Finset (Fin 4) :=
  (S.clusters.filter fun D => C ⊆ D ∧ S.nodeHeight D ≤ h).sup id

/-- The substitution-unit length of the branch of the gene tree `T` above its node with cluster
`C` in the rate field `ρ` (`ρ D h`: the multiplier on the branch above the species node `D` at
height `h`): the integral of the rate along the lineage of that node. -/
def suLength (S : QuartetSpeciesTree) (ρ : Finset (Fin 4) → ℝ → ℝ) (T : TimedTree (Fin 4))
    (C : Finset (Fin 4)) : ℝ :=
  ∫ h in T.height C..T.parentHeight C, ρ (S.branchAt C h) h

/-- `X_G = w_G(ab|cd) - w_G(ac|bd)` under the naive model with multiplier `λ`. -/
def naiveX (lam : ℝ) (S : QuartetSpeciesTree) (ω : Sources) : ℝ :=
  (S.geneTree ω).tree.lengthWeight (fun C => lam * (S.geneTree ω).branchLength C) {0, 1} {2, 3} -
    (S.geneTree ω).tree.lengthWeight (fun C => lam * (S.geneTree ω).branchLength C) {0, 2} {1, 3}

/-- `X_G = w_G(ab|cd) - w_G(ac|bd)` under the variable-rate model, for the sources `p.1` of the
coalescent and the rate field `ρ p.2`, drawn independently. -/
def variableX {Ω' : Type*} (S : QuartetSpeciesTree) (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ)
    (p : Sources × Ω') : ℝ :=
  (S.geneTree p.1).tree.lengthWeight (S.suLength (ρ p.2) (S.geneTree p.1)) {0, 1} {2, 3} -
    (S.geneTree p.1).tree.lengthWeight (S.suLength (ρ p.2) (S.geneTree p.1)) {0, 2} {1, 3}

end QuartetSpeciesTree

/-- `E[X] / sqrt(Var[X])`. -/
def standardizedMean {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, X ω ∂μ) / Real.sqrt (variance X μ)

/-- `P(∑_{G ∈ 𝒢} w_G(ab|cd) ≤ ∑_{G ∈ 𝒢} w_G(ac|bd))` for `k` independent genes, each with the gene
tree `G ω`, `ω ∼ μ`, and branch lengths `len ω`. -/
def probLengthWrong {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → RootedTree (Fin 4)) (len : Ω → Finset (Fin 4) → ℝ) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k => μ).real
    {g | ∑ i, (G (g i)).lengthWeight (len (g i)) {0, 1} {2, 3} ≤
      ∑ i, (G (g i)).lengthWeight (len (g i)) {0, 2} {1, 3}}

/-- `P(∑_{G ∈ 𝒢} δ_G(ab|cd) ≤ ∑_{G ∈ 𝒢} δ_G(ac|bd))` for `k` independent genes, each with the gene
tree `G ω`, `ω ∼ μ`. -/
def probDeltaWrong {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → RootedTree (Fin 4)) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k => μ).real
    {g | ∑ i, (G (g i)).delta {0, 1} {2, 3} ≤ ∑ i, (G (g i)).delta {0, 2} {1, 3}}

/-- A law of random rate fields with mean multiplier `λ` and variance at most `ε²`: jointly
measurable, nonnegative and square integrable, of mean `λ` and variance at most `ε²` at every point
of the species tree; values at different points may be dependent in any way. -/
structure IsRateLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ) (lam ε : ℝ) : Prop where
  measurable : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2
  nonneg : ∀ᵐ ω ∂ν, ∀ D h, 0 ≤ ρ ω D h
  memLp : ∀ D h, MemLp (fun ω => ρ ω D h) 2 ν
  mean : ∀ D h, ∫ ω, ρ ω D h ∂ν = lam
  variance_le : ∀ D h, variance (fun ω => ρ ω D h) ν ≤ ε ^ 2

/-- The constant of Proposition 2, as its proof computes it:
`sqrt(1 + (4λ + 4λ²)/(3(1 + 2λ)²)) sqrt(3/2)`. -/
def prop2Const (lam : ℝ) : ℝ :=
  Real.sqrt (1 + (4 * lam + 4 * lam ^ 2) / (3 * (1 + 2 * lam) ^ 2)) * Real.sqrt (3 / 2)

/-- The constant of Proposition 2 as printed: `(1 + 4λ)/(1 + 2λ) sqrt(3/2)`. -/
def prop2PrintedConst (lam : ℝ) : ℝ := (1 + 4 * lam) / (1 + 2 * lam) * Real.sqrt (3 / 2)

/-- `C = (16 + 32λ) + (6 + 32λ + 32λ²) L`. -/
def prop3C (lam L : ℝ) : ℝ := (16 + 32 * lam) + (6 + 32 * lam + 32 * lam ^ 2) * L

/-- `g = 20(λ + λ²)/(9(1 + 2λ)²)`. -/
def prop3G (lam : ℝ) : ℝ := 20 * (lam + lam ^ 2) / (9 * (1 + 2 * lam) ^ 2)

/-- The bound on the variances of the multipliers as printed in Proposition 3:
`ε² = (e^{-λL}/C) g³`. -/
def printedEpsSq (lam L : ℝ) : ℝ := Real.exp (-lam * L) / prop3C lam L * prop3G lam ^ 3

/-- The bound on the standard deviations of the multipliers that the proof of Proposition 3 uses:
`ε = (e^{-λL}/C) g^{3/2}`. -/
def proofEps (lam L : ℝ) : ℝ :=
  Real.exp (-lam * L) / prop3C lam L * (prop3G lam * Real.sqrt (prop3G lam))

/-- The constant of Proposition 3: `sqrt(3/2) (1 - 4λ²/(1 + 4λ)²)^{-1/2}`. -/
def prop3Const (lam : ℝ) : ℝ :=
  Real.sqrt (3 / 2) / Real.sqrt (1 - 4 * lam ^ 2 / (1 + 4 * lam) ^ 2)

/-- The law of a two-point multiplier: `0` with probability `q = ε²/(λ² + ε²)` and `λ/(1 - q)`
with probability `1 - q`; its mean is `λ` and its variance `ε²`. -/
def twoPointMultiplier (lam ε : ℝ) : Measure ℝ :=
  (ε ^ 2 / (lam ^ 2 + ε ^ 2)).toNNReal • Measure.dirac 0 +
    (1 - ε ^ 2 / (lam ^ 2 + ε ^ 2)).toNNReal •
      Measure.dirac (lam / (1 - ε ^ 2 / (lam ^ 2 + ε ^ 2)))

instance (lam ε : ℝ) : IsFiniteMeasure (twoPointMultiplier lam ε) := by
  unfold twoPointMultiplier
  infer_instance

end WastralChallenge
-- END SHARED DEFINITIONS

namespace WastralChallenge

open Finset MeasureTheory ProbabilityTheory Filter Topology

/-! ### Weighting by support -/

/-- **Proposition 1, unweighted.** For each alternative topology `j`,
`E[δ_G(ab|cd) - δ_G(j)] ≥ θ ᾱ - (2/3)(1 - ᾱ) β`. -/
theorem prop1_unweighted {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) {j : Fin 3}
    (hj : j ≠ 0) :
    θ * (∫ α, α ∂μ) - 2 / 3 * (1 - ∫ α, α ∂μ) * β ≤
      ∫ x, (deltaEst 0 x - deltaEst j x) ∂supportModel μ θ p := by
  sorry

/-- **Proposition 1, weighted** (bias at most `1`). For each alternative topology `j`,
`E[w_G(ab|cd) - w_G(j)] ≥ (1/9) θ (3 + 2β)(ᾱ² + σ²) + (2/9)(3 - β) θ ᾱ - (4/9)(1 - ᾱ) β`. -/
theorem prop1_weighted {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) (hβ : β ≤ 1)
    {j : Fin 3} (hj : j ≠ 0) :
    1 / 9 * θ * (3 + 2 * β) * ((∫ α, α ∂μ) ^ 2 + variance id μ) +
        2 / 9 * (3 - β) * θ * (∫ α, α ∂μ) - 4 / 9 * (1 - ∫ α, α ∂μ) * β ≤
      ∫ x, (weightEst p 0 x - weightEst p j x) ∂supportModel μ θ p := by
  sorry

/-- **Proposition 1, weighted, is false for a bias `β ∈ (1, 2]`.** With the quality `0` and the
bias vector `(0, (1 + β)/3, (2 - β)/3)`, whose bias is `β`, the expected gap is below the bound. -/
theorem prop1_weighted_false {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hβ : 1 < β) (hβ2 : β ≤ 2) :
    IsBiasBounded ![0, (1 + β) / 3, (2 - β) / 3] β ∧
      ∫ x, (weightEst ![0, (1 + β) / 3, (2 - β) / 3] 0 x -
            weightEst ![0, (1 + β) / 3, (2 - β) / 3] 1 x)
          ∂supportModel (Measure.dirac 0) θ ![0, (1 + β) / 3, (2 - β) / 3] <
        1 / 9 * θ * (3 + 2 * β) * ((∫ α, α ∂(Measure.dirac (0 : ℝ))) ^ 2 +
            variance id (Measure.dirac (0 : ℝ))) +
          2 / 9 * (3 - β) * θ * (∫ α, α ∂(Measure.dirac (0 : ℝ))) -
          4 / 9 * (1 - ∫ α, α ∂(Measure.dirac (0 : ℝ))) * β := by
  sorry

/-- **Theorem 1.** For a nonempty set `ι` of quartets, `D' ⊊ D`: the reverse inclusion fails, and
some parameters guarantee wASTRAL-s a nonnegative gap on every quartet but not unweighted
ASTRAL. -/
theorem theorem1 (ι : Type*) [Nonempty ι] : Dprime ι ⊂ D ι := by
  sorry

/-- **Theorem 1 on four taxa.** Independent genes with the law of the MSC+Error+Support model at
`θ = 1/4`, a quality law on `[0, 1]` of mean `1/2` and the worst-case bias `2/5`: the probability
that the species topology `ab|cd` has the largest unweighted score after `k` genes tends to `0`,
and the probability that it has the strictly largest support-weighted score tends to `1`. -/
theorem theorem1_four_taxa {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hmean : ∫ α, α ∂μ = 1 / 2)
    {g : ℕ → Ω → ℝ × Fin 3 × Fin 3} (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g P)
    (hlaw : ∀ i, P.map (g i) = supportModel μ (1 / 4) (worstP (2 / 5))) :
    Tendsto (fun k => P {ω | ∀ j, ∑ i ∈ range k, deltaEst j (g i ω) ≤
        ∑ i ∈ range k, deltaEst 0 (g i ω)}) atTop (𝓝 0) ∧
      Tendsto (fun k => P {ω | ∀ j ≠ 0, ∑ i ∈ range k, weightEst (worstP (2 / 5)) j (g i ω) <
        ∑ i ∈ range k, weightEst (worstP (2 / 5)) 0 (g i ω)}) atTop (𝓝 1) := by
  sorry

/-! ### Weighting by length -/

/-- **The coalescent construction gives the multispecies coalescent's quartet probabilities.**
For a valid species tree with internal branch `f > 0`, the true gene tree displays `ab|cd` with
probability `1 - (2/3) e^{-f}` and each of `ac|bd`, `ad|bc` with probability `(1/3) e^{-f}`. -/
theorem quartet_probabilities (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f) :
    sourcesLaw.real {ω | (S.geneTree ω).tree.Displays {0, 1} {2, 3}} =
        1 - 2 / 3 * Real.exp (-S.f) ∧
      sourcesLaw.real {ω | (S.geneTree ω).tree.Displays {0, 2} {1, 3}} =
        1 / 3 * Real.exp (-S.f) ∧
      sourcesLaw.real {ω | (S.geneTree ω).tree.Displays {0, 3} {1, 2}} =
        1 / 3 * Real.exp (-S.f) := by
  sorry

/-- **Proposition 2**, corrected. Under the naive model with multiplier `λ ≥ 0`: for each `L ≥ 0`
the variance of `X_G` is bounded above and below by positive constants for the species trees with
`L(S) = L` and `f` small enough, and `E[X_G]/sqrt(Var[X_G]) = c(λ) f + O(f²)` uniformly. -/
theorem prop2 {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ L, 0 ≤ L → ∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid →
      S.L = L → 0 < S.f → S.f < f₀ →
        c₁ ≤ variance (S.naiveX lam) sourcesLaw ∧ variance (S.naiveX lam) sourcesLaw ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → 0 < S.f → S.f < f₀ →
      |standardizedMean (S.naiveX lam) sourcesLaw - prop2Const lam * S.f| ≤ C * S.f ^ 2 := by
  sorry

/-- **Proposition 2 as printed is false.** For every `λ > 0` and every family of species trees
`S f` with internal branch `f`, the printed asymptotics
`E[X_G]/sqrt(Var[X_G]) = (1 + 4λ)/(1 + 2λ) sqrt(3/2) f + O(f²)` fail as `f → 0⁺`. -/
theorem prop2_printed_false {lam : ℝ} (hlam : 0 < lam) (S : ℝ → QuartetSpeciesTree)
    (hS : ∀ f, 0 < f → (S f).IsValid ∧ (S f).f = f) :
    ¬ ∃ C, ∀ᶠ f in 𝓝[>] 0,
      |standardizedMean ((S f).naiveX lam) sourcesLaw - prop2PrintedConst lam * f| ≤
        C * f ^ 2 := by
  sorry

/-- **Proposition 3**, with the `ε` of the paper's proof. Under the variable-rate model, for rate
laws with mean `λ ≥ 0` and variances at most `ε² = proofEps λ L ^ 2`: the variance of `X_G` is
bounded above and below by positive constants, and
`E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4λ²/(1 + 4λ)²)^{-1/2} f + O(f²)`, uniformly over the species
trees with `L(S) = L` and over the rate laws. -/
theorem prop3 {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) :
    (∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f →
      S.f < f₀ → ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ), IsRateLaw ν ρ lam (proofEps lam L) →
          c₁ ≤ variance (S.variableX ρ) (sourcesLaw.prod ν) ∧
            variance (S.variableX ρ) (sourcesLaw.prod ν) ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ), IsRateLaw ν ρ lam (proofEps lam L) →
          prop3Const lam * S.f - C * S.f ^ 2 ≤
            standardizedMean (S.variableX ρ) (sourcesLaw.prod ν) := by
  sorry

/-- **Proposition 3 as printed is false.** Take `λ = 1`, `L = 10` and the printed bound
`ε² = printedEpsSq 1 10`. One multiplier shared by all branches, with the two-point law
`twoPointMultiplier 1 ε`, satisfies the printed hypotheses, and for every family of species trees
`S f` with internal branch `f` and `L = 10` the printed conclusion fails as `f → 0⁺`. -/
theorem prop3_printed_false :
    IsRateLaw (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))) (fun m _ _ => m) 1
        (Real.sqrt (printedEpsSq 1 10)) ∧
    ∀ S : ℝ → QuartetSpeciesTree, (∀ f, 0 < f → (S f).IsValid ∧ (S f).f = f ∧ (S f).L = 10) →
      ¬ ∃ C, ∀ᶠ f in 𝓝[>] 0, prop3Const 1 * f - C * f ^ 2 ≤
        standardizedMean ((S f).variableX fun m _ _ => m)
          (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10)))) := by
  sorry

/-- **Theorem 2** under the naive model. For `λ ≥ 0`, `L ≥ 0` and `0 < c₁`, there is `f₀ > 0` such
that for every valid species tree with `L(S) = L` and `0 < f < f₀`, and every number of genes `k`
with `c₁/f² ≤ k ≤ c₂/f²`, `P(∑ w_G(ab|cd) ≤ ∑ w_G(ac|bd)) ≤ P(∑ δ_G(ab|cd) ≤ ∑ δ_G(ac|bd))`. -/
theorem theorem2_naive {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
        probLengthWrong sourcesLaw (fun ω => (S.geneTree ω).tree)
            (fun ω C => lam * (S.geneTree ω).branchLength C) k ≤
          probDeltaWrong sourcesLaw (fun ω => (S.geneTree ω).tree) k := by
  sorry

/-- **Theorem 2** under the variable-rate model, with the `ε` of the paper's proof of
Proposition 3. -/
theorem theorem2_variable {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ), IsRateLaw ν ρ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν) (fun p => (S.geneTree p.1).tree)
              (fun p => S.suLength (ρ p.2) (S.geneTree p.1)) k ≤
            probDeltaWrong (sourcesLaw.prod ν) (fun p => (S.geneTree p.1).tree) k := by
  sorry

/-- **Theorem 2 is false under the printed hypotheses of Proposition 3.** With `λ = 1`, `L = 10`
and the shared two-point multiplier of `prop3_printed_false`, for `f` small enough and
`1/f² ≤ k ≤ 2/f²`, unweighted ASTRAL ranks the alternative at least as high as the species topology
with strictly smaller probability than weighting by length does. -/
theorem theorem2_printed_false :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = 10 → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, 1 / S.f ^ 2 ≤ k → (k : ℝ) ≤ 2 / S.f ^ 2 →
        probDeltaWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (fun p => (S.geneTree p.1).tree) k <
          probLengthWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (fun p => (S.geneTree p.1).tree)
            (fun p => S.suLength (fun _ _ => p.2) (S.geneTree p.1)) k := by
  sorry

end WastralChallenge
