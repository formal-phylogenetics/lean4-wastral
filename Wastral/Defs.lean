module

public import Mathlib

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Wastral/Challenge.lean` (formalize-math-paper, `references/palomar.md`, Section 2). They
are in the namespace `WastralChallenge`, with the Challenge's theorems.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection. The library proves
that these definitions agree with its own (`Wastral.Challenge.Bridge`).

## Conventions

* **Weighting by support** (Zhang, Mirarab 2022, "MSC+Error+Support Model"). For one quartet
  `Q = {a, b, c, d}` whose species tree topology is `ab|cd` and one gene, the three topologies are
  indexed by `Fin 3`: `0` is `ab|cd`, `1` is `ac|bd`, `2` is `ad|bc`. An outcome is a triple
  `(α, t, e)`: the quality `α ∈ [0, 1]` of the gene tree on `Q`, the true topology `t` and the
  estimated topology `e`. `supportModel μ θ p` is its law: `α ~ μ`; independently, `t` has the
  multispecies coalescent's law `((1 + 2θ)/3, (1 - θ)/3, (1 - θ)/3)` with `θ = 1 - e^{-d}`, `d` the
  coalescent-unit length of the quartet's internal branch; given `α` and `t`, `e = t` with
  probability `α`, otherwise `e` is drawn from the bias vector `p`. The support of the estimated
  topology, hence its weight in equation (3), is `estProb p α t e`.
* **Trees.** A rooted binary tree with leaves labelled by `X` is an inductive `RootedTree X`; a node
  is identified by its cluster, the set of labels below it. A `TimedTree` adds a height to every
  node; the branch above the node with cluster `C` has length `parentHeight C - height C`. A
  quartet tree `ab|cd` is given by its two cherries `{a, b}`, `{c, d}`; a tree with branch lengths
  `len` displays it when its leaves include `a, b, c, d` and some cluster meets them in a cherry,
  and its weight by branch length (equation (4)) is `exp(-(l(a, b) + l(c, d)))`, `l(x, y)` being the
  total length of the branches whose cluster contains exactly one of `x`, `y`.
* **The multispecies coalescent with times on four taxa** (`Fin 4`, `a, b, c, d = 0, 1, 2, 3`,
  species topology `ab|cd`). `QuartetSpeciesTree` is either the caterpillar `((a, b) p, c) q, d) r`
  (rooted on the branch of `d`) or the balanced `((a, b) p, (c, d) q) r`, with coalescent-unit
  branch lengths. In each population (branch of the species tree) Kingman's coalescent runs: with
  `n` lineages, the next coalescence comes after an exponential time of rate `C(n, 2)`, and the
  pair is uniform and independent of the time (equation (10)); the lineages leaving a branch enter
  the branch above. The random sources are independent exponential clocks, one for each population
  and number of lineages, and independent uniform choices of pairs (`sourcesLaw`), so that the
  gene tree is a function `QuartetSpeciesTree.geneTree S ω` of the sources `ω`. Heights are in
  coalescent units from the node `p`.
* **Weighting by length.** In the naive model the input gene tree has the true gene tree's topology
  and all its coalescent-unit lengths multiplied by `λ`; in the variable-rate model each branch of
  the species tree carries a random rate field `ρ` (a multiplier per height), drawn independently
  of the coalescent, and a branch of the gene tree has as length the integral of the rate along its
  lineage. `X_G = w_G(ab|cd) - w_G(ac|bd)` with the weights of equation (4), and
  `Y_G = δ_G(ab|cd) - δ_G(ac|bd)` for unweighted ASTRAL.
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
