module

public import Wastral.Score.Defs
public import Phylogenetics.MSC.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Kingman's coalescent with coalescence times on a rooted four-taxon species tree

Zhang, Mirarab 2022, Supplementary Material, "Weighting by length: Proof of Propositions 2 and 3
and Theorem 2" (pp. 31-43), and equation (10).

The theorems on weighting by length compare the length weights `w_G(ab|cd)` of true gene trees
with their topologies, so they need the multispecies coalescent with its coalescence *times*: a
gene tree with branch lengths in coalescent units (CU), not only its topology. This file builds it
on the two rooted shapes of a quartet species tree with unrooted topology `ab|cd`.

## Kingman's coalescent in one population

Equation (10) of the supplement: along a branch of the species tree holding `i` gene lineages,
the waiting time to the next coalescence is exponential with rate `C(i, 2)`, and the two lineages
that coalesce are a uniformly chosen pair, independent of the waiting time. `coalesceIn` runs this
process in one population (one branch of the species tree) between the height where its lineages
enter and the height `top` of the branch (`⊤` for the root branch, which lasts forever): while at
least two lineages are present and the next coalescence comes before `top`, a pair merges into
one lineage. The waiting times and the pairs are read from independent random sources, one fresh
source for each population and each number of lineages in it, so a source is used at most once
along any run. By memorylessness of the exponential law, restarting a fresh clock at the bottom
of each branch and after each coalescence gives Kingman's coalescent, and running the populations
from the leaves up, with the lineages leaving a branch entering its parent, is the multispecies
coalescent (Rannala, Yang 2003; Degnan, Rosenberg 2009).

## The sources

`Sources = (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3) × (Fin 3 → Fin 6)`: for each population `P`
that can hold two or more lineages (`0`: `p–q` of the caterpillar, `p–r` of the balanced tree;
`1`: `q–r`; `2`: the root branch) and each number `n = k + 2 ∈ {2, 3, 4}` of lineages in it, a
clock `clock P k`, exponential with rate `C(n, 2)`; for each population the pair chosen when it
holds three lineages (one of three) and when it holds four (one of six). `sourcesLaw` is their
product law. Some sources are not used by a given shape.

## The species trees

`QuartetSpeciesTree`: the rooted binary species trees on `a, b, c, d` (`0, 1, 2, 3`) with
unrooted topology `ab|cd`, with CU lengths. Up to relabelling the taxa inside the cherries `{a, b}`
and `{c, d}`, and exchanging the two cherries, every rooting is

* the caterpillar `(((a, b) p, c) q, d) r` (the paper's "unbalanced" case, rooted w.l.o.g. on the
  branch of `d`), with `f` the length of `p–q` (the internal branch of the quartet), `y₀` that of
  `q–r`, and terminal branches `la`, `lb` (to `p`), `lc` (to `q`), `ld` (to `r`);
* the balanced tree `((a, b) p, (c, d) q) r`, with `x₀` the length of `p–r`, `y₀` that of `q–r`,
  `f = x₀ + y₀`, and terminal branches `la`, `lb` (to `p`), `lc`, `ld` (to `q`).

A relabelling that brings another rooting to one of these may exchange the two alternative
quartet trees `ac|bd` and `ad|bc`; their length weights have the same joint law with that of
`ab|cd` (`alternatives_identDistrib`, `alternatives_identDistrib_variable`), so the results on
`X_G = w_G(ab|cd) - w_G(ac|bd)` hold for every rooting.

Heights are measured in CU from `p`. `QuartetSpeciesTree.L` is the paper's `L`, the total length
of the branches other than the internal one: `l(a,p) + l(b,p) + l(c,r) + l(d,r)` for the
caterpillar, `l(a,p) + l(b,p) + l(c,q) + l(d,q)` for the balanced tree.

## The gene tree

`QuartetSpeciesTree.geneTree S ω : TimedTree (Fin 4)`: the true gene tree `G*` of one gene, a
rooted binary gene tree with the height of each node; `TimedTree.toGeneTreeData` gives its CU
branch lengths (the height of the parent of a node minus that of the node) as a
`Wastral.GeneTreeData`, with supports `0` (unused).

* `sourcesLaw_clock`, `sourcesLaw_pick3`, `sourcesLaw_pick4`, `indepFun_clocks_picks`: equation
  (10), as properties of the sources.
* `geneTree_rootedDist`: the rooted topology of `geneTree` has the law of the multispecies
  coalescent of the collection (`Phylogenetics.SpeciesTree.rootedDist`).
* `prob_displays_abcd`, `prob_displays_acbd`, `prob_displays_adbc`: its unrooted topology has the
  probabilities `1 - (2/3) e^{-f}` and `(1/3) e^{-f}` (`msc-quartet`, Degnan 2013).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped Classical

namespace Wastral

/-! ### Timed gene trees -/

/-- A rooted binary gene tree whose nodes carry heights in coalescent units: `height C` is the
height of the node with cluster `C`. Heights grow towards the root; the leaves need not be at the
same height (a species tree in coalescent units need not be ultrametric). -/
structure TimedTree (X : Type*) where
  /-- The rooted binary gene tree. -/
  tree : GeneTree X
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

/-- The height of the lowest node whose cluster contains `S`; for `S = {u, v}`, the height of the
most recent common ancestor of `u` and `v`. -/
def mrcaHeight (T : TimedTree X) (S : Finset X) : ℝ :=
  sInf (T.height '' {C | C ∈ T.tree.clusters ∧ S ⊆ C})

/-- The height of the parent of the node with cluster `C`: the lowest node whose cluster strictly
contains `C`. -/
def parentHeight (T : TimedTree X) (C : Finset X) : ℝ :=
  sInf (T.height '' {D | D ∈ T.tree.clusters ∧ C ⊂ D})

/-- The gene tree with its branch lengths: the edge above the node with cluster `C` has length
`parentHeight C - height C`. Supports are not used by the length weighting and are set to `0`. -/
def toGeneTreeData (T : TimedTree X) : GeneTreeData X where
  tree := T.tree
  len C := T.parentHeight C - T.height C
  supp _ := 0

/-- The taxa `S` coalesce first: `S` is a cluster and no internal node is lower than its node. For
`S = {a, b}` this is the paper's "`p'` is the lowest point of coalescence". -/
def CoalescesFirst (T : TimedTree X) (S : Finset X) : Prop :=
  S ∈ T.tree.clusters ∧ ∀ C ∈ T.tree.clusters, 2 ≤ C.card → T.height S ≤ T.height C

end TimedTree

/-! ### Kingman's coalescent in one population -/

section Population

variable {X : Type*} [DecidableEq X]

/-- The pairs of positions `(i, j)`, `i < j < n`, among `n` lineages: the `C(n, 2)` pairs that can
coalesce. -/
def lineagePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

/-- The lineages after the lineages at positions `i < j` of `ls` coalesce at height `t`: the two
are removed and the joined lineage is put last. -/
def mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) : List (TimedTree X) :=
  match ls[i]?, ls[j]? with
  | some u, some v => (ls.eraseIdx j).eraseIdx i ++ [u.join v t]
  | _, _ => ls

/-- **Kingman's coalescent in one population**, for at most `steps` coalescences. The lineages
`ls` are present at height `t`. With `n ≥ 2` lineages, the next coalescence comes after the
waiting time `wait n` (an exponential time of rate `C(n, 2)` when the sources follow
`sourcesLaw`); if it comes before the top `top` of the population, the pair number `pick n` of
`lineagePairs n` (uniform) coalesces and the process continues from the new height; otherwise the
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
top `top` of the population: `coalesceIn` with enough steps for all the lineages to coalesce. -/
def coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (TimedTree X)) : List (TimedTree X) :=
  coalesceIn wait pick top ls.length t ls

end Population

/-! ### The random sources and their law -/

/-- The rate `C(n, 2)` at which `n` lineages coalesce in a population (equation (10)). -/
def coalescenceRate (n : ℕ) : ℝ := (n.choose 2 : ℕ)

theorem coalescenceRate_pos (k : ℕ) : 0 < coalescenceRate (k + 2) := by
  unfold coalescenceRate
  exact_mod_cast Nat.choose_pos (by omega)

instance (k : ℕ) : IsProbabilityMeasure (expMeasure (coalescenceRate (k + 2))) :=
  isProbabilityMeasure_expMeasure (coalescenceRate_pos k)

instance : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 3))) :=
  isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ

instance : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 6))) :=
  isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ

/-- The independent random sources of the coalescent of one gene on a four-taxon species tree:
for each population `P : Fin 3` and each number `k + 2` of lineages in it (`k : Fin 3`), a
waiting time; for each population the index of the coalescing pair among three lineages (one of
three pairs) and among four lineages (one of six pairs). -/
abbrev Sources : Type := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3) × (Fin 3 → Fin 6)

namespace Sources

/-- The waiting time of population `P` while `k + 2` lineages are in it. -/
def clock (ω : Sources) (P k : Fin 3) : ℝ := ω.1 P k

/-- The pair that coalesces in population `P` when it holds three lineages. -/
def pick3 (ω : Sources) (P : Fin 3) : Fin 3 := ω.2.1 P

/-- The pair that coalesces in population `P` when it holds four lineages. -/
def pick4 (ω : Sources) (P : Fin 3) : Fin 6 := ω.2.2 P

/-- The waiting time of population `P` while `n ∈ {2, 3, 4}` lineages are in it. -/
def wait (ω : Sources) (P : Fin 3) (n : ℕ) : ℝ :=
  ω.clock P ⟨(n - 2) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The index, in `lineagePairs n`, of the pair that coalesces in population `P` while `n`
lineages are in it (the only pair when `n = 2`). -/
def pick (ω : Sources) (P : Fin 3) (n : ℕ) : ℕ :=
  if n = 3 then (ω.pick3 P : ℕ) else if n = 4 then (ω.pick4 P : ℕ) else 0

end Sources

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

/-- **Equation (10)** (`eq:10`), the waiting times: under `sourcesLaw`, the waiting time of a
population while `k + 2` lineages are in it is exponential with rate `C(k + 2, 2)`. -/
theorem sourcesLaw_clock (P k : Fin 3) :
    sourcesLaw.map (fun ω => ω.clock P k) = expMeasure (coalescenceRate ((k : ℕ) + 2)) := by
  sorry

/-- **Equation (10)** (`eq:10`), the coalescing pair among three lineages is uniform. -/
theorem sourcesLaw_pick3 (P : Fin 3) :
    sourcesLaw.map (fun ω => ω.pick3 P) = uniformOn (Set.univ : Set (Fin 3)) := by
  sorry

/-- **Equation (10)** (`eq:10`), the coalescing pair among four lineages is uniform. -/
theorem sourcesLaw_pick4 (P : Fin 3) :
    sourcesLaw.map (fun ω => ω.pick4 P) = uniformOn (Set.univ : Set (Fin 6)) := by
  sorry

/-- **Equation (10)** (`eq:10`), independence: the waiting times are independent of one another
and of the choices of the coalescing pairs. -/
theorem indepFun_clocks_picks :
    iIndepFun (fun (Pk : Fin 3 × Fin 3) (ω : Sources) => ω.clock Pk.1 Pk.2) sourcesLaw ∧
      IndepFun (fun ω : Sources => ω.1) (fun ω : Sources => ω.2) sourcesLaw := by
  sorry

/-! ### The quartet trees on `a, b, c, d` -/

/-- The quartet tree `ab|cd` on the taxa `a, b, c, d = 0, 1, 2, 3`: the topology of the species
tree. -/
def quartetABCD : QuartetTree (Fin 4) := ⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩

/-- The quartet tree `ac|bd`. -/
def quartetACBD : QuartetTree (Fin 4) := ⟨{{0, 2}, {1, 3}}, by unfold IsQuartetTree; decide⟩

/-- The quartet tree `ad|bc`. -/
def quartetADBC : QuartetTree (Fin 4) := ⟨{{0, 3}, {1, 2}}, by unfold IsQuartetTree; decide⟩

/-! ### The species trees and the gene tree -/

/-- A rooted binary species tree on the taxa `a, b, c, d` (`0, 1, 2, 3`) with unrooted topology
`ab|cd`, with its branch lengths in coalescent units. See the module docstring. -/
inductive QuartetSpeciesTree where
  /-- The caterpillar `(((a, b) p, c) q, d) r`: `p–q` of length `f`, `q–r` of length `y₀`, the
  terminal branches of `a`, `b` (to `p`), `c` (to `q`) and `d` (to `r`) of lengths `la`, `lb`,
  `lc`, `ld`. -/
  | caterpillar (f y₀ la lb lc ld : ℝ)
  /-- The balanced tree `((a, b) p, (c, d) q) r`: `p–r` of length `x₀`, `q–r` of length `y₀`, the
  terminal branches of `a`, `b` (to `p`) and `c`, `d` (to `q`) of lengths `la`, `lb`, `lc`,
  `ld`. -/
  | balanced (x₀ y₀ la lb lc ld : ℝ)

namespace QuartetSpeciesTree

/-- `f`: the CU length of the internal branch of the unrooted quartet, the distance between the
anchors `p` and `q` of `S*`. -/
def f : QuartetSpeciesTree → ℝ
  | caterpillar f .. => f
  | balanced x₀ y₀ .. => x₀ + y₀

/-- `L`: the total CU length of the branches other than the internal one,
`l(a,p) + l(b,p) + l(c,r) + l(d,r)` (caterpillar) or `l(a,p) + l(b,p) + l(c,q) + l(d,q)`
(balanced). -/
def L : QuartetSpeciesTree → ℝ
  | caterpillar _ y₀ la lb lc ld => la + lb + lc + y₀ + ld
  | balanced _ _ la lb lc ld => la + lb + lc + ld

/-- All branch lengths are nonnegative. -/
def IsValid : QuartetSpeciesTree → Prop
  | caterpillar f y₀ la lb lc ld => 0 ≤ f ∧ 0 ≤ y₀ ∧ 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ 0 ≤ ld
  | balanced x₀ y₀ la lb lc ld => 0 ≤ x₀ ∧ 0 ≤ y₀ ∧ 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ 0 ≤ ld

/-- The clusters of the rooted species tree: the four leaves, the clusters of its internal nodes
below the root, and the root `univ`. -/
def clusters : QuartetSpeciesTree → Finset (Finset (Fin 4))
  | caterpillar .. => {{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ}
  | balanced .. => {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ}

/-- The CU length of the branch above the node with cluster `D` (`0` for the root and for sets
that are not clusters). -/
def branchLength : QuartetSpeciesTree → Finset (Fin 4) → ℝ
  | caterpillar f y₀ la lb lc ld, D =>
    if D = {0} then la else if D = {1} then lb else if D = {2} then lc else if D = {3} then ld
    else if D = {0, 1} then f else if D = {0, 1, 2} then y₀ else 0
  | balanced x₀ y₀ la lb lc ld, D =>
    if D = {0} then la else if D = {1} then lb else if D = {2} then lc else if D = {3} then ld
    else if D = {0, 1} then x₀ else if D = {2, 3} then y₀ else 0

/-- The height, in CU from `p`, of the node with cluster `D` (the root for sets that are not
clusters): `p = 0`, `q = f`, `r = f + y₀` for the caterpillar; `p = 0`, `r = x₀`, `q = x₀ - y₀`
for the balanced tree; each leaf is its terminal length below its parent. -/
def nodeHeight : QuartetSpeciesTree → Finset (Fin 4) → ℝ
  | caterpillar f y₀ la lb lc ld, D =>
    if D = {0} then -la else if D = {1} then -lb else if D = {2} then f - lc
    else if D = {3} then f + y₀ - ld else if D = {0, 1} then 0 else if D = {0, 1, 2} then f
    else f + y₀
  | balanced x₀ y₀ la lb lc ld, D =>
    if D = {0} then -la else if D = {1} then -lb else if D = {2} then x₀ - y₀ - lc
    else if D = {3} then x₀ - y₀ - ld else if D = {0, 1} then 0 else if D = {2, 3} then x₀ - y₀
    else x₀

/-- The height of the root `r` of the species tree. -/
def rootHeight (S : QuartetSpeciesTree) : ℝ := S.nodeHeight univ

/-- **The true gene tree `G*`** of one gene under the multispecies coalescent on `S`, with the
heights of its nodes, as a function of the sources. The lineages of the taxa enter at the heights
of the leaves of `S`; each population runs Kingman's coalescent (`coalescePopulation`) from the
bottom of its branch to its top, and the lineages leaving it enter the population above.

* Caterpillar: `a, b` in `p–q` (from `0` to `f`); what leaves it, with `c`, in `q–r` (from `f` to
  `f + y₀`); what leaves it, with `d`, in the root population (from `f + y₀`).
* Balanced: `a, b` in `p–r` (from `0` to `x₀`) and `c, d` in `q–r` (from `x₀ - y₀` to `x₀`);
  what leaves them in the root population (from `x₀`).

The root population always ends with one lineage, the gene tree. -/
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

/-- **The gene tree is a valid gene tree on the four taxa**: its leaves are `a, b, c, d`, each
once, and almost surely its branch lengths are nonnegative (the waiting times are nonnegative
almost surely). -/
theorem geneTree_isValid (S : QuartetSpeciesTree) (hS : S.IsValid) :
    (∀ ω, (S.geneTree ω).tree.leafSet = univ ∧ (S.geneTree ω).tree.leaves.Nodup) ∧
      ∀ᵐ ω ∂sourcesLaw, (S.geneTree ω).toGeneTreeData.IsValid := by
  sorry

/-- `σ` is the collection's species tree (`Phylogenetics.SpeciesTree`) with the rooted topology of
`S` and the lengths of its internal branches below the root (the lengths of pendant branches do
not matter with one lineage per taxon). -/
def IsSpeciesTree (S : QuartetSpeciesTree) (σ : SpeciesTree (Fin 4)) : Prop :=
  σ.clusters = S.clusters ∧
    ∀ D ∈ S.clusters, 2 ≤ D.card → D ≠ univ → σ.length D = S.branchLength D

/-- **The construction is the multispecies coalescent** (`eq:10`, the model of the supplement's
proofs). The rooted topology (the clusters) of `geneTree S` has the law of the multispecies
coalescent of the collection on the same species tree: the probability that its clusters are `G`
is `σ.rootedDist id G`, for every `σ` with the rooted topology and the internal branch lengths
of `S`. -/
theorem geneTree_rootedDist (S : QuartetSpeciesTree) (hS : S.IsValid) (σ : SpeciesTree (Fin 4))
    (hσ : S.IsSpeciesTree σ) (G : Finset (Finset (Fin 4))) :
    sourcesLaw.real {ω | (S.geneTree ω).tree.clusters = G} = σ.rootedDist id G := by
  sorry

/-- **The matching quartet tree** (`msc-quartet`, Degnan 2013): the true gene tree displays
`ab|cd` with probability `1 - (2/3) e^{-f} = (1 + 2θ)/3`, `θ = 1 - e^{-f}`. -/
theorem prob_displays_abcd (S : QuartetSpeciesTree) (hS : S.IsValid) :
    sourcesLaw.real {ω | (S.geneTree ω).toGeneTreeData.Displays quartetABCD} =
      1 - 2 / 3 * Real.exp (-S.f) := by
  sorry

/-- **The other quartet trees** (`msc-quartet`, Degnan 2013): the true gene tree displays `ac|bd`
with probability `(1/3) e^{-f} = (1 - θ)/3`. -/
theorem prob_displays_acbd (S : QuartetSpeciesTree) (hS : S.IsValid) :
    sourcesLaw.real {ω | (S.geneTree ω).toGeneTreeData.Displays quartetACBD} =
      1 / 3 * Real.exp (-S.f) := by
  sorry

/-- **The other quartet trees** (`msc-quartet`, Degnan 2013): the true gene tree displays `ad|bc`
with probability `(1/3) e^{-f} = (1 - θ)/3`. -/
theorem prob_displays_adbc (S : QuartetSpeciesTree) (hS : S.IsValid) :
    sourcesLaw.real {ω | (S.geneTree ω).toGeneTreeData.Displays quartetADBC} =
      1 / 3 * Real.exp (-S.f) := by
  sorry

end QuartetSpeciesTree

end Wastral
