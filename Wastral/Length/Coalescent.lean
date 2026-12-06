module

public import Wastral.Score.Defs
public import Wastral.Basic.Probability.Distributions.Exponential
public import Wastral.Basic.MeasureTheory.Measure.Prod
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

/-! ### The topology of the lineages: coalescences without heights -/

section Topology

variable {X : Type*}

/-- The trees after the trees at positions `i < j` of `ls` are joined: the two are removed and the
joined tree is put last (`mergeLineages` without the heights). -/
def mergeTrees (ls : List (GeneTree X)) (i j : ℕ) : List (GeneTree X) :=
  match ls[i]?, ls[j]? with
  | some u, some v => (ls.eraseIdx j).eraseIdx i ++ [.node u v]
  | _, _ => ls

/-- The positions of the pair of lineages that coalesces among `n` lineages for the choice
`pick n`. -/
def pairOf (pick : ℕ → ℕ) (n : ℕ) : ℕ × ℕ := (lineagePairs n).getD (pick n) (0, 1)

/-- `m` successive coalescences, the pairs chosen by `pick`: the topology of `coalesceIn`. -/
def runMerges (pick : ℕ → ℕ) : ℕ → List (GeneTree X) → List (GeneTree X)
  | 0, ls => ls
  | m + 1, ls =>
    runMerges pick m (mergeTrees ls (pairOf pick ls.length).1 (pairOf pick ls.length).2)

/-- The number of coalescences that `coalesceIn wait pick top steps t` performs on `n`
lineages. -/
def numMerges (wait : ℕ → ℝ) (top : WithTop ℝ) : ℕ → ℝ → ℕ → ℕ
  | 0, _, _ => 0
  | s + 1, t, n =>
    if 2 ≤ n ∧ ((t + wait n : ℝ) : WithTop ℝ) < top then numMerges wait top s (t + wait n) (n - 1) + 1
    else 0

/-- The pairs of `lineagePairs n` are pairs of positions `i < j < n`. -/
theorem mem_lineagePairs {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ lineagePairs n) : p.1 < p.2 ∧ p.2 < n := by
  unfold lineagePairs at hp
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨j, hj, i, hi, rfl⟩ := hp
  exact ⟨hi, hj⟩

/-- Among `n ≥ 2` lineages, `pairOf` gives two positions `i < j < n`. -/
theorem pairOf_lt (pick : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (pairOf pick n).1 < (pairOf pick n).2 ∧ (pairOf pick n).2 < n := by
  unfold pairOf
  rw [List.getD_eq_getElem?_getD]
  rcases h : (lineagePairs n)[pick n]? with _ | p
  · simp only [Option.getD_none]
    omega
  · exact mem_lineagePairs (List.mem_of_getElem? h)

theorem length_mergeTrees_le (ls : List (GeneTree X)) (i j : ℕ) :
    (mergeTrees ls i j).length ≤ ls.length := by
  unfold mergeTrees
  rcases hi : ls[i]? with _ | u <;> rcases hj : ls[j]? with _ | v <;> simp only [le_refl]
  have hj' : j < ls.length := (List.getElem?_eq_some_iff.1 hj).1
  simp only [List.length_append, List.length_singleton, List.length_eraseIdx]
  split_ifs <;> omega

theorem length_mergeTrees {ls : List (GeneTree X)} {i j : ℕ} (hij : i < j) (hj : j < ls.length) :
    (mergeTrees ls i j).length = ls.length - 1 := by
  unfold mergeTrees
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj]
  simp only
  rw [List.length_append, List.length_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hj]; omega),
    List.length_eraseIdx_of_lt hj, List.length_singleton]
  omega

/-- After `m < n` coalescences among `n` lineages, `n - m` lineages are left. -/
theorem length_runMerges (pick : ℕ → ℕ) {m : ℕ} {ls : List (GeneTree X)} (hm : m < ls.length) :
    (runMerges pick m ls).length = ls.length - m := by
  induction m generalizing ls with
  | zero => rfl
  | succ m ih =>
    have h := pairOf_lt pick (n := ls.length) (by omega)
    rw [runMerges, ih (by rw [length_mergeTrees h.1 h.2]; omega), length_mergeTrees h.1 h.2]
    omega

/-- `runMerges` only reads the choices of pairs for at most as many lineages as it starts with. -/
theorem runMerges_congr {pick pick' : ℕ → ℕ} (m : ℕ) {ls : List (GeneTree X)}
    (h : ∀ n ≤ ls.length, pick n = pick' n) : runMerges pick m ls = runMerges pick' m ls := by
  induction m generalizing ls with
  | zero => rfl
  | succ m ih =>
    rw [runMerges, runMerges, pairOf, pairOf, h _ le_rfl]
    exact ih fun n hn => h n (hn.trans (length_mergeTrees_le _ _ _))

variable [DecidableEq X]

theorem map_tree_mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) :
    (mergeLineages ls i j t).map TimedTree.tree = mergeTrees (ls.map TimedTree.tree) i j := by
  unfold mergeLineages mergeTrees
  rw [List.getElem?_map, List.getElem?_map]
  rcases ls[i]? with _ | u <;> rcases ls[j]? with _ | v <;>
    simp [List.eraseIdx_map, TimedTree.join]

/-- The trees of the lineages after Kingman's coalescent in one population: `numMerges`
coalescences of the trees, the pairs chosen by `pick`. -/
theorem map_tree_coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (steps : ℕ) (t : ℝ)
    (ls : List (TimedTree X)) :
    (coalesceIn wait pick top steps t ls).map TimedTree.tree =
      runMerges pick (numMerges wait top steps t ls.length) (ls.map TimedTree.tree) := by
  induction steps generalizing t ls with
  | zero => rfl
  | succ s ih =>
    rw [coalesceIn, numMerges]
    split_ifs with h
    · have hp := pairOf_lt pick h.1
      have hlen : (mergeLineages ls (pairOf pick ls.length).1 (pairOf pick ls.length).2
          (t + wait ls.length)).length = ls.length - 1 := by
        rw [← List.length_map (f := TimedTree.tree), map_tree_mergeLineages,
          length_mergeTrees hp.1 (by simpa using hp.2), List.length_map]
      simp only [runMerges]
      rw [← pairOf, ih, hlen, map_tree_mergeLineages, List.length_map]
    · rfl

/-- In the population above the root, all the lineages coalesce. -/
theorem numMerges_top (wait : ℕ → ℝ) (s : ℕ) (t : ℝ) {n : ℕ} (hn : n - 1 ≤ s) :
    numMerges wait ⊤ s t n = n - 1 := by
  induction s generalizing t n with
  | zero => rw [numMerges]; omega
  | succ s ih =>
    rw [numMerges]
    split_ifs with h
    · rw [ih _ (by omega)]
      omega
    · simp only [WithTop.coe_lt_top, and_true, not_le] at h
      omega

/-- Kingman's coalescent in one population with two lineages entering at `t`: they coalesce
when the waiting time ends before the top. -/
theorem numMerges_two (wait : ℕ → ℝ) (top : WithTop ℝ) (t : ℝ) :
    numMerges wait top 2 t 2 = if ((t + wait 2 : ℝ) : WithTop ℝ) < top then 1 else 0 := by
  rw [numMerges, numMerges]
  by_cases h : ((t + wait 2 : ℝ) : WithTop ℝ) < top
  · rw [ite_eq_left ⟨le_rfl, h⟩, ite_eq_left h, ite_eq_right (fun h' => absurd h'.1 (by norm_num))]
  · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]

/-- Kingman's coalescent in one population with three lineages entering at `t`. -/
theorem numMerges_three (wait : ℕ → ℝ) (top : WithTop ℝ) (t : ℝ) :
    numMerges wait top 3 t 3 =
      if ((t + wait 3 : ℝ) : WithTop ℝ) < top then
        (if ((t + wait 3 + wait 2 : ℝ) : WithTop ℝ) < top then 2 else 1)
      else 0 := by
  rw [numMerges, numMerges, numMerges]
  simp only [show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
  by_cases h3 : ((t + wait 3 : ℝ) : WithTop ℝ) < top
  · rw [ite_eq_left ⟨by norm_num, h3⟩, ite_eq_left h3]
    by_cases h2 : ((t + wait 3 + wait 2 : ℝ) : WithTop ℝ) < top
    · rw [ite_eq_left ⟨le_rfl, h2⟩, ite_eq_left h2, ite_eq_right (fun h' => absurd h'.1 (by norm_num))]
    · rw [ite_eq_right (fun h' => h2 h'.2), ite_eq_right h2]
  · rw [ite_eq_right (fun h' => h3 h'.2), ite_eq_right h3]

end Topology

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

@[fun_prop]
theorem measurable_clock (P k : Fin 3) : Measurable fun ω : Sources => ω.clock P k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply P).comp measurable_fst)

@[fun_prop]
theorem measurable_pick3 (P : Fin 3) : Measurable fun ω : Sources => ω.pick3 P :=
  (measurable_pi_apply P).comp (measurable_fst.comp measurable_snd)

@[fun_prop]
theorem measurable_pick4 (P : Fin 3) : Measurable fun ω : Sources => ω.pick4 P :=
  (measurable_pi_apply P).comp (measurable_snd.comp measurable_snd)

/-- The law of the waiting times. -/
def clocksLaw : Measure (Fin 3 → Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin 3 => Measure.pi fun k : Fin 3 =>
    expMeasure (coalescenceRate ((k : ℕ) + 2))

/-- The law of the choices of pairs. -/
def picksLaw : Measure ((Fin 3 → Fin 3) × (Fin 3 → Fin 6)) :=
  (Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 3))).prod
    (Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 6)))

instance : IsProbabilityMeasure clocksLaw := by
  unfold clocksLaw
  infer_instance

instance : IsProbabilityMeasure picksLaw := by
  unfold picksLaw
  infer_instance

/-- The sources are the waiting times and, independently, the choices of pairs. -/
theorem sourcesLaw_eq_prod : sourcesLaw = clocksLaw.prod picksLaw := rfl

/-- The law of the waiting times on a box. -/
theorem clocksLaw_pi (s : Fin 3 → Fin 3 → Set ℝ) :
    clocksLaw (Set.univ.pi fun P => Set.univ.pi (s P)) =
      ∏ P, ∏ k : Fin 3, expMeasure (coalescenceRate ((k : ℕ) + 2)) (s P k) := by
  rw [clocksLaw, Measure.pi_pi]
  simp only [Measure.pi_pi]

/-- The law of the waiting times on a box, in real numbers. -/
theorem clocksLaw_real_pi (s : Fin 3 → Fin 3 → Set ℝ) :
    clocksLaw.real (Set.univ.pi fun P => Set.univ.pi (s P)) =
      ∏ P, ∏ k : Fin 3, (expMeasure (coalescenceRate ((k : ℕ) + 2))).real (s P k) := by
  simp only [measureReal_def, clocksLaw_pi, ENNReal.toReal_prod]

/-- The choices of pairs that the gene tree reads: among three lineages in population `1`, and
among three and four lineages above the root. -/
def readPicks (q : (Fin 3 → Fin 3) × (Fin 3 → Fin 6)) : Fin 3 × Fin 3 × Fin 6 :=
  (q.1 1, q.1 2, q.2 2)

theorem measurable_readPicks : Measurable readPicks := by
  unfold readPicks
  fun_prop

theorem picksLaw_real_readPicks (b : Fin 3 × Fin 3 × Fin 6) :
    picksLaw.real (readPicks ⁻¹' {b}) = 1 / 54 := by
  obtain ⟨b1, b2, b3⟩ := b
  have hset : readPicks ⁻¹' {(b1, b2, b3)} =
      (Set.univ.pi fun P : Fin 3 => if P = 1 then {b1} else if P = 2 then {b2} else Set.univ) ×ˢ
        (Set.univ.pi fun P : Fin 3 => if P = 2 then {b3} else Set.univ) := by
    ext q
    simp only [readPicks, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
      Set.mem_univ_pi]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun P => ?_, fun P => ?_⟩ <;> fin_cases P <;> simp [h1, h2, h3]
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h1 1, by simpa using h1 2, by simpa using h2 2⟩
  rw [hset, picksLaw, measureReal_prod_prod, measureReal_def, measureReal_def, Measure.pi_pi,
    Measure.pi_pi]
  simp [Fin.prod_univ_three, uniformOn_univ]
  norm_num

/-- The rates of coalescence of two, three and four lineages. -/
theorem coalescenceRate_two : coalescenceRate 2 = 1 := by simp [coalescenceRate]
theorem coalescenceRate_three : coalescenceRate 3 = 3 := by simp [coalescenceRate, Nat.choose]
theorem coalescenceRate_four : coalescenceRate 4 = 6 := by simp [coalescenceRate, Nat.choose]

/-- Two waiting times are independent and exponential. -/
theorem clocksLaw_real_two {P Q k l : Fin 3} (h : (P, k) ≠ (Q, l)) (A B : Set ℝ) :
    clocksLaw.real {c | c P k ∈ A ∧ c Q l ∈ B} =
      (expMeasure (coalescenceRate ((k : ℕ) + 2))).real A *
        (expMeasure (coalescenceRate ((l : ℕ) + 2))).real B := by
  have hset : {c : Fin 3 → Fin 3 → ℝ | c P k ∈ A ∧ c Q l ∈ B} =
      Set.univ.pi fun P' => Set.univ.pi fun k' =>
        (if (P', k') = (P, k) then A else Set.univ) ∩ (if (P', k') = (Q, l) then B else Set.univ) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_inter_iff]
    constructor
    · rintro ⟨hA, hB⟩ P' k'
      constructor
      · split_ifs with h1
        · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; exact hA
        · trivial
      · split_ifs with h1
        · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; exact hB
        · trivial
    · intro hc
      exact ⟨by simpa using (hc P k).1, by simpa using (hc Q l).2⟩
  rw [hset, clocksLaw_real_pi]
  rw [← Fintype.prod_prod_type (f := fun i : Fin 3 × Fin 3 =>
    (expMeasure (coalescenceRate ((i.2 : ℕ) + 2))).real
      ((if i = (P, k) then A else Set.univ) ∩ (if i = (Q, l) then B else Set.univ)))]
  have hpt : ∀ i : Fin 3 × Fin 3,
      (expMeasure (coalescenceRate ((i.2 : ℕ) + 2))).real
        ((if i = (P, k) then A else Set.univ) ∩ (if i = (Q, l) then B else Set.univ)) =
      (if i = (P, k) then (expMeasure (coalescenceRate ((k : ℕ) + 2))).real A else 1) *
        (if i = (Q, l) then (expMeasure (coalescenceRate ((l : ℕ) + 2))).real B else 1) := by
    intro i
    by_cases h1 : i = (P, k)
    · subst h1
      simp [h]
    · by_cases h2 : i = (Q, l)
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp_rw [hpt]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp



theorem measurableSet_clocks_two (P k Q l : Fin 3) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : MeasurableSet {c : Fin 3 → Fin 3 → ℝ | c P k ∈ A ∧ c Q l ∈ B} :=
  (hA.preimage (by fun_prop : Measurable fun c : Fin 3 → Fin 3 → ℝ => c P k)).inter
    (hB.preimage (by fun_prop : Measurable fun c : Fin 3 → Fin 3 → ℝ => c Q l))

/-- **Equation (10)** (`eq:10`), the waiting times: under `sourcesLaw`, the waiting time of a
population while `k + 2` lineages are in it is exponential with rate `C(k + 2, 2)`. -/
theorem sourcesLaw_clock (P k : Fin 3) :
    sourcesLaw.map (fun ω => ω.clock P k) = expMeasure (coalescenceRate ((k : ℕ) + 2)) := by
  have h : (fun ω : Sources => ω.clock P k) =
      (fun x : Fin 3 → ℝ => x k) ∘ (fun y : Fin 3 → Fin 3 → ℝ => y P) ∘ Prod.fst := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) measurable_fst, sourcesLaw_eq_prod, Measure.map_fst_prod,
    measure_univ, one_smul, clocksLaw, (measurePreserving_eval _ P).map_eq,
    (measurePreserving_eval _ k).map_eq]

/-- **Equation (10)** (`eq:10`), the coalescing pair among three lineages is uniform. -/
theorem sourcesLaw_pick3 (P : Fin 3) :
    sourcesLaw.map (fun ω => ω.pick3 P) = uniformOn (Set.univ : Set (Fin 3)) := by
  have h : (fun ω : Sources => ω.pick3 P) =
      (fun x : Fin 3 → Fin 3 => x P) ∘ Prod.fst ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map measurable_fst measurable_snd, sourcesLaw_eq_prod, Measure.map_snd_prod,
    measure_univ, one_smul, picksLaw, Measure.map_fst_prod, measure_univ, one_smul,
    (measurePreserving_eval _ P).map_eq]

/-- **Equation (10)** (`eq:10`), the coalescing pair among four lineages is uniform. -/
theorem sourcesLaw_pick4 (P : Fin 3) :
    sourcesLaw.map (fun ω => ω.pick4 P) = uniformOn (Set.univ : Set (Fin 6)) := by
  have h : (fun ω : Sources => ω.pick4 P) =
      (fun x : Fin 3 → Fin 6 => x P) ∘ Prod.snd ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map measurable_snd measurable_snd, sourcesLaw_eq_prod, Measure.map_snd_prod,
    measure_univ, one_smul, picksLaw, Measure.map_snd_prod, measure_univ, one_smul,
    (measurePreserving_eval _ P).map_eq]

/-- **Equation (10)** (`eq:10`), independence: the waiting times are independent of one another
and of the choices of the coalescing pairs. -/
theorem indepFun_clocks_picks :
    iIndepFun (fun (Pk : Fin 3 × Fin 3) (ω : Sources) => ω.clock Pk.1 Pk.2) sourcesLaw ∧
      IndepFun (fun ω : Sources => ω.1) (fun ω : Sources => ω.2) sourcesLaw := by
  refine ⟨?_, indepFun_prod measurable_id measurable_id⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => by fun_prop)]
  simp only [sourcesLaw_clock]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.2 fun Pk => measurable_clock Pk.1 Pk.2)
    (MeasurableSet.univ_pi hs)]
  have hpre : ((fun ω : Sources => fun Pk : Fin 3 × Fin 3 => ω.clock Pk.1 Pk.2) ⁻¹'
      Set.univ.pi s) = (Set.univ.pi fun P => Set.univ.pi fun k => s (P, k)) ×ˢ Set.univ := by
    ext ω
    simp [Sources.clock, Prod.forall]
  rw [hpre, sourcesLaw_eq_prod, Measure.prod_prod, measure_univ, mul_one, clocksLaw_pi,
    Fintype.prod_prod_type]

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

/-! ### The rooted topology of the gene tree -/

/-- The choice of the pair that coalesces among `n` lineages: `p3` among three lineages, `p4`
among four (`Sources.pick`). -/
def pickOf (p3 : Fin 3) (p4 : Fin 6) (n : ℕ) : ℕ :=
  if n = 3 then (p3 : ℕ) else if n = 4 then (p4 : ℕ) else 0

theorem pick_eq_pickOf (ω : Sources) (P : Fin 3) : ω.pick P = pickOf (ω.pick3 P) (ω.pick4 P) :=
  rfl

theorem wait_two (ω : Sources) (P : Fin 3) : ω.wait P 2 = ω.1 P 0 := rfl

theorem wait_three (ω : Sources) (P : Fin 3) : ω.wait P 3 = ω.1 P 1 := rfl

/-- The rooted topology of the gene tree on the caterpillar, for `m0` coalescences in `p–q`, `m1`
in `q–r`, the choice `p31` of a pair in `q–r` among three lineages, and the choices `p32`, `p42`
above the root among three and four lineages. -/
def catTopology (m0 : Fin 2) (m1 : Fin 3) (p31 p32 : Fin 3) (p42 : Fin 6) : GeneTree (Fin 4) :=
  let l := runMerges (pickOf p31 0) m1 (runMerges (fun _ => 0) m0 [.leaf 0, .leaf 1] ++ [.leaf 2]) ++
    [.leaf 3]
  (runMerges (pickOf p32 p42) (l.length - 1) l).headD (.leaf 0)

/-- The rooted topology of the gene tree on the balanced tree, for `m0` coalescences in `p–r`,
`m1` in `q–r`, and the choices `p32`, `p42` above the root among three and four lineages. -/
def balTopology (m0 m1 : Fin 2) (p32 : Fin 3) (p42 : Fin 6) : GeneTree (Fin 4) :=
  let l := runMerges (fun _ => 0) m0 [.leaf 0, .leaf 1] ++ runMerges (fun _ => 0) m1 [.leaf 2, .leaf 3]
  (runMerges (pickOf p32 p42) (l.length - 1) l).headD (.leaf 0)

/-- The number of coalescences of the two lineages entering a population of length `x` (`p–q` of
the caterpillar, `p–r` or `q–r` of the balanced tree), whose waiting time is `w`. -/
def mergesTwo (x w : ℝ) : Fin 2 := if w < x then 1 else 0

/-- The number of coalescences in `q–r` (of length `y₀`) of the caterpillar, for the waiting times
`c` and the length `f` of `p–q`. -/
def catMerges1 (f y₀ : ℝ) (c : Fin 3 → Fin 3 → ℝ) : Fin 3 :=
  if c 0 0 < f then (if c 1 0 < y₀ then 1 else 0)
  else if c 1 1 < y₀ then (if c 1 1 + c 1 0 < y₀ then 2 else 1) else 0

theorem val_mergesTwo (x w : ℝ) : ((mergesTwo x w : Fin 2) : ℕ) = if w < x then 1 else 0 := by
  unfold mergesTwo
  split_ifs <;> rfl

theorem headD_tree (l : List (TimedTree (Fin 4))) (d : TimedTree (Fin 4)) :
    (l.headD d).tree = (l.map TimedTree.tree).headD d.tree := by
  cases l <;> rfl

theorem coe_add_lt_coe_add_iff (t a b : ℝ) :
    ((t + a : ℝ) : WithTop ℝ) < ((t + b : ℝ) : WithTop ℝ) ↔ a < b := by
  rw [WithTop.coe_lt_coe]
  exact add_lt_add_iff_left t

/-- Two lineages entering a population at `t`, of top `top`: the trees of the lineages leaving
it. -/
theorem map_tree_coalescePopulation_two (wait : ℕ → ℝ) {pick : ℕ → ℕ}
    (hpick : ∀ n ≤ 2, pick n = 0) (t top : ℝ) (u v : TimedTree (Fin 4)) :
    (coalescePopulation wait pick (top : WithTop ℝ) t [u, v]).map TimedTree.tree =
      runMerges (fun _ => 0) (mergesTwo (top - t) (wait 2) : ℕ) [u.tree, v.tree] := by
  rw [coalescePopulation, map_tree_coalesceIn]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, List.map_cons,
    List.map_nil]
  rw [numMerges_two, val_mergesTwo]
  have hc : ((t + wait 2 : ℝ) : WithTop ℝ) < (top : WithTop ℝ) ↔ wait 2 < top - t := by
    rw [WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith
  simp only [hc]
  exact runMerges_congr _ fun n hn => hpick n (by simpa using hn)

theorem pick_le_two (ω : Sources) (P : Fin 3) : ∀ n ≤ 2, ω.pick P n = 0 := by
  intro n hn
  simp only [pick_eq_pickOf, pickOf]
  split_ifs <;> omega

/-- The rooted topology of the gene tree on the caterpillar. -/
theorem geneTree_caterpillar_tree (f y₀ la lb lc ld : ℝ) (ω : Sources) :
    (geneTree (caterpillar f y₀ la lb lc ld) ω).tree =
      catTopology (mergesTwo f (ω.1 0 0)) (catMerges1 f y₀ ω.1) (ω.pick3 1) (ω.pick3 2)
        (ω.pick4 2) := by
  simp only [geneTree]
  set pq := coalescePopulation (ω.wait 0) (ω.pick 0) (f : WithTop ℝ) 0
    [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] with hpq_def
  have hpq : pq.map TimedTree.tree =
      runMerges (fun _ => 0) (mergesTwo f (ω.1 0 0) : ℕ) [.leaf 0, .leaf 1] := by
    have := map_tree_coalescePopulation_two (ω.wait 0) (pick_le_two ω 0) 0 f
      (.leaf 0 (-la)) (.leaf 1 (-lb))
    rwa [sub_zero, wait_two] at this
  have hlen : pq.length = 2 - (mergesTwo f (ω.1 0 0) : ℕ) := by
    rw [← List.length_map (f := TimedTree.tree), hpq, length_runMerges _ (by simp; omega)]
    rfl
  set qr := coalescePopulation (ω.wait 1) (ω.pick 1) ((f + y₀ : ℝ) : WithTop ℝ) f
    (pq ++ [.leaf 2 (f - lc)]) with hqr_def
  have hqr : qr.map TimedTree.tree = runMerges (pickOf (ω.pick3 1) 0) (catMerges1 f y₀ ω.1 : ℕ)
      (pq.map TimedTree.tree ++ [.leaf 2]) := by
    rw [hqr_def, coalescePopulation, map_tree_coalesceIn, List.map_append]
    have hn : numMerges (ω.wait 1) ((f + y₀ : ℝ) : WithTop ℝ)
        (pq ++ [TimedTree.leaf 2 (f - lc)]).length f (pq ++ [TimedTree.leaf 2 (f - lc)]).length =
        (catMerges1 f y₀ ω.1 : ℕ) := by
      rw [List.length_append, hlen, List.length_singleton]
      unfold mergesTwo catMerges1
      by_cases h0 : ω.1 0 0 < f
      · simp only [h0, ite_true]
        rw [show 2 - ((1 : Fin 2) : ℕ) + 1 = 2 from rfl, numMerges_two]
        simp only [coe_add_lt_coe_add_iff, wait_two]
        split_ifs <;> rfl
      · simp only [h0, ite_false]
        rw [show 2 - ((0 : Fin 2) : ℕ) + 1 = 3 from rfl, numMerges_three]
        simp only [add_assoc, coe_add_lt_coe_add_iff, wait_two, wait_three]
        split_ifs <;> rfl
    rw [hn]
    refine runMerges_congr _ fun n hn' => ?_
    have h3 : n ≤ 3 := by
      simp only [List.length_append, List.length_map, hlen, List.length_singleton] at hn'
      omega
    simp only [pick_eq_pickOf, pickOf]
    split_ifs <;> first | rfl | omega
  have hl : (qr ++ [TimedTree.leaf 3 (f + y₀ - ld)]).length =
      (qr.map TimedTree.tree ++ [GeneTree.leaf 3]).length := by simp
  rw [headD_tree, coalescePopulation, map_tree_coalesceIn, numMerges_top _ _ _ (Nat.sub_le _ _),
    List.map_append, hl, hqr, hpq]
  rfl

/-- The rooted topology of the gene tree on the balanced tree. -/
theorem geneTree_balanced_tree (x₀ y₀ la lb lc ld : ℝ) (ω : Sources) :
    (geneTree (balanced x₀ y₀ la lb lc ld) ω).tree =
      balTopology (mergesTwo x₀ (ω.1 0 0)) (mergesTwo y₀ (ω.1 1 0)) (ω.pick3 2) (ω.pick4 2) := by
  simp only [geneTree]
  have hpr := map_tree_coalescePopulation_two (ω.wait 0) (pick_le_two ω 0) 0 x₀
      (.leaf 0 (-la)) (.leaf 1 (-lb))
  rw [sub_zero, wait_two] at hpr
  have hqr := map_tree_coalescePopulation_two (ω.wait 1) (pick_le_two ω 1) (x₀ - y₀) x₀
      (.leaf 2 (x₀ - y₀ - lc)) (.leaf 3 (x₀ - y₀ - ld))
  rw [sub_sub_cancel, wait_two] at hqr
  rw [headD_tree, coalescePopulation, map_tree_coalesceIn, numMerges_top _ _ _ (Nat.sub_le _ _),
    ← List.length_map (f := TimedTree.tree), List.map_append, hpr, hqr]
  rfl

/-- The gene tree `T` displays the quartet tree `s`: `GeneTreeData.Displays` on the tree alone. -/
def TreeDisplays (T : GeneTree (Fin 4)) (s : QuartetTree (Fin 4)) : Prop :=
  s.taxa ⊆ T.leafSet ∧ ∃ C ∈ T.clusters, C ∩ s.taxa ∈ s.val

instance (T : GeneTree (Fin 4)) (s : QuartetTree (Fin 4)) : Decidable (TreeDisplays T s) := by
  unfold TreeDisplays
  infer_instance

theorem displays_toGeneTreeData_iff (T : TimedTree (Fin 4)) (s : QuartetTree (Fin 4)) :
    T.toGeneTreeData.Displays s ↔ TreeDisplays T.tree s := Iff.rfl

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 10000 in
/-- The quartet tree displayed by the gene tree on the caterpillar. -/
theorem catTopology_displays :
    ∀ (m0 : Fin 2) (m1 p31 p32 : Fin 3) (p42 : Fin 6),
      (TreeDisplays (catTopology m0 m1 p31 p32 p42) quartetABCD ↔
        m0 = 1 ∨ (1 ≤ m1 ∧ p31 = 0) ∨ (m1 = 0 ∧ (p42 = 0 ∨ p42 = 5))) ∧
      (TreeDisplays (catTopology m0 m1 p31 p32 p42) quartetACBD ↔
        m0 = 0 ∧ ((1 ≤ m1 ∧ p31 = 1) ∨ (m1 = 0 ∧ (p42 = 1 ∨ p42 = 4)))) ∧
      (TreeDisplays (catTopology m0 m1 p31 p32 p42) quartetADBC ↔
        m0 = 0 ∧ ((1 ≤ m1 ∧ p31 = 2) ∨ (m1 = 0 ∧ (p42 = 2 ∨ p42 = 3)))) := by
  decide

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 10000 in
/-- The quartet tree displayed by the gene tree on the balanced tree. -/
theorem balTopology_displays :
    ∀ (m0 m1 : Fin 2) (p32 : Fin 3) (p42 : Fin 6),
      (TreeDisplays (balTopology m0 m1 p32 p42) quartetABCD ↔
        m0 = 1 ∨ m1 = 1 ∨ p42 = 0 ∨ p42 = 5) ∧
      (TreeDisplays (balTopology m0 m1 p32 p42) quartetACBD ↔
        m0 = 0 ∧ m1 = 0 ∧ (p42 = 1 ∨ p42 = 4)) ∧
      (TreeDisplays (balTopology m0 m1 p32 p42) quartetADBC ↔
        m0 = 0 ∧ m1 = 0 ∧ (p42 = 2 ∨ p42 = 3)) := by
  decide

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 10000 in
/-- The gene tree on the caterpillar has the leaves `a, b, c, d`, each once. -/
theorem catTopology_leaves :
    ∀ (m0 : Fin 2) (m1 p31 p32 : Fin 3) (p42 : Fin 6),
      (catTopology m0 m1 p31 p32 p42).leafSet = univ ∧
        (catTopology m0 m1 p31 p32 p42).leaves.Nodup := by
  decide

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 10000 in
/-- The gene tree on the balanced tree has the leaves `a, b, c, d`, each once. -/
theorem balTopology_leaves :
    ∀ (m0 m1 : Fin 2) (p32 : Fin 3) (p42 : Fin 6),
      (balTopology m0 m1 p32 p42).leafSet = univ ∧ (balTopology m0 m1 p32 p42).leaves.Nodup := by
  decide

theorem mergesTwo_eq_iff (x w : ℝ) (a : Fin 2) :
    mergesTwo x w = a ↔ w ∈ (if a = 1 then Set.Iio x else Set.Ici x) := by
  unfold mergesTwo
  fin_cases a <;> by_cases h : w < x <;> simp [h]; linarith

/-- The coarse information on the waiting times that decides the unrooted topology on the
caterpillar: whether `a` and `b` coalesce in `p–q`, and whether three lineages entering `q–r`
coalesce there. -/
def catClocks (f y₀ : ℝ) (c : Fin 3 → Fin 3 → ℝ) : Fin 2 × Bool :=
  (mergesTwo f (c 0 0), decide (c 1 1 < y₀))

theorem catClocks_fiber (f y₀ : ℝ) (x : Fin 2 × Bool) :
    catClocks f y₀ ⁻¹' {x} = {c | c 0 0 ∈ (if x.1 = 1 then Set.Iio f else Set.Ici f) ∧
      c 1 1 ∈ (if x.2 then Set.Iio y₀ else Set.Ici y₀)} := by
  ext c
  obtain ⟨a, b⟩ := x
  simp only [catClocks, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, mergesTwo_eq_iff,
    Set.mem_ofPred_eq]
  cases b <;> simp

theorem measurable_catClocks (f y₀ : ℝ) : Measurable (catClocks f y₀) := by
  refine measurable_to_countable' fun x => ?_
  rw [catClocks_fiber]
  exact measurableSet_clocks_two _ _ _ _ (by split_ifs <;> measurability)
    (by split_ifs <;> measurability)

/-- The coarse information on the waiting times that decides the unrooted topology on the
balanced tree: whether `a` and `b` coalesce in `p–r`, and whether `c` and `d` coalesce in
`q–r`. -/
def balClocks (x₀ y₀ : ℝ) (c : Fin 3 → Fin 3 → ℝ) : Fin 2 × Fin 2 :=
  (mergesTwo x₀ (c 0 0), mergesTwo y₀ (c 1 0))

theorem balClocks_fiber (x₀ y₀ : ℝ) (x : Fin 2 × Fin 2) :
    balClocks x₀ y₀ ⁻¹' {x} = {c | c 0 0 ∈ (if x.1 = 1 then Set.Iio x₀ else Set.Ici x₀) ∧
      c 1 0 ∈ (if x.2 = 1 then Set.Iio y₀ else Set.Ici y₀)} := by
  ext c
  obtain ⟨a, b⟩ := x
  simp only [balClocks, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, mergesTwo_eq_iff,
    Set.mem_ofPred_eq]

theorem measurable_balClocks (x₀ y₀ : ℝ) : Measurable (balClocks x₀ y₀) := by
  refine measurable_to_countable' fun x => ?_
  rw [balClocks_fiber]
  exact measurableSet_clocks_two _ _ _ _ (by split_ifs <;> measurability)
    (by split_ifs <;> measurability)

/-- On the caterpillar, an event decided by `catClocks` and the choices of pairs, with `n a`
choices of pairs for the value `a` of `catClocks`. -/
theorem prob_cat_event {f y₀ : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y₀)
    (Φ : Fin 2 × Bool → Fin 3 × Fin 3 × Fin 6 → Prop) [∀ a b, Decidable (Φ a b)]
    {E : Set Sources} (hE : E = {p | Φ (catClocks f y₀ p.1) (readPicks p.2)})
    (n₁₁ n₁₀ n₀₁ n₀₀ : ℕ) (h₁₁ : (Finset.univ.filter (Φ (1, true))).card = n₁₁)
    (h₁₀ : (Finset.univ.filter (Φ (1, false))).card = n₁₀)
    (h₀₁ : (Finset.univ.filter (Φ (0, true))).card = n₀₁)
    (h₀₀ : (Finset.univ.filter (Φ (0, false))).card = n₀₀) :
    sourcesLaw.real E =
      (n₁₁ * ((1 - Real.exp (-f)) * (1 - Real.exp (-(3 * y₀)))) +
        n₁₀ * ((1 - Real.exp (-f)) * Real.exp (-(3 * y₀))) +
        n₀₁ * (Real.exp (-f) * (1 - Real.exp (-(3 * y₀)))) +
        n₀₀ * (Real.exp (-f) * Real.exp (-(3 * y₀)))) / 54 := by
  rw [hE, sourcesLaw_eq_prod, Measure.prod_real_setOf_finite clocksLaw picksLaw
    (measurable_catClocks f y₀) measurable_readPicks Φ]
  simp only [picksLaw_real_readPicks, catClocks_fiber,
    clocksLaw_real_two (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (1, 1))]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, h₁₁, h₁₀, h₀₁, h₀₀]
  simp only [Fin.isValue, ite_true, ite_false, zero_ne_one, coalescenceRate_two, zero_add,
    Fin.val_zero, Fin.val_one, Nat.reduceAdd, coalescenceRate_three,
    expMeasure_real_Ici one_pos hf, expMeasure_real_Iio one_pos hf,
    expMeasure_real_Iio (by norm_num : (0 : ℝ) < 3) hy,
    expMeasure_real_Ici (by norm_num : (0 : ℝ) < 3) hy, one_mul, Bool.false_eq_true]
  ring

/-- On the balanced tree, an event decided by `balClocks` and the choices of pairs, with `n a`
choices of pairs for the value `a` of `balClocks`. -/
theorem prob_bal_event {x₀ y₀ : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ y₀)
    (Φ : Fin 2 × Fin 2 → Fin 3 × Fin 3 × Fin 6 → Prop) [∀ a b, Decidable (Φ a b)]
    {E : Set Sources} (hE : E = {p | Φ (balClocks x₀ y₀ p.1) (readPicks p.2)})
    (n₁₁ n₁₀ n₀₁ n₀₀ : ℕ) (h₁₁ : (Finset.univ.filter (Φ (1, 1))).card = n₁₁)
    (h₁₀ : (Finset.univ.filter (Φ (1, 0))).card = n₁₀)
    (h₀₁ : (Finset.univ.filter (Φ (0, 1))).card = n₀₁)
    (h₀₀ : (Finset.univ.filter (Φ (0, 0))).card = n₀₀) :
    sourcesLaw.real E =
      (n₁₁ * ((1 - Real.exp (-x₀)) * (1 - Real.exp (-y₀))) +
        n₁₀ * ((1 - Real.exp (-x₀)) * Real.exp (-y₀)) +
        n₀₁ * (Real.exp (-x₀) * (1 - Real.exp (-y₀))) +
        n₀₀ * (Real.exp (-x₀) * Real.exp (-y₀))) / 54 := by
  rw [hE, sourcesLaw_eq_prod, Measure.prod_real_setOf_finite clocksLaw picksLaw
    (measurable_balClocks x₀ y₀) measurable_readPicks Φ]
  simp only [picksLaw_real_readPicks, balClocks_fiber,
    clocksLaw_real_two (by decide : ((0 : Fin 3), (0 : Fin 3)) ≠ (1, 0))]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, h₁₁, h₁₀, h₀₁, h₀₀]
  simp only [Fin.isValue, ite_true, ite_false, zero_ne_one, coalescenceRate_two, zero_add,
    Fin.val_zero, expMeasure_real_Ici one_pos hx, expMeasure_real_Iio one_pos hx,
    expMeasure_real_Iio one_pos hy, expMeasure_real_Ici one_pos hy, one_mul]
  ring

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
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    obtain ⟨hf, hy, -⟩ := hS
    rw [prob_cat_event hf hy (fun a b => a.1 = 1 ∨ (a.2 = true ∧ b.1 = 0) ∨
      (a.2 = false ∧ (b.2.2 = 0 ∨ b.2.2 = 5))) ?_ 54 54 18 18 (by decide) (by decide)
      (by decide) (by decide)]
    · simp only [QuartetSpeciesTree.f]
      push_cast
      ring
    · ext ω
      simp only [Set.mem_ofPred_eq, displays_toGeneTreeData_iff, geneTree_caterpillar_tree]
      rw [(catTopology_displays _ _ _ _ _).1]
      simp only [catClocks, readPicks, mergesTwo, catMerges1, Sources.pick3, Sources.pick4]
      by_cases h0 : ω.1 0 0 < f <;> by_cases h1 : ω.1 1 1 < y₀ <;>
        simp only [h0, h1, ite_true, ite_false] <;> (try split_ifs) <;> simp
  | balanced x₀ y₀ la lb lc ld =>
    obtain ⟨hx, hy, -⟩ := hS
    rw [prob_bal_event hx hy (fun a b => a.1 = 1 ∨ a.2 = 1 ∨ b.2.2 = 0 ∨ b.2.2 = 5) ?_ 54 54 54 18
      (by decide) (by decide) (by decide) (by decide)]
    · simp only [QuartetSpeciesTree.f, neg_add, Real.exp_add]
      push_cast
      ring
    · ext ω
      simp only [Set.mem_ofPred_eq, displays_toGeneTreeData_iff, geneTree_balanced_tree]
      rw [(balTopology_displays _ _ _ _).1]
      rfl

/-- **The other quartet trees** (`msc-quartet`, Degnan 2013): the true gene tree displays `ac|bd`
with probability `(1/3) e^{-f} = (1 - θ)/3`. -/
theorem prob_displays_acbd (S : QuartetSpeciesTree) (hS : S.IsValid) :
    sourcesLaw.real {ω | (S.geneTree ω).toGeneTreeData.Displays quartetACBD} =
      1 / 3 * Real.exp (-S.f) := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    obtain ⟨hf, hy, -⟩ := hS
    rw [prob_cat_event hf hy (fun a b => a.1 = 0 ∧ ((a.2 = true ∧ b.1 = 1) ∨
      (a.2 = false ∧ (b.2.2 = 1 ∨ b.2.2 = 4)))) ?_ 0 0 18 18 (by decide) (by decide) (by decide) (by decide)]
    · simp only [QuartetSpeciesTree.f]
      push_cast
      ring
    · ext ω
      simp only [Set.mem_ofPred_eq, displays_toGeneTreeData_iff, geneTree_caterpillar_tree]
      rw [(catTopology_displays _ _ _ _ _).2.1]
      simp only [catClocks, readPicks, mergesTwo, catMerges1, Sources.pick3, Sources.pick4]
      by_cases h0 : ω.1 0 0 < f <;> by_cases h1 : ω.1 1 1 < y₀ <;>
        simp only [h0, h1, ite_true, ite_false] <;> (try split_ifs) <;> simp
  | balanced x₀ y₀ la lb lc ld =>
    obtain ⟨hx, hy, -⟩ := hS
    rw [prob_bal_event hx hy (fun a b => a.1 = 0 ∧ a.2 = 0 ∧ (b.2.2 = 1 ∨ b.2.2 = 4)) ?_ 0 0 0 18
      (by decide) (by decide) (by decide) (by decide)]
    · simp only [QuartetSpeciesTree.f, neg_add, Real.exp_add]
      push_cast
      ring
    · ext ω
      simp only [Set.mem_ofPred_eq, displays_toGeneTreeData_iff, geneTree_balanced_tree]
      rw [(balTopology_displays _ _ _ _).2.1]
      rfl

/-- **The other quartet trees** (`msc-quartet`, Degnan 2013): the true gene tree displays `ad|bc`
with probability `(1/3) e^{-f} = (1 - θ)/3`. -/
theorem prob_displays_adbc (S : QuartetSpeciesTree) (hS : S.IsValid) :
    sourcesLaw.real {ω | (S.geneTree ω).toGeneTreeData.Displays quartetADBC} =
      1 / 3 * Real.exp (-S.f) := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    obtain ⟨hf, hy, -⟩ := hS
    rw [prob_cat_event hf hy (fun a b => a.1 = 0 ∧ ((a.2 = true ∧ b.1 = 2) ∨
      (a.2 = false ∧ (b.2.2 = 2 ∨ b.2.2 = 3)))) ?_ 0 0 18 18 (by decide) (by decide) (by decide) (by decide)]
    · simp only [QuartetSpeciesTree.f]
      push_cast
      ring
    · ext ω
      simp only [Set.mem_ofPred_eq, displays_toGeneTreeData_iff, geneTree_caterpillar_tree]
      rw [(catTopology_displays _ _ _ _ _).2.2]
      simp only [catClocks, readPicks, mergesTwo, catMerges1, Sources.pick3, Sources.pick4]
      by_cases h0 : ω.1 0 0 < f <;> by_cases h1 : ω.1 1 1 < y₀ <;>
        simp only [h0, h1, ite_true, ite_false] <;> (try split_ifs) <;> simp
  | balanced x₀ y₀ la lb lc ld =>
    obtain ⟨hx, hy, -⟩ := hS
    rw [prob_bal_event hx hy (fun a b => a.1 = 0 ∧ a.2 = 0 ∧ (b.2.2 = 2 ∨ b.2.2 = 3)) ?_ 0 0 0 18
      (by decide) (by decide) (by decide) (by decide)]
    · simp only [QuartetSpeciesTree.f, neg_add, Real.exp_add]
      push_cast
      ring
    · ext ω
      simp only [Set.mem_ofPred_eq, displays_toGeneTreeData_iff, geneTree_balanced_tree]
      rw [(balTopology_displays _ _ _ _).2.2]
      rfl

end QuartetSpeciesTree

end Wastral
