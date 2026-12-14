module

public import Wastral.Length.MSCTimes.Sources
public import Phylogenetics.ForMathlib.Probability.Independence.Pi
public import Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise
public import Wastral.Length.Proposition3.Measurable

/-!
# Kingman's coalescent in one population, read from the sources of that population

The sources of one population that holds at most `N + 1` lineages (`PopSources N`): for each
number `k + 2` of lineages, a waiting time and the index of the coalescing pair, with law
`popLaw N`, the product over `k` of the exponential law of rate `C(k + 2, 2)` and of the uniform
law on the `C(k + 2, 2)` pairs (equation (10)). `popRun top t L s` runs Kingman's coalescent
(`coalescePopulation`) on the lineages `L` entering the population at height `t`, up to its top.

* `popRun_of_two_le`: the first step of the run. The waiting time and the pair read for the
  `i = L.length` lineages present at the start are not read again (`popRun_update`).
* `popLaw_setOf_popRun`: the law of the run, decomposed along its first step: an exponential time
  of rate `C(i, 2)`, then a uniformly chosen pair, independent of the sources read later.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Wastral

/-- The random sources of one population holding at most `N + 1` lineages: for each number
`k + 2` of lineages (`k : Fin N`), a waiting time and the index of the coalescing pair among the
`C(k + 2, 2)` pairs. -/
abbrev PopSources (N : ℕ) : Type := (k : Fin N) → ℝ × Fin (((k : ℕ) + 2).choose 2)

/-- The law of the sources of one population: independent, the waiting time with `k + 2`
lineages exponential with rate `C(k + 2, 2)`, the pair uniform and independent of it. -/
def popLaw (N : ℕ) : Measure (PopSources N) :=
  Measure.pi fun k : Fin N =>
    (expMeasure (coalescenceRate ((k : ℕ) + 2))).prod (uniformOn Set.univ)

/-- The law of the sources of one population is a probability measure. -/
instance (N : ℕ) : IsProbabilityMeasure (popLaw N) := by
  unfold popLaw
  infer_instance

namespace PopSources

variable {N : ℕ}

/-- The waiting time of the population while `n` lineages are in it (`0` when `n < 2`). -/
def wait (s : PopSources N) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n - 2 < N then (s ⟨n - 2, h.2⟩).1 else 0

/-- The index, in `lineagePairs n`, of the pair that coalesces while `n` lineages are in the
population. -/
def pick (s : PopSources N) (n : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ n - 2 < N then ((s ⟨n - 2, h.2⟩).2 : ℕ) else 0

/-- The waiting time with `n` lineages is a measurable function of the sources. -/
theorem measurable_wait (n : ℕ) : Measurable fun s : PopSources N => s.wait n := by
  unfold wait
  split_ifs
  · exact measurable_fst.comp (measurable_pi_apply _)
  · exact measurable_const

/-- The choice of the pair with `n` lineages has measurable fibers. -/
theorem measurableSet_pick (n m : ℕ) : MeasurableSet {s : PopSources N | s.pick n = m} := by
  unfold pick
  split_ifs with h
  · exact measurableSet_preimage_of_countable_fibers
      (N := fun s : PopSources N => (s ⟨n - 2, h.2⟩).2)
      (fun b => measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply _))
        measurable_const) {k | (k : ℕ) = m}
  · exact MeasurableSet.const _

end PopSources

variable {X : Type*} [DecidableEq X] {N : ℕ}

/-- **Kingman's coalescent in one population**, read from its sources `s`: the lineages `L` enter
at height `t` and coalesce until the top `top` of the population. -/
def popRun (top : WithTop ℝ) (t : ℝ) (L : List (TimedTree X)) (s : PopSources N) :
    List (TimedTree X) :=
  coalescePopulation s.wait s.pick top t L

/-- The positions of the pair number `q` among `n` lineages. -/
def pairAt (n q : ℕ) : ℕ × ℕ := (lineagePairs n).getD q (0, 1)

/-- A coalescence of two lineages leaves one lineage less. -/
theorem length_mergeLineages {ls : List (TimedTree X)} {i j : ℕ} (hij : i < j)
    (hj : j < ls.length) (t : ℝ) : (mergeLineages ls i j t).length = ls.length - 1 := by
  rw [← List.length_map (f := TimedTree.tree), map_tree_mergeLineages,
    length_mergeTrees hij (by simpa using hj), List.length_map]

/-- Kingman's coalescent in one population reads the waiting times and the pairs only for at
most as many lineages as enter it. -/
theorem coalesceIn_congr {wait wait' : ℕ → ℝ} {pick pick' : ℕ → ℕ} (top : WithTop ℝ) :
    ∀ (steps : ℕ) (t : ℝ) (ls : List (TimedTree X)),
      (∀ n, 2 ≤ n → n ≤ ls.length → wait n = wait' n ∧ pick n = pick' n) →
      coalesceIn wait pick top steps t ls = coalesceIn wait' pick' top steps t ls
  | 0, _, _, _ => rfl
  | s + 1, t, ls, h => by
    rw [coalesceIn, coalesceIn]
    by_cases h2 : 2 ≤ ls.length
    · obtain ⟨hw, hp⟩ := h ls.length h2 le_rfl
      rw [hw, hp]
      split_ifs with hc
      · have hpr : ((lineagePairs ls.length).getD (pick' ls.length) (0, 1)).1 <
            ((lineagePairs ls.length).getD (pick' ls.length) (0, 1)).2 ∧
            ((lineagePairs ls.length).getD (pick' ls.length) (0, 1)).2 < ls.length :=
          pairOf_lt pick' h2
        refine coalesceIn_congr top s _ _ fun n hn hn' => h n hn ?_
        rw [length_mergeLineages hpr.1 hpr.2] at hn'
        omega
      · rfl
    · simp [h2]

/-- With at most one lineage, nothing happens in the population. -/
theorem popRun_of_length_le_one (top : WithTop ℝ) (t : ℝ) {L : List (TimedTree X)}
    (hL : L.length ≤ 1) (s : PopSources N) : popRun top t L s = L := by
  unfold popRun coalescePopulation
  rcases h : L.length with _ | m
  · rfl
  · rw [coalesceIn]
    split_ifs with h'
    · omega
    · rfl

/-- **The first step of Kingman's coalescent in one population**: with `i ≥ 2` lineages, the next
coalescence comes after the waiting time read for `i` lineages; if it comes before the top, the
pair read for `i` lineages coalesces and the run goes on from there. -/
theorem popRun_of_two_le (top : WithTop ℝ) (t : ℝ) {L : List (TimedTree X)}
    (hL : 2 ≤ L.length) (s : PopSources N) :
    popRun top t L s =
      if ((t + s.wait L.length : ℝ) : WithTop ℝ) < top then
        popRun top (t + s.wait L.length) (mergeLineages L (pairAt L.length (s.pick L.length)).1
          (pairAt L.length (s.pick L.length)).2 (t + s.wait L.length)) s
      else L := by
  obtain ⟨m, hm⟩ : ∃ m, L.length = m + 1 := ⟨L.length - 1, by omega⟩
  have hpr : (pairAt L.length (s.pick L.length)).1 < (pairAt L.length (s.pick L.length)).2 ∧
      (pairAt L.length (s.pick L.length)).2 < L.length := pairOf_lt s.pick hL
  unfold popRun coalescePopulation
  rw [length_mergeLineages hpr.1 hpr.2]
  conv_lhs => rw [hm, coalesceIn]
  rw [if_congr (and_iff_right hL) rfl rfl, hm, Nat.add_sub_cancel]
  rfl

/-- The run does not read the sources for more lineages than enter the population. -/
theorem popRun_update (top : WithTop ℝ) (t : ℝ) {L : List (TimedTree X)} (s : PopSources N)
    (k : Fin N) (d : ℝ × Fin (((k : ℕ) + 2).choose 2)) (hk : L.length < (k : ℕ) + 2) :
    popRun top t L (Function.update s k d) = popRun top t L s := by
  unfold popRun coalescePopulation
  refine coalesceIn_congr top _ _ _ fun n hn hnL => ?_
  have hne : ∀ h : n - 2 < N, (⟨n - 2, h⟩ : Fin N) ≠ k := by
    intro h hk'
    rw [← hk'] at hk
    simp only at hk
    omega
  constructor
  · unfold PopSources.wait
    split_ifs with h
    · rw [Function.update_of_ne (hne h.2)]
    · rfl
  · unfold PopSources.pick
    split_ifs with h
    · rw [Function.update_of_ne (hne h.2)]
    · rfl

/-- The lower integral against the uniform law on `Fin n` is the average. -/
theorem lintegral_uniformOn_fin {n : ℕ} [NeZero n] (f : Fin n → ℝ≥0∞) :
    ∫⁻ q, f q ∂uniformOn (Set.univ : Set (Fin n)) = (∑ q, f q) / (n : ℝ≥0∞) := by
  rw [lintegral_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.div_eq_inv_mul, mul_one,
    mul_comm]

/-- **The law of Kingman's coalescent in one population, along its first step**: with
`i = L.length ≥ 2` lineages at the start, the probability that `Φ` of the run lies in `B` is the
integral, against the exponential law of rate `C(i, 2)` of the first waiting time `w`, of the
average over the `C(i, 2)` pairs of the probability for the run that starts at `t + w` from the
lineages after that pair coalesces (if `t + w` is below the top). -/
theorem popLaw_setOf_popRun {β : Type*} [MeasurableSpace β] (top : WithTop ℝ) (t : ℝ)
    {L : List (TimedTree X)} (hL2 : 2 ≤ L.length) (hLN : L.length ≤ N + 1)
    (Φ : List (TimedTree X) → β)
    (hΦ : ∀ q : ℕ, Measurable fun p : ℝ × PopSources N =>
      Φ (popRun top (t + p.1) (mergeLineages L (pairAt L.length q).1 (pairAt L.length q).2
        (t + p.1)) p.2))
    {B : Set β} (hB : MeasurableSet B) :
    popLaw N {s | Φ (popRun top t L s) ∈ B} =
      ∫⁻ w, (∑ q ∈ range (L.length.choose 2),
        if ((t + w : ℝ) : WithTop ℝ) < top then
          popLaw N {s | Φ (popRun top (t + w) (mergeLineages L (pairAt L.length q).1
            (pairAt L.length q).2 (t + w)) s) ∈ B}
        else B.indicator 1 (Φ L)) / (L.length.choose 2 : ℝ≥0∞)
        ∂expMeasure (coalescenceRate L.length) := by
  set i := L.length with hi
  let k : Fin N := ⟨i - 2, by omega⟩
  have hk : (k : ℕ) + 2 = i := by simp only [k]; omega
  let F : ℝ × Fin (((k : ℕ) + 2).choose 2) → PopSources N → β := fun z s =>
    if ((t + z.1 : ℝ) : WithTop ℝ) < top then
      Φ (popRun top (t + z.1) (mergeLineages L (pairAt i z.2).1 (pairAt i z.2).2 (t + z.1)) s)
    else Φ L
  have hset : {s | Φ (popRun top t L s) ∈ B} = {s | F (s k) s ∈ B} := by
    ext s
    have hw : s.wait i = (s k).1 := by
      unfold PopSources.wait
      split_ifs with h
      · rfl
      · exact absurd ⟨hL2, by omega⟩ h
    have hp : s.pick i = ((s k).2 : ℕ) := by
      unfold PopSources.pick
      split_ifs with h
      · rfl
      · exact absurd ⟨hL2, by omega⟩ h
    simp only [Set.mem_ofPred_eq, F]
    rw [popRun_of_two_le top t hL2, ← hi, hw, hp]
    split_ifs <;> rfl
  have hFmeas : Measurable fun p : (ℝ × Fin (((k : ℕ) + 2).choose 2)) × PopSources N =>
      F p.1 p.2 := by
    refine measurable_of_countable_fibers (N := fun p => p.1.2)
      (g := fun (q : Fin (((k : ℕ) + 2).choose 2))
        (p : (ℝ × Fin (((k : ℕ) + 2).choose 2)) × PopSources N) =>
        if ((t + p.1.1 : ℝ) : WithTop ℝ) < top then
        Φ (popRun top (t + p.1.1) (mergeLineages L (pairAt i q).1 (pairAt i q).2 (t + p.1.1))
          p.2) else Φ L)
      (fun b => measurableSet_eq_fun (f := fun p : (ℝ × Fin (((k : ℕ) + 2).choose 2)) ×
        PopSources N => p.1.2) (by fun_prop) measurable_const)
      fun q => ?_
    refine Measurable.ite (measurableSet_coe_lt_top (by fun_prop) top) ?_ measurable_const
    exact (hΦ q).comp (measurable_fst.fst.prodMk measurable_snd)
  have hFW : ∀ z s, F z (Function.update s k (0, 0)) = F z s := by
    intro z s
    simp only [F]
    split_ifs
    · have hpr : (pairAt i z.2).1 < (pairAt i z.2).2 ∧ (pairAt i z.2).2 < L.length :=
        pairOf_lt (fun _ => (z.2 : ℕ)) hL2
      rw [popRun_update _ _ _ k _ (by rw [length_mergeLineages hpr.1 hpr.2]; omega)]
    · rfl
  have key := measure_setOf_eq_lintegral_of_indepFun (μ := popLaw N) (measurable_pi_apply k)
      (measurable_update_left (a := k)) (indepFun_eval_update k (0, 0))
      (Ψ := fun p => F p.1 p.2) hFmeas (fun z s => hFW z s) hB
  dsimp only at key
  rw [hset, key, popLaw, (measurePreserving_eval _ k).map_eq, ← popLaw]
  have hmeas : Measurable fun z : ℝ × Fin (((k : ℕ) + 2).choose 2) =>
      popLaw N {s | F z s ∈ B} :=
    measurable_measure_prodMk_left (hFmeas hB)
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hrate : coalescenceRate ((k : ℕ) + 2) = coalescenceRate i := by rw [hk]
  rw [hrate]
  refine lintegral_congr fun w => ?_
  rw [lintegral_uniformOn_fin]
  let g : ℕ → ℝ≥0∞ := fun q => popLaw N {s | (if ((t + w : ℝ) : WithTop ℝ) < top then
      Φ (popRun top (t + w) (mergeLineages L (pairAt i q).1 (pairAt i q).2 (t + w)) s)
    else Φ L) ∈ B}
  have h1 : ∑ q : Fin (((k : ℕ) + 2).choose 2), popLaw N {s | F (w, q) s ∈ B} =
      ∑ q ∈ range (((k : ℕ) + 2).choose 2), g q :=
    Fin.sum_univ_eq_sum_range g _
  rw [h1, hk]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [g]
  split_ifs with h
  · rfl
  · by_cases hΦL : Φ L ∈ B
    · simp [hΦL]
    · simp [hΦL]

end Wastral
