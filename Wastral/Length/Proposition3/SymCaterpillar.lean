module

public import Wastral.Length.Proposition3.Caterpillar

/-!
# The symmetry of the deep scenarios in the caterpillar, pointwise

On the scenarios where `a` and `b` do not coalesce below `q`, the lineages of `a`, `b` and `c`
are exchangeable above `q`. Exchanging the roles of `b` and `c` in the choices of the coalescing
pairs (`catSwapBC`) maps the gene trees with topology `ab|cd` to those with topology `ac|bd`, with
the same length weights under any rate field (`weight_catSwapBC`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics
open scoped Classical

namespace Wastral

/-- The exchange of the pairs `ab` and `ac` of three lineages `a, b, c`. -/
def swap01 (m : Fin 3) : Fin 3 := if m = 0 then 1 else if m = 1 then 0 else m

/-- The exchange of the pairs `ac` and `bc` of three lineages `a, b, c`. -/
def swap12 (m : Fin 3) : Fin 3 := if m = 1 then 2 else if m = 2 then 1 else m

/-- The exchange of the pairs `ab, ac` and `bd, cd` of four lineages `a, b, c, d`. -/
def swapBC4 (m : Fin 6) : Fin 6 :=
  if m = 0 then 1 else if m = 1 then 0 else if m = 4 then 5 else if m = 5 then 4 else m

/-- The exchange of the pairs `ac, bc` and `ad, bd` of four lineages `a, b, c, d`. -/
def swapAB4 (m : Fin 6) : Fin 6 :=
  if m = 1 then 2 else if m = 2 then 1 else if m = 3 then 4 else if m = 4 then 3 else m

/-- The exchange of the roles of `b` and `c` in the choices of the coalescing pairs of the
caterpillar: in the population `q–r` with three lineages, and in the root population with four
lineages (with the pair chosen next when `a` and `d` coalesced first). -/
def catSwapBC (f y₀ : ℝ) (ω : Sources) : Sources :=
  (ω.1, (fun P => if P = 1 then swap01 (ω.2.1 1)
      else if P = 2 ∧ ¬ ω.clock 0 0 < f ∧ ¬ ω.clock 1 1 < y₀ ∧ ω.2.2 2 = 3 then swap12 (ω.2.1 2)
      else ω.2.1 P),
    fun P => if P = 2 then swapBC4 (ω.2.2 2) else ω.2.2 P)

/-- `catSwapBC` keeps the waiting times. -/
@[simp] theorem catSwapBC_clock (f y₀ : ℝ) (ω : Sources) (P k : Fin 3) :
    (catSwapBC f y₀ ω).clock P k = ω.clock P k := rfl

/-- `catSwapBC` on the pair chosen among three lineages in `q–r`. -/
theorem catSwapBC_pick3_one (f y₀ : ℝ) (ω : Sources) :
    (catSwapBC f y₀ ω).pick3 1 = swap01 (ω.pick3 1) := rfl

/-- `catSwapBC` on the pair chosen among three lineages in the root population. -/
theorem catSwapBC_pick3_two (f y₀ : ℝ) (ω : Sources) :
    (catSwapBC f y₀ ω).pick3 2 = if ¬ ω.clock 0 0 < f ∧ ¬ ω.clock 1 1 < y₀ ∧ ω.pick4 2 = 3 then
      swap12 (ω.pick3 2) else ω.pick3 2 := by
  simp [catSwapBC, Sources.pick3, Sources.pick4]

/-- `catSwapBC` on the pair chosen among four lineages in the root population. -/
theorem catSwapBC_pick4_two (f y₀ : ℝ) (ω : Sources) :
    (catSwapBC f y₀ ω).pick4 2 = swapBC4 (ω.pick4 2) := rfl

namespace QuartetSpeciesTree

open TimedTree in
/-- Computes the gene trees, their length weights and their scenarios in one case of the
construction for the caterpillar, and compares the two sides. -/
macro "cat_weights" hr:ident hy:ident "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try simp only [scenarioIndicator, scenario, ite_scenario_eq_one]
    all_goals simp only [geneTree, Sources.coalescePopulation_pair,
      Sources.coalescePopulation_triple, Sources.coalescePopulation_quad,
      Sources.coalescePopulation_single, WithTop.coe_lt_coe,
      WithTop.coe_lt_top, zero_add, add_assoc, add_lt_add_iff_left, ite_true, ite_false,
      List.cons_append, List.nil_append, List.headD_cons, swap01, swap12, swapBC4, swapAB4,
      merge3_zero, merge3_one, merge3_two, merge4_zero, merge4_one, merge4_two, merge4_three,
      merge4_four, merge4_five, Fin.isValue, Fin.reduceEq, $hs,*]
    all_goals simp only [GeneTreeData.weightLength, GeneTreeData.cherryLength, quartetABCD_val,
      quartetACBD_val, quartetADBC_val]
    all_goals repeat rw [Finset.sum_pair (by decide)]
    all_goals repeat (first | rw [mrcaHeight_leaf] | (rw [mrcaHeight_join] <;>
      (try simp only [tree_join, tree_leaf, GeneTree.leafSet_node, GeneTree.leafSet_leaf]) <;>
      (try simp +decide only [ite_true, ite_false])))
    all_goals repeat (first | rw [pairLength_suGeneTree_join] | rw [pairLength_suGeneTree_leaf])
    all_goals try (simp only [tree_join, tree_leaf, GeneTree.leafSet_node,
      GeneTree.leafSet_leaf]; decide)
    all_goals try (simp only [rootHeight_join, rootHeight_leaf]; linarith)
    all_goals try (exact Finset.insert_nonempty _ _)
    all_goals simp only [tree_join, tree_leaf, GeneTree.leafSet_node, GeneTree.leafSet_leaf,
      rootHeight_join, rootHeight_leaf]
    all_goals try simp +decide only [ite_true, ite_false, zero_add, add_zero]
    all_goals simp only [integral_eq_catPrim $hr, catPrim_leaf_a, catPrim_leaf_b, catPrim_leaf_c,
      catPrim_leaf_d, catPrim_low]
    all_goals repeat rw [catPrim_upper $hy]
    all_goals try decide
    all_goals try linarith
    all_goals try (intro; linarith)
    all_goals try (intro h; exfalso; revert h; decide)
    all_goals simp only [GeneTreeData.delta, GeneTreeData.displays_iff, suGeneTree, tree_join,
      tree_leaf, GeneTree.clusters, GeneTree.leafSet_node, GeneTree.leafSet_leaf]
    all_goals try simp +decide only [ite_true, ite_false, mul_one, mul_zero]
    all_goals try (split_ifs <;> first | (exfalso; linarith) | ring_nf)
    all_goals try ring_nf))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- **The exchange of `b` and `c` in the caterpillar, pointwise**: for nonnegative waiting times
and a rate field integrable along the lineages, the length weight of `ac|bd` after exchanging
`b` and `c` is that of `ab|cd` on the scenarios `δ₂`, `δ₃` (and `0` on `δ₁`). -/
theorem weight_catSwapBC {f y₀ la lb lc ld : ℝ} (hv : (caterpillar f y₀ la lb lc ld).IsValid)
    {r : RateField} (hr : CatIntegrable f y₀ la lb lc ld r) (ω : Sources)
    (hc : ∀ P k, 0 ≤ ω.clock P k) :
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapBC f y₀ ω))).weightLength quartetACBD =
    (1 - (caterpillar f y₀ la lb lc ld).scenarioIndicator 1 ω) *
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      ω)).weightLength quartetABCD := by
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c11 := hc 1 1; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm1 : ω.pick3 1 = m1
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ1 : (catSwapBC f y₀ ω).pick3 1 = swap01 m1 := by rw [catSwapBC_pick3_one, hm1]
  have hτ2 := catSwapBC_pick3_two f y₀ ω
  have hτ4 : (catSwapBC f y₀ ω).pick4 2 = swapBC4 m4 := by rw [catSwapBC_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  by_cases h0 : ω.clock 0 0 < f
  · simp only [h0, not_true_eq_false, false_and, ite_false] at hτ2
    by_cases hq : ω.clock 1 0 < y₀
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals cat_weights hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, hq]
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals cat_weights hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, hq]
  · simp only [h0, not_false_eq_true, true_and] at hτ2
    by_cases h1 : ω.clock 1 1 < y₀
    · simp only [h1, not_true_eq_false, false_and, ite_false] at hτ2
      by_cases h2 : ω.clock 1 1 + ω.clock 1 0 < y₀
      · rcases fin3_cases m1 with rfl | rfl | rfl
        all_goals cat_weights hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2]
      · rcases fin3_cases m1 with rfl | rfl | rfl <;> rcases fin3_cases m2 with rfl | rfl | rfl
        all_goals cat_weights hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2]
    · simp only [h1, not_false_eq_true, true_and] at hτ2
      rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
      all_goals cat_weights hr hy [catSwapBC_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1]

end QuartetSpeciesTree

end Wastral

namespace Wastral

/-- `swap01` is an involution. -/
theorem swap01_involutive : Function.Involutive swap01 := by intro m; fin_cases m <;> rfl
/-- `swap12` is an involution. -/
theorem swap12_involutive : Function.Involutive swap12 := by intro m; fin_cases m <;> rfl
/-- `swapBC4` is an involution. -/
theorem swapBC4_involutive : Function.Involutive swapBC4 := by intro m; fin_cases m <;> rfl
/-- `swapAB4` is an involution. -/
theorem swapAB4_involutive : Function.Involutive swapAB4 := by intro m; fin_cases m <;> rfl
/-- `swapBC4` maps only the pair `3` to `3`. -/
theorem swapBC4_eq_three (m : Fin 6) : swapBC4 m = 3 ↔ m = 3 := by
  fin_cases m <;> simp [swapBC4]
/-- `swapAB4` maps only the pair `5` to `5`. -/
theorem swapAB4_eq_five (m : Fin 6) : swapAB4 m = 5 ↔ m = 5 := by
  fin_cases m <;> simp [swapAB4]

/-- `catSwapBC` is an involution. -/
theorem catSwapBC_involutive (f y₀ : ℝ) : Function.Involutive (catSwapBC f y₀) := by
  intro ω
  obtain ⟨c, p3, p4⟩ := ω
  simp only [catSwapBC, Sources.clock, Prod.mk.injEq, true_and]
  refine ⟨funext fun P => ?_, funext fun P => ?_⟩
  · by_cases h1 : P = 1
    · subst h1; simp [swap01_involutive _]
    · by_cases h2 : P = 2
      · subst h2
        simp only [h1, ite_false, true_and, swapBC4_eq_three, ite_true]
        split_ifs with h <;> simp_all [swap12_involutive _]
      · simp [h1, h2]
  · by_cases h2 : P = 2
    · subst h2; simp [swapBC4_involutive _]
    · simp [h2]

/-- A map of the sources whose choices of pairs depend on finitely many comparisons of the
waiting times and on the choices is measurable. -/
theorem measurable_sources_of_decide {g : Bool × Bool → (Fin 3 → Fin 3) × (Fin 3 → Fin 6) →
    (Fin 3 → Fin 3) × (Fin 3 → Fin 6)} {a b : Sources → Prop} (ha : MeasurableSet {ω | a ω})
    (hb : MeasurableSet {ω | b ω}) [DecidablePred a] [DecidablePred b] :
    Measurable fun ω : Sources => (ω.1, g (decide (a ω), decide (b ω)) ω.2) := by
  refine measurable_fst.prodMk ?_
  have hN : Measurable fun ω : Sources => ((decide (a ω), decide (b ω)), ω.2) := by
    refine Measurable.prodMk ?_ measurable_snd
    refine measurable_to_countable' fun x => ?_
    have e : (fun ω : Sources => (decide (a ω), decide (b ω))) ⁻¹' {x} =
        {ω | decide (a ω) = x.1} ∩ {ω | decide (b ω) = x.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [e]
    refine MeasurableSet.inter ?_ ?_
    · cases x.1
      · convert ha.compl using 1; ext ω; simp
      · convert ha using 1; ext ω; simp
    · cases x.2
      · convert hb.compl using 1; ext ω; simp
      · convert hb using 1; ext ω; simp
  exact (measurable_of_countable (fun q : (Bool × Bool) × ((Fin 3 → Fin 3) × (Fin 3 → Fin 6)) =>
    g q.1 q.2)).comp hN

/-- `catSwapBC` is measurable. -/
theorem measurable_catSwapBC (f y₀ : ℝ) : Measurable (catSwapBC f y₀) := by
  have := measurable_sources_of_decide
    (g := fun q p => ((fun P => if P = 1 then swap01 (p.1 1)
      else if P = 2 ∧ q.1 = false ∧ q.2 = false ∧ p.2 2 = 3 then swap12 (p.1 2) else p.1 P),
      fun P => if P = 2 then swapBC4 (p.2 2) else p.2 P))
    (a := fun ω => ω.clock 0 0 < f) (b := fun ω => ω.clock 1 1 < y₀)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
  convert this using 2 with ω
  simp [catSwapBC, decide_eq_false_iff_not]

end Wastral
