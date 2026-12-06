module

public import Wastral.Length.Proposition3.Balanced
public import Wastral.Length.Proposition3.SymCaterpillar

/-!
# The symmetry of the deep scenario in the balanced tree, pointwise

On the scenario `δ₃` where neither `a, b` nor `c, d` coalesce below the root, the four lineages
are exchangeable above the root. Exchanging the roles of `b` and `c` in the choices of the
coalescing pairs of the root population (`balSwapBC`) maps the gene trees with topology `ab|cd`
to those with topology `ac|bd`, with the same length weights under any rate field
(`weight_balSwapBC`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics
open scoped Classical

namespace Wastral

/-- The exchange of the roles of `b` and `c` in the choices of the coalescing pairs of the root
population of the balanced tree when it receives four lineages. -/
def balSwapBC (x₀ y₀ : ℝ) (ω : Sources) : Sources :=
  (ω.1, (fun P => if P = 2 ∧ ¬ ω.clock 0 0 < x₀ ∧ ¬ ω.clock 1 0 < y₀ ∧ ω.2.2 2 = 3 then
      swap12 (ω.2.1 2) else ω.2.1 P),
    fun P => if P = 2 then swapBC4 (ω.2.2 2) else ω.2.2 P)

/-- `balSwapBC` keeps the waiting times. -/
@[simp] theorem balSwapBC_clock (x₀ y₀ : ℝ) (ω : Sources) (P k : Fin 3) :
    (balSwapBC x₀ y₀ ω).clock P k = ω.clock P k := rfl

/-- `balSwapBC` on the pair chosen among three lineages in the root population. -/
theorem balSwapBC_pick3_two (x₀ y₀ : ℝ) (ω : Sources) :
    (balSwapBC x₀ y₀ ω).pick3 2 = if ¬ ω.clock 0 0 < x₀ ∧ ¬ ω.clock 1 0 < y₀ ∧ ω.pick4 2 = 3
      then swap12 (ω.pick3 2) else ω.pick3 2 := by
  simp [balSwapBC, Sources.pick3, Sources.pick4]

/-- `balSwapBC` on the pair chosen among four lineages in the root population. -/
theorem balSwapBC_pick4_two (x₀ y₀ : ℝ) (ω : Sources) :
    (balSwapBC x₀ y₀ ω).pick4 2 = swapBC4 (ω.pick4 2) := rfl

/-- `a - b + c < a ↔ c < b`. -/
theorem sub_add_lt_self_iff (a b c : ℝ) : a - b + c < a ↔ c < b := by
  constructor <;> intro h <;> linarith

namespace QuartetSpeciesTree

open TimedTree in
/-- Computes the gene trees, their length weights and their scenarios in one case of the
construction for the balanced tree, and compares the two sides. -/
macro "bal_weights" hr:ident "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try simp only [scenarioIndicator, scenario, ite_scenario_eq_one, ite_scenario_eq_three]
    all_goals simp only [geneTree, Sources.coalescePopulation_pair,
      Sources.coalescePopulation_triple, Sources.coalescePopulation_quad,
      Sources.coalescePopulation_single, WithTop.coe_lt_coe,
      WithTop.coe_lt_top, zero_add, sub_add_lt_self_iff, ite_true, ite_false,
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
    all_goals simp only [integral_eq_balPrim $hr, balPrim_leaf_a, balPrim_leaf_b, balPrim_leaf_c,
      balPrim_leaf_d, balPrim_low_p, balPrim_low_q]
    all_goals repeat rw [balPrim_upper]
    all_goals try linarith
    all_goals simp only [GeneTreeData.delta, GeneTreeData.displays_iff, suGeneTree, tree_join,
      tree_leaf, GeneTree.clusters, GeneTree.leafSet_node, GeneTree.leafSet_leaf]
    all_goals try simp +decide only [ite_true, ite_false, mul_one, mul_zero]
    all_goals try simp only [ite_and]
    all_goals try (split_ifs <;> first | (exfalso; linarith) | ring_nf)
    all_goals try ring_nf))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- **The exchange of `b` and `c` in the balanced tree, pointwise**: for nonnegative waiting
times and a rate field integrable along the lineages, the length weight of `ac|bd` after
exchanging `b` and `c` is that of `ab|cd` on the scenario `δ₃` (and `0` on `δ₁`, `δ₂`). -/
theorem weight_balSwapBC {x₀ y₀ la lb lc ld : ℝ} (hv : (balanced x₀ y₀ la lb lc ld).IsValid)
    {r : RateField} (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r) (ω : Sources)
    (hc : ∀ P k, 0 ≤ ω.clock P k) :
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapBC x₀ y₀ ω))).weightLength quartetACBD =
    (balanced x₀ y₀ la lb lc ld).scenarioIndicator 3 ω *
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      ω)).weightLength quartetABCD := by
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ2 := balSwapBC_pick3_two x₀ y₀ ω
  have hτ4 : (balSwapBC x₀ y₀ ω).pick4 2 = swapBC4 m4 := by rw [balSwapBC_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  by_cases h0 : ω.clock 0 0 < x₀
  · simp only [h0, not_true_eq_false, false_and, ite_false] at hτ2
    by_cases h1 : ω.clock 1 0 < y₀
    · bal_weights hr [balSwapBC_clock, hτ2, hτ4, hm2, hm4, h0, h1]
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals bal_weights hr [balSwapBC_clock, hτ2, hτ4, hm2, hm4, h0, h1]
  · simp only [h0, not_false_eq_true, true_and] at hτ2
    by_cases h1 : ω.clock 1 0 < y₀
    · simp only [h1, not_true_eq_false, false_and, ite_false] at hτ2
      rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals bal_weights hr [balSwapBC_clock, hτ2, hτ4, hm2, hm4, h0, h1]
    · simp only [h1, not_false_eq_true, true_and] at hτ2
      rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
      all_goals bal_weights hr [balSwapBC_clock, hτ2, hτ4, hm2, hm4, h0, h1]

end QuartetSpeciesTree

end Wastral

namespace Wastral

/-- `balSwapBC` is an involution. -/
theorem balSwapBC_involutive (x₀ y₀ : ℝ) : Function.Involutive (balSwapBC x₀ y₀) := by
  intro ω
  obtain ⟨c, p3, p4⟩ := ω
  simp only [balSwapBC, Sources.clock, Prod.mk.injEq, true_and]
  refine ⟨funext fun P => ?_, funext fun P => ?_⟩
  · by_cases h2 : P = 2
    · subst h2
      simp only [true_and, swapBC4_eq_three, ite_true]
      split_ifs with h <;> simp_all [swap12_involutive _]
    · simp [h2]
  · by_cases h2 : P = 2
    · subst h2; simp [swapBC4_involutive _]
    · simp [h2]

/-- `balSwapBC` is measurable. -/
theorem measurable_balSwapBC (x₀ y₀ : ℝ) : Measurable (balSwapBC x₀ y₀) := by
  have := measurable_sources_of_decide
    (g := fun q p => ((fun P => if P = 2 ∧ q.1 = false ∧ q.2 = false ∧ p.2 2 = 3 then
      swap12 (p.1 2) else p.1 P), fun P => if P = 2 then swapBC4 (p.2 2) else p.2 P))
    (a := fun ω => ω.clock 0 0 < x₀) (b := fun ω => ω.clock 1 0 < y₀)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
  convert this using 2 with ω
  simp [balSwapBC, decide_eq_false_iff_not]

end Wastral
