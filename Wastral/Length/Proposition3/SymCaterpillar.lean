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

@[simp] theorem catSwapBC_clock (f y₀ : ℝ) (ω : Sources) (P k : Fin 3) :
    (catSwapBC f y₀ ω).clock P k = ω.clock P k := rfl

theorem catSwapBC_pick3_one (f y₀ : ℝ) (ω : Sources) :
    (catSwapBC f y₀ ω).pick3 1 = swap01 (ω.pick3 1) := rfl

theorem catSwapBC_pick3_two (f y₀ : ℝ) (ω : Sources) :
    (catSwapBC f y₀ ω).pick3 2 = if ¬ ω.clock 0 0 < f ∧ ¬ ω.clock 1 1 < y₀ ∧ ω.pick4 2 = 3 then
      swap12 (ω.pick3 2) else ω.pick3 2 := by
  simp [catSwapBC, Sources.pick3, Sources.pick4]

theorem catSwapBC_pick4_two (f y₀ : ℝ) (ω : Sources) :
    (catSwapBC f y₀ ω).pick4 2 = swapBC4 (ω.pick4 2) := rfl

namespace QuartetSpeciesTree

/-- Computes the gene trees, their length weights and their scenarios in one case of the
construction for the caterpillar, and compares the two sides. -/
macro "cat_weights" hr:ident hy:ident "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [Wastral.QuartetSpeciesTree.scenarioIndicator, Wastral.QuartetSpeciesTree.scenario, Wastral.ite_scenario_eq_one]
    simp only [Wastral.QuartetSpeciesTree.geneTree, Wastral.Sources.coalescePopulation_pair, Wastral.Sources.coalescePopulation_triple,
      Wastral.Sources.coalescePopulation_quad, Wastral.Sources.coalescePopulation_single, WithTop.coe_lt_coe,
      WithTop.coe_lt_top, zero_add, add_assoc, add_lt_add_iff_left, ite_true, ite_false,
      List.cons_append, List.nil_append, List.headD_cons, Wastral.swap01, Wastral.swap12, Wastral.swapBC4, Wastral.swapAB4,
      Wastral.merge3_zero, Wastral.merge3_one, Wastral.merge3_two, Wastral.merge4_zero, Wastral.merge4_one, Wastral.merge4_two, Wastral.merge4_three,
      Wastral.merge4_four, Wastral.merge4_five, Fin.isValue, Fin.reduceEq, $hs,*]
    simp only [Wastral.GeneTreeData.weightLength, Wastral.GeneTreeData.cherryLength, Wastral.quartetABCD_val,
      Wastral.quartetACBD_val, Wastral.quartetADBC_val]
    repeat rw [Finset.sum_pair (by decide)]
    repeat (first | rw [Wastral.TimedTree.mrcaHeight_leaf] | (rw [Wastral.TimedTree.mrcaHeight_join] <;>
      (try simp only [Wastral.TimedTree.tree_join, Wastral.TimedTree.tree_leaf, Phylogenetics.GeneTree.leafSet_node, Phylogenetics.GeneTree.leafSet_leaf]) <;>
      (try simp +decide only [ite_true, ite_false])))
    repeat (first | rw [Wastral.QuartetSpeciesTree.pairLength_suGeneTree_join] | rw [Wastral.QuartetSpeciesTree.pairLength_suGeneTree_leaf])
    all_goals try (simp only [Wastral.TimedTree.tree_join, Wastral.TimedTree.tree_leaf, Phylogenetics.GeneTree.leafSet_node,
      Phylogenetics.GeneTree.leafSet_leaf]; decide)
    all_goals try (simp only [Wastral.TimedTree.rootHeight_join, Wastral.TimedTree.rootHeight_leaf]; linarith)
    all_goals try (exact Finset.insert_nonempty _ _)
    simp only [Wastral.TimedTree.tree_join, Wastral.TimedTree.tree_leaf, Phylogenetics.GeneTree.leafSet_node, Phylogenetics.GeneTree.leafSet_leaf,
      Wastral.TimedTree.rootHeight_join, Wastral.TimedTree.rootHeight_leaf]
    try simp +decide only [ite_true, ite_false, zero_add, add_zero]
    simp only [Wastral.QuartetSpeciesTree.integral_eq_catPrim $hr, Wastral.QuartetSpeciesTree.catPrim_leaf_a, Wastral.QuartetSpeciesTree.catPrim_leaf_b, Wastral.QuartetSpeciesTree.catPrim_leaf_c,
      Wastral.QuartetSpeciesTree.catPrim_leaf_d, Wastral.QuartetSpeciesTree.catPrim_low]
    repeat rw [Wastral.QuartetSpeciesTree.catPrim_upper $hr $hy]
    all_goals try decide
    all_goals try linarith
    all_goals try (intro; linarith)
    all_goals try (intro h; exfalso; revert h; decide)
    simp only [Wastral.GeneTreeData.delta, Wastral.GeneTreeData.displays_iff, Wastral.QuartetSpeciesTree.suGeneTree, Wastral.TimedTree.tree_join, Wastral.TimedTree.tree_leaf,
      Phylogenetics.GeneTree.clusters, Phylogenetics.GeneTree.leafSet_node, Phylogenetics.GeneTree.leafSet_leaf]
    try simp +decide only [ite_true, ite_false, mul_one, mul_zero]
    try (split_ifs <;> first | (exfalso; linarith) | ring_nf)))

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
