module

public import Wastral.Length.Proposition3.SymBalanced

/-!
# The two alternative topologies, pointwise

Exchanging the roles of `a` and `b` in the choices of the coalescing pairs (`catSwapAB`,
`balSwapAB`) keeps the length weight of `ab|cd` and maps that of `ac|bd` to that of `ad|bc`, under
any rate field (`weights_catSwapAB`, `weights_balSwapAB`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics
open scoped Classical

namespace Wastral

/-- The exchange of the roles of `a` and `b` in the choices of the coalescing pairs of the
caterpillar: in the population `q–r` with three lineages, and in the root population with four
lineages (with the pair chosen next when `c` and `d` coalesced first). -/
def catSwapAB (f y₀ : ℝ) (ω : Sources) : Sources :=
  (ω.1, (fun P => if P = 1 then swap12 (ω.2.1 1)
      else if P = 2 ∧ ¬ ω.clock 0 0 < f ∧ ¬ ω.clock 1 1 < y₀ ∧ ω.2.2 2 = 5 then swap12 (ω.2.1 2)
      else ω.2.1 P),
    fun P => if P = 2 then swapAB4 (ω.2.2 2) else ω.2.2 P)

/-- `catSwapAB` keeps the waiting times. -/
@[simp] theorem catSwapAB_clock (f y₀ : ℝ) (ω : Sources) (P k : Fin 3) :
    (catSwapAB f y₀ ω).clock P k = ω.clock P k := rfl

/-- `catSwapAB` on the pair chosen among three lineages in `q–r`. -/
theorem catSwapAB_pick3_one (f y₀ : ℝ) (ω : Sources) :
    (catSwapAB f y₀ ω).pick3 1 = swap12 (ω.pick3 1) := rfl

/-- `catSwapAB` on the pair chosen among three lineages in the root population. -/
theorem catSwapAB_pick3_two (f y₀ : ℝ) (ω : Sources) :
    (catSwapAB f y₀ ω).pick3 2 = if ¬ ω.clock 0 0 < f ∧ ¬ ω.clock 1 1 < y₀ ∧ ω.pick4 2 = 5 then
      swap12 (ω.pick3 2) else ω.pick3 2 := by
  simp [catSwapAB, Sources.pick3, Sources.pick4]

/-- `catSwapAB` on the pair chosen among four lineages in the root population. -/
theorem catSwapAB_pick4_two (f y₀ : ℝ) (ω : Sources) :
    (catSwapAB f y₀ ω).pick4 2 = swapAB4 (ω.pick4 2) := rfl

/-- The exchange of the roles of `a` and `b` in the choices of the coalescing pairs of the root
population of the balanced tree when `a` and `b` reach it. -/
def balSwapAB (x₀ y₀ : ℝ) (ω : Sources) : Sources :=
  (ω.1, (fun P => if P = 2 ∧ ¬ ω.clock 0 0 < x₀ ∧
      (ω.clock 1 0 < y₀ ∨ (¬ ω.clock 1 0 < y₀ ∧ ω.2.2 2 = 5)) then swap12 (ω.2.1 2)
      else ω.2.1 P),
    fun P => if P = 2 then swapAB4 (ω.2.2 2) else ω.2.2 P)

/-- `balSwapAB` keeps the waiting times. -/
@[simp] theorem balSwapAB_clock (x₀ y₀ : ℝ) (ω : Sources) (P k : Fin 3) :
    (balSwapAB x₀ y₀ ω).clock P k = ω.clock P k := rfl

/-- `balSwapAB` on the pair chosen among three lineages in the root population. -/
theorem balSwapAB_pick3_two (x₀ y₀ : ℝ) (ω : Sources) :
    (balSwapAB x₀ y₀ ω).pick3 2 = if ¬ ω.clock 0 0 < x₀ ∧
      (ω.clock 1 0 < y₀ ∨ (¬ ω.clock 1 0 < y₀ ∧ ω.pick4 2 = 5)) then
      swap12 (ω.pick3 2) else ω.pick3 2 := by
  simp [balSwapAB, Sources.pick3, Sources.pick4]

/-- `balSwapAB` on the pair chosen among four lineages in the root population. -/
theorem balSwapAB_pick4_two (x₀ y₀ : ℝ) (ω : Sources) :
    (balSwapAB x₀ y₀ ω).pick4 2 = swapAB4 (ω.pick4 2) := rfl

namespace QuartetSpeciesTree

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
/-- **The exchange of `a` and `b` in the caterpillar, pointwise.** -/
theorem weights_catSwapAB {f y₀ la lb lc ld : ℝ} (hv : (caterpillar f y₀ la lb lc ld).IsValid)
    {r : RateField} (hr : CatIntegrable f y₀ la lb lc ld r) (ω : Sources)
    (hc : ∀ P k, 0 ≤ ω.clock P k) :
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapAB f y₀ ω))).weightLength quartetABCD =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).weightLength quartetABCD ∧
    ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
      (catSwapAB f y₀ ω))).weightLength quartetADBC =
      ((caterpillar f y₀ la lb lc ld).suGeneTree r ((caterpillar f y₀ la lb lc ld).geneTree
        ω)).weightLength quartetACBD := by
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c11 := hc 1 1; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm1 : ω.pick3 1 = m1
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ1 : (catSwapAB f y₀ ω).pick3 1 = swap12 m1 := by rw [catSwapAB_pick3_one, hm1]
  have hτ2 := catSwapAB_pick3_two f y₀ ω
  have hτ4 : (catSwapAB f y₀ ω).pick4 2 = swapAB4 m4 := by rw [catSwapAB_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  by_cases h0 : ω.clock 0 0 < f
  · simp only [h0, not_true_eq_false, false_and, ite_false] at hτ2
    by_cases hq : ω.clock 1 0 < y₀
    · (constructor <;> cat_weights hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, hq])
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (constructor <;>
        cat_weights hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, hq])
  · simp only [h0, not_false_eq_true, true_and] at hτ2
    by_cases h1 : ω.clock 1 1 < y₀
    · simp only [h1, not_true_eq_false, false_and, ite_false] at hτ2
      by_cases h2 : ω.clock 1 1 + ω.clock 1 0 < y₀
      · rcases fin3_cases m1 with rfl | rfl | rfl
        all_goals (constructor <;>
          cat_weights hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2])
      · rcases fin3_cases m1 with rfl | rfl | rfl <;> rcases fin3_cases m2 with rfl | rfl | rfl
        all_goals (constructor <;>
          cat_weights hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1, h2])
    · simp only [h1, not_false_eq_true, true_and] at hτ2
      rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
      all_goals (constructor <;>
        cat_weights hr hy [catSwapAB_clock, hτ1, hτ2, hτ4, hm1, hm2, hm4, h0, h1])

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
/-- **The exchange of `a` and `b` in the balanced tree, pointwise.** -/
theorem weights_balSwapAB {x₀ y₀ la lb lc ld : ℝ} (hv : (balanced x₀ y₀ la lb lc ld).IsValid)
    {r : RateField} (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r) (ω : Sources)
    (hc : ∀ P k, 0 ≤ ω.clock P k) :
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapAB x₀ y₀ ω))).weightLength quartetABCD =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).weightLength quartetABCD ∧
    ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
      (balSwapAB x₀ y₀ ω))).weightLength quartetADBC =
      ((balanced x₀ y₀ la lb lc ld).suGeneTree r ((balanced x₀ y₀ la lb lc ld).geneTree
        ω)).weightLength quartetACBD := by
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hv
  have c00 := hc 0 0; have c10 := hc 1 0; have c20 := hc 2 0
  have c21 := hc 2 1; have c22 := hc 2 2
  generalize hm2 : ω.pick3 2 = m2
  generalize hm4 : ω.pick4 2 = m4
  have hτ2 := balSwapAB_pick3_two x₀ y₀ ω
  have hτ4 : (balSwapAB x₀ y₀ ω).pick4 2 = swapAB4 m4 := by rw [balSwapAB_pick4_two, hm4]
  rw [hm2, hm4] at hτ2
  by_cases h0 : ω.clock 0 0 < x₀
  · simp only [h0, not_true_eq_false, false_and, ite_false] at hτ2
    by_cases h1 : ω.clock 1 0 < y₀
    · (constructor <;> bal_weights hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])
    · rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (constructor <;> bal_weights hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])
  · simp only [h0, not_false_eq_true, true_and] at hτ2
    by_cases h1 : ω.clock 1 0 < y₀
    · simp only [h1, true_or, ite_true] at hτ2
      rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (constructor <;> bal_weights hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])
    · simp only [h1, false_or, not_false_eq_true, true_and] at hτ2
      rcases fin6_cases m4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_cases m2 with rfl | rfl | rfl
      all_goals (try simp +decide only [swap12, ite_true, ite_false] at hτ2)
      all_goals (constructor <;> bal_weights hr [balSwapAB_clock, hτ2, hτ4, hm2, hm4, h0, h1])

end QuartetSpeciesTree

end Wastral

namespace Wastral

/-- `catSwapAB` is an involution. -/
theorem catSwapAB_involutive (f y₀ : ℝ) : Function.Involutive (catSwapAB f y₀) := by
  intro ω
  obtain ⟨c, p3, p4⟩ := ω
  simp only [catSwapAB, Sources.clock, Prod.mk.injEq, true_and]
  refine ⟨funext fun P => ?_, funext fun P => ?_⟩
  · by_cases h1 : P = 1
    · subst h1; simp [swap12_involutive _]
    · by_cases h2 : P = 2
      · subst h2
        simp only [h1, ite_false, true_and, swapAB4_eq_five, ite_true]
        split_ifs with h <;> simp_all [swap12_involutive _]
      · simp [h1, h2]
  · by_cases h2 : P = 2
    · subst h2; simp [swapAB4_involutive _]
    · simp [h2]

/-- `catSwapAB` is measurable. -/
theorem measurable_catSwapAB (f y₀ : ℝ) : Measurable (catSwapAB f y₀) := by
  have := measurable_sources_of_decide
    (g := fun q p => ((fun P => if P = 1 then swap12 (p.1 1)
      else if P = 2 ∧ q.1 = false ∧ q.2 = false ∧ p.2 2 = 5 then swap12 (p.1 2) else p.1 P),
      fun P => if P = 2 then swapAB4 (p.2 2) else p.2 P))
    (a := fun ω => ω.clock 0 0 < f) (b := fun ω => ω.clock 1 1 < y₀)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
  convert this using 2 with ω
  simp [catSwapAB, decide_eq_false_iff_not]

/-- `balSwapAB` is an involution. -/
theorem balSwapAB_involutive (x₀ y₀ : ℝ) : Function.Involutive (balSwapAB x₀ y₀) := by
  intro ω
  obtain ⟨c, p3, p4⟩ := ω
  simp only [balSwapAB, Sources.clock, Prod.mk.injEq, true_and]
  refine ⟨funext fun P => ?_, funext fun P => ?_⟩
  · by_cases h2 : P = 2
    · subst h2
      simp only [true_and, swapAB4_eq_five, ite_true]
      split_ifs with h <;> simp_all [swap12_involutive _]
    · simp [h2]
  · by_cases h2 : P = 2
    · subst h2; simp [swapAB4_involutive _]
    · simp [h2]

/-- `balSwapAB` is measurable. -/
theorem measurable_balSwapAB (x₀ y₀ : ℝ) : Measurable (balSwapAB x₀ y₀) := by
  have := measurable_sources_of_decide
    (g := fun q p => ((fun P => if P = 2 ∧ q.1 = false ∧ (q.2 = true ∨ (q.2 = false ∧
      p.2 2 = 5)) then swap12 (p.1 2) else p.1 P),
      fun P => if P = 2 then swapAB4 (p.2 2) else p.2 P))
    (a := fun ω => ω.clock 0 0 < x₀) (b := fun ω => ω.clock 1 0 < y₀)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
    (measurableSet_lt (by unfold Sources.clock; fun_prop) measurable_const)
  convert this using 2 with ω
  simp [balSwapAB, decide_eq_false_iff_not]

end Wastral
