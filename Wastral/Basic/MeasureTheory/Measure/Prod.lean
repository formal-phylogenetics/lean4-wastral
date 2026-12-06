module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Events of a product measure decided by finitely many values

For finite measures `μ` and `ν` and maps `M`, `N` into finite types, the event that a relation `Φ`
holds between `M` of the first coordinate and `N` of the second has the probability
`∑_{a, b} [Φ a b] μ(M = a) ν(N = b)`.
-/

@[expose] public section

open Set

namespace MeasureTheory.Measure

variable {α β A B : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype A] [Fintype B]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]

/-- Under a product of finite measures, the event `Φ (M x) (N y)` for maps `M`, `N` into finite
types has the measure `∑_{a, b} [Φ a b] μ(M = a) ν(N = b)`. -/
theorem prod_real_setOf_finite (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {M : α → A} {N : β → B} (hM : Measurable M) (hN : Measurable N)
    (Φ : A → B → Prop) [∀ a b, Decidable (Φ a b)] :
    (μ.prod ν).real {p | Φ (M p.1) (N p.2)} =
      ∑ a, ∑ b, if Φ a b then μ.real (M ⁻¹' {a}) * ν.real (N ⁻¹' {b}) else 0 := by
  classical
  have hset : {p : α × β | Φ (M p.1) (N p.2)} =
      ⋃ ab ∈ (Finset.univ.filter fun ab : A × B => Φ ab.1 ab.2),
        (M ⁻¹' {ab.1}) ×ˢ (N ⁻¹' {ab.2}) := by
    ext p
    simp
  rw [hset, MeasureTheory.measureReal_biUnion_finset]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact measureReal_prod_prod _ _
    · rfl
  · intro ab _ cd _ hne
    simp only [Function.onFun]
    rw [Set.disjoint_prod]
    by_cases h : ab.1 = cd.1
    · refine Or.inr (Set.disjoint_left.2 fun y hy hy' => hne (Prod.ext h ?_))
      simp only [mem_preimage, mem_singleton_iff] at hy hy'
      rw [← hy, ← hy']
    · refine Or.inl (Set.disjoint_left.2 fun x hx hx' => h ?_)
      simp only [mem_preimage, mem_singleton_iff] at hx hx'
      rw [← hx, ← hx']
  · intro ab _
    exact (hM (measurableSet_singleton _)).prod (hN (measurableSet_singleton _))

end MeasureTheory.Measure
