module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Functions defined piecewise on countably many measurable pieces

A function `x ↦ g (N x) x` that is measurable on each fiber of a map `N` to a countable type with
measurable fibers is measurable; the same for sets. Also the measurability of finite infima.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {α β γ : Type*} [MeasurableSpace α] [Countable β]

/-- A function measurable on each of the countably many measurable fibers of `N` is measurable. -/
theorem measurable_of_countable_fibers [MeasurableSpace γ] {N : α → β}
    (hN : ∀ b, MeasurableSet {x | N x = b}) {g : β → α → γ} (hg : ∀ b, Measurable (g b)) :
    Measurable fun x => g (N x) x := by
  intro s hs
  have : (fun x => g (N x) x) ⁻¹' s = ⋃ b, {x | N x = b} ∩ g b ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨N x, rfl, h⟩, fun ⟨b, hb, h⟩ => hb ▸ h⟩
  rw [this]
  exact .iUnion fun b => (hN b).inter (hg b hs)

/-- A set measurable on each of the countably many measurable fibers of `N` is measurable. -/
theorem measurableSet_of_countable_fibers {N : α → β} (hN : ∀ b, MeasurableSet {x | N x = b})
    {P : β → α → Prop} (hP : ∀ b, MeasurableSet {x | P b x}) :
    MeasurableSet {x | P (N x) x} := by
  have : {x | P (N x) x} = ⋃ b, {x | N x = b} ∩ {x | P b x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨N x, rfl, h⟩, fun ⟨b, hb, h⟩ => hb ▸ h⟩
  rw [this]
  exact .iUnion fun b => (hN b).inter (hP b)

/-- The preimage of any set under a map to a countable type with measurable fibers is
measurable. -/
theorem measurableSet_preimage_of_countable_fibers {N : α → β}
    (hN : ∀ b, MeasurableSet {x | N x = b}) (s : Set β) : MeasurableSet (N ⁻¹' s) := by
  have : N ⁻¹' s = ⋃ b ∈ s, {x | N x = b} := by
    ext x; simp
  rw [this]
  exact .biUnion (Set.to_countable s) fun b _ => hN b

end MeasureTheory

/-- The infimum of finitely many measurable real functions is measurable. -/
theorem Finset.measurable_inf'_real {ι δ : Type*} [MeasurableSpace δ] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → δ → ℝ} (hf : ∀ n ∈ s, Measurable (f n)) :
    Measurable fun x => s.inf' hs fun n => f n x := by
  have : (fun x => s.inf' hs fun n => f n x) = s.inf' hs f := by
    funext x; rw [Finset.inf'_apply]
  rw [this]
  exact Finset.inf'_induction hs _ (fun _f hf _g hg => hf.inf hg) fun n hn => hf n hn

/-- `x ↦ sInf (f x '' s)` is measurable for a finite set `s` of indices and measurable `f · i`. -/
theorem Finset.measurable_sInf_image {ι δ : Type*} [MeasurableSpace δ] (s : Finset ι)
    {f : δ → ι → ℝ} (hf : ∀ n ∈ s, Measurable fun x => f x n) :
    Measurable fun x => sInf (f x '' (s : Set ι)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.coe_empty, Set.image_empty, Real.sInf_empty]
    exact measurable_const
  · have : (fun x => sInf (f x '' (s : Set ι))) = fun x => s.inf' hs fun n => f x n := by
      funext x; rw [Finset.inf'_eq_csInf_image]
    rw [this]
    exact Finset.measurable_inf'_real hs hf
