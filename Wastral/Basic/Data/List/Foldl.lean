module

public import Mathlib.Data.List.Basic

/-!
# Invariants of `List.foldl`

A property that every step of a left fold preserves, and that the step at a given element
establishes, holds after the fold over any list containing that element. Without the second
hypothesis this is `List.foldlRecOn`.
-/

@[expose] public section

namespace List

variable {α β : Type*}

/-- A property preserved by every step of a left fold, and established by the step at `a₀`, holds
after the fold over a list containing `a₀`. -/
theorem foldl_property_of_mem (f : β → α → β) (P : β → Prop) (hP : ∀ b a, P b → P (f b a))
    {a₀ : α} (hP₀ : ∀ b, P (f b a₀)) {l : List α} (h : a₀ ∈ l) (b : β) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => simp at h
  | cons a l ih =>
    rw [foldl_cons]
    rcases mem_cons.1 h with rfl | h
    · exact foldlRecOn l f (hP₀ b) fun b hb a _ => hP b a hb
    · exact ih h _

end List
