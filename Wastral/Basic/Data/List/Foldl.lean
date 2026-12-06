module

public import Mathlib.Data.List.Basic

/-!
# Invariants of a left fold

A property that holds at the start of `List.foldl f b l` and that each step keeps holds at the end
(`List.foldl_invariant`); a property that some step makes true and that each step keeps holds at
the end (`List.foldl_of_exists`, `List.foldl_property_of_mem`). Without the second hypothesis this
is `List.foldlRecOn`.
-/

@[expose] public section

namespace List

variable {α β : Type*}

/-- A property of the start of a left fold that each step keeps holds at its end. -/
theorem foldl_invariant (P : β → Prop) (f : β → α → β) (l : List α) (b : β) (hb : P b)
    (hf : ∀ b, ∀ a ∈ l, P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (f b a) (hf b a mem_cons_self hb) fun b' a' ha' => hf b' a' (mem_cons_of_mem a ha')

/-- A property that some step of a left fold makes true and that each step keeps holds at its
end. -/
theorem foldl_of_exists (P : β → Prop) (f : β → α → β) (l : List α) (b : β)
    (he : ∃ a ∈ l, ∀ b, P (f b a)) (hf : ∀ b, ∀ a ∈ l, P b → P (f b a)) :
    P (l.foldl f b) := by
  induction l generalizing b with
  | nil => simp at he
  | cons a l ih =>
    rw [foldl_cons]
    by_cases hl : ∃ a' ∈ l, ∀ b, P (f b a')
    · exact ih (f b a) hl fun b' a' ha' => hf b' a' (mem_cons_of_mem a ha')
    · obtain ⟨a', ha', h'⟩ := he
      rcases mem_cons.1 ha' with rfl | ha'
      · exact foldl_invariant P f l (f b a') (h' b)
          fun b' a'' ha'' => hf b' a'' (mem_cons_of_mem _ ha'')
      · exact absurd ⟨a', ha', h'⟩ hl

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
