module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Sums over a list of targets with distinct images

A sum `∑_{t ∈ L} [g t = G] v t` over a list `L` whose images `g t` are distinct picks the value at
the target with image `G`.
-/

@[expose] public section

namespace List

/-- A sum over a list whose images `g t` are distinct, of the values `v t = c (g t)` at the targets
with image `G`, is `c G` when `G` is an image and `0` otherwise. -/
theorem sum_map_ite_eq_of_nodup {β γ : Type*} [DecidableEq γ] (L : List β) (g : β → γ)
    (hL : (L.map g).Nodup) (v : β → ℝ) (c : γ → ℝ) (hv : ∀ t ∈ L, v t = c (g t)) (G : γ) :
    (L.map fun t => if g t = G then v t else 0).sum = if G ∈ L.map g then c G else 0 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons, ih hL.2 fun t' ht' => hv t' (List.mem_cons_of_mem _ ht')]
    by_cases h : g t = G
    · subst h
      simp [hL.1, hv t List.mem_cons_self]
    · simp [h, Ne.symm h]

end List
