module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset

/-!
# Sums over the two-element subsets of a disjoint union

A two-element subset of a disjoint union `A ∪ B` lies inside `A`, lies inside `B`, or is a pair
`{a, b}` with `a ∈ A` and `b ∈ B` (`Finset.sum_powersetCard_two_union`).
-/

@[expose] public section

namespace Finset

variable {α M : Type*} [DecidableEq α] [AddCommMonoid M]

/-- A sum over the two-element subsets of a disjoint union `A ∪ B` splits into the sums over those
of `A`, over those of `B`, and over the pairs `{a, b}` with `a ∈ A`, `b ∈ B`. -/
theorem sum_powersetCard_two_union {A B : Finset α} (h : Disjoint A B) (f : Finset α → M) :
    ∑ P ∈ (A ∪ B).powersetCard 2, f P =
      ∑ P ∈ A.powersetCard 2, f P + ∑ P ∈ B.powersetCard 2, f P +
        ∑ a ∈ A, ∑ b ∈ B, f {a, b} := by
  classical
  rw [← sum_filter_add_sum_filter_not ((A ∪ B).powersetCard 2) (· ⊆ A),
    ← sum_filter_add_sum_filter_not (((A ∪ B).powersetCard 2).filter (¬ · ⊆ A)) (· ⊆ B),
    filter_filter, filter_filter, add_assoc]
  have h1 : ((A ∪ B).powersetCard 2).filter (· ⊆ A) = A.powersetCard 2 := by
    ext P
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h2⟩, hA⟩
      exact ⟨hA, h2⟩
    · rintro ⟨hA, h2⟩
      exact ⟨⟨hA.trans subset_union_left, h2⟩, hA⟩
  have h2 : ((A ∪ B).powersetCard 2).filter (fun P => ¬ P ⊆ A ∧ P ⊆ B) = B.powersetCard 2 := by
    ext P
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h2⟩, -, hB⟩
      exact ⟨hB, h2⟩
    · rintro ⟨hB, h2⟩
      refine ⟨⟨hB.trans subset_union_right, h2⟩, fun hA => ?_, hB⟩
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < P.card)
      exact disjoint_left.1 h (hA hx) (hB hx)
  have h3 : ∑ P ∈ ((A ∪ B).powersetCard 2).filter (fun P => ¬ P ⊆ A ∧ ¬ P ⊆ B), f P =
      ∑ a ∈ A, ∑ b ∈ B, f {a, b} := by
    rw [← sum_product']
    symm
    refine sum_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨a, b⟩ hab
      rw [mem_product] at hab
      have hne : a ≠ b := fun e => disjoint_left.1 h hab.1 (e ▸ hab.2)
      simp only [mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset (mem_union_left _ hab.1)
        (singleton_subset_iff.2 (mem_union_right _ hab.2)), card_pair hne⟩, fun hA => ?_,
        fun hB => ?_⟩
      · exact disjoint_left.1 h (hA (mem_insert_of_mem (mem_singleton_self b))) hab.2
      · exact disjoint_left.1 h hab.1 (hB (mem_insert_self a _))
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' e
      simp only [mem_product] at hab hab'
      have ha : a ∈ ({a', b'} : Finset α) := e ▸ mem_insert_self a _
      have hb : b ∈ ({a', b'} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self b)
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl
      · rcases hb with rfl | rfl
        · exact absurd hab.2 (disjoint_left.1 h hab.1)
        · rfl
      · exact absurd hab'.2 (disjoint_left.1 h hab.1)
    · intro P hP
      simp only [mem_filter, mem_powersetCard] at hP
      obtain ⟨⟨hPU, hP2⟩, hnA, hnB⟩ := hP
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hP2
      have hx := hPU (mem_insert_self x _)
      have hy := hPU (mem_insert_of_mem (mem_singleton_self y))
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (insert_subset hx (singleton_subset_iff.2 hy)) hnA
      · exact ⟨(x, y), mem_product.2 ⟨hx, hy⟩, rfl⟩
      · exact ⟨(y, x), mem_product.2 ⟨hy, hx⟩, pair_comm y x⟩
      · exact absurd (insert_subset hx (singleton_subset_iff.2 hy)) hnB
  rw [h1, h2, h3]

end Finset
