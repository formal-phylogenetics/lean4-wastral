module

public import Wastral.Algorithm.Cost

/-!
# Splits of rooted binary trees from their quartets

Lemmas on the rooted binary trees of the algorithms (`IsBinaryClusterTree univ C R`) used by the
analysis of Algorithm S3 (`Wastral.Algorithm.DAC`).

* `displays_quartetTree_iff`: a family of clusters displays `ab|cd` when one of its clusters
  contains `a, b` and not `c, d`, or `c, d` and not `a, b`.
* `exists_hasSplit_of_forall_displays`: a rooted binary tree whose quartet trees on `Y` include all
  the quartet trees `ab|cd` with `a, b ∈ S` and `c, d ∈ Y - S` has a cluster restricting to `S` or
  to `Y - S` on `Y`.
* `exists_hasSplit_of_displays_imp`: the splits on `Y` of a rooted binary tree include the splits on
  `Y` of every tree whose quartet trees on `Y` it displays.
* The clusters of a placement `place R U i`, and the node above which `Place` puts the new species
  (`attachNode_place`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Quartet trees as memberships -/

omit [Fintype X] in
/-- Four pairwise distinct taxa form a set of four. -/
theorem card_four_of_ne {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset X).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
    card_pair hcd]

omit [Fintype X] in
/-- A family of clusters displays `ab|cd` when one of its clusters contains `a, b` and not `c, d`,
or `c, d` and not `a, b`. -/
theorem displays_quartetTree_iff {F : Finset (Finset X)} {a b c d : X}
    (h : ({a, b, c, d} : Finset X).card = 4) :
    Displays F (quartetTree a b c d h) ↔
      ∃ E ∈ F, (a ∈ E ∧ b ∈ E ∧ c ∉ E ∧ d ∉ E) ∨ (c ∈ E ∧ d ∈ E ∧ a ∉ E ∧ b ∉ E) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
  simp only [Displays, quartetTree_val, quartetTree_taxa, mem_insert, mem_singleton]
  refine exists_congr fun E => and_congr_right fun _ => ?_
  constructor
  · rintro (hE | hE)
    · left
      have m : ∀ x, x ∈ E ∩ {a, b, c, d} ↔ x ∈ ({a, b} : Finset X) := fun x => by rw [hE]
      refine ⟨(mem_inter.1 ((m a).2 (by simp))).1, (mem_inter.1 ((m b).2 (by simp))).1,
        fun hc => ?_, fun hd => ?_⟩
      · have := (m c).1 (mem_inter.2 ⟨hc, by simp⟩)
        simp [hac.symm, hbc.symm] at this
      · have := (m d).1 (mem_inter.2 ⟨hd, by simp⟩)
        simp [had.symm, hbd.symm] at this
    · right
      have m : ∀ x, x ∈ E ∩ {a, b, c, d} ↔ x ∈ ({c, d} : Finset X) := fun x => by rw [hE]
      refine ⟨(mem_inter.1 ((m c).2 (by simp))).1, (mem_inter.1 ((m d).2 (by simp))).1,
        fun ha => ?_, fun hb => ?_⟩
      · have := (m a).1 (mem_inter.2 ⟨ha, by simp⟩)
        simp [hac, had] at this
      · have := (m b).1 (mem_inter.2 ⟨hb, by simp⟩)
        simp [hbc, hbd] at this
  · rintro (⟨ha, hb, hc, hd⟩ | ⟨hc, hd, ha, hb⟩)
    · left
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hx hc
        · exact absurd hx hd
      · rintro (rfl | rfl)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hb, Or.inr (Or.inl rfl)⟩
    · right
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
        · exact absurd hx ha
        · exact absurd hx hb
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hc, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hd, Or.inr (Or.inr (Or.inr rfl))⟩

/-- `a, b ∈ S` and `c, d` outside `S` are separated by a cluster in the family `F`. -/
def QSep (F : Finset (Finset X)) (a b c d : X) : Prop :=
  ∃ E ∈ F, (a ∈ E ∧ b ∈ E ∧ c ∉ E ∧ d ∉ E) ∨ (c ∈ E ∧ d ∈ E ∧ a ∉ E ∧ b ∉ E)

omit [Fintype X] [DecidableEq X] in
theorem QSep.symm {F : Finset (Finset X)} {a b c d : X} (h : QSep F a b c d) : QSep F c d a b := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, h.symm⟩

omit [Fintype X] [DecidableEq X] in
/-- In a laminar family, a cluster containing `a, c` and neither `b` nor `d` rules out `ab|cd`. -/
theorem not_qSep_of_mem {F : Finset (Finset X)}
    (hlam : ∀ U ∈ F, ∀ V ∈ F, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) {D : Finset X} (hD : D ∈ F)
    {a b c d : X} (ha : a ∈ D) (hb : b ∉ D) (hc : c ∈ D) (hd : d ∉ D) : ¬ QSep F a b c d := by
  rintro ⟨E, hE, ⟨ha', hb', hc', -⟩ | ⟨hc', hd', ha', -⟩⟩
  · rcases hlam E hE D hD with h | h | h
    · exact hb (h hb')
    · exact hc' (h hc)
    · exact disjoint_left.1 h ha' ha
  · rcases hlam E hE D hD with h | h | h
    · exact hd (h hd')
    · exact ha' (h ha)
    · exact disjoint_left.1 h hc' hc

/-! ### Rooted binary trees restricted to a set of species -/

omit [Fintype X] in
/-- In a rooted binary tree, a cluster meeting `Y` in at least two species is split, on `Y`, by two
clusters of the tree. -/
theorem exists_split_of_isBinaryClusterTree {𝒞 R : Finset (Finset X)} {C : Finset X}
    (hR : IsBinaryClusterTree 𝒞 C R) (Y : Finset X) :
    ∀ D ∈ R, 2 ≤ (D ∩ Y).card → ∃ D₁ ∈ R, ∃ D₂ ∈ R, (D₁ ∩ Y).Nonempty ∧ (D₂ ∩ Y).Nonempty ∧
      Disjoint (D₁ ∩ Y) (D₂ ∩ Y) ∧ D₁ ∩ Y ∪ D₂ ∩ Y = D ∩ Y := by
  induction hR with
  | leaf x =>
    intro D hD h2
    rw [mem_singleton] at hD
    subst hD
    have := card_le_card (inter_subset_left : {x} ∩ Y ⊆ {x})
    simp at this
    omega
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    intro D hD h2
    have hA' : ∀ E ∈ RA, E ∈ insert (A ∪ B) (RA ∪ RB) := fun E hE =>
      mem_insert_of_mem (mem_union_left _ hE)
    have hB' : ∀ E ∈ RB, E ∈ insert (A ∪ B) (RA ∪ RB) := fun E hE =>
      mem_insert_of_mem (mem_union_right _ hE)
    rcases mem_insert.1 hD with rfl | hD
    · by_cases hAY : (A ∩ Y).Nonempty
      · by_cases hBY : (B ∩ Y).Nonempty
        · exact ⟨A, hA' _ hRA.self_mem, B, hB' _ hRB.self_mem, hAY, hBY,
            hAB.mono inter_subset_left inter_subset_left, (union_inter_distrib_right _ _ _).symm⟩
        · rw [not_nonempty_iff_eq_empty] at hBY
          have : (A ∪ B) ∩ Y = A ∩ Y := by rw [union_inter_distrib_right, hBY, union_empty]
          rw [this] at h2 ⊢
          obtain ⟨D₁, h₁, D₂, h₂, h⟩ := ihA A hRA.self_mem h2
          exact ⟨D₁, hA' _ h₁, D₂, hA' _ h₂, h⟩
      · rw [not_nonempty_iff_eq_empty] at hAY
        have : (A ∪ B) ∩ Y = B ∩ Y := by rw [union_inter_distrib_right, hAY, empty_union]
        rw [this] at h2 ⊢
        obtain ⟨D₁, h₁, D₂, h₂, h⟩ := ihB B hRB.self_mem h2
        exact ⟨D₁, hB' _ h₁, D₂, hB' _ h₂, h⟩
    · rcases mem_union.1 hD with hD | hD
      · obtain ⟨D₁, h₁, D₂, h₂, h⟩ := ihA D hD h2
        exact ⟨D₁, hA' _ h₁, D₂, hA' _ h₂, h⟩
      · obtain ⟨D₁, h₁, D₂, h₂, h⟩ := ihB D hD h2
        exact ⟨D₁, hB' _ h₁, D₂, hB' _ h₂, h⟩

omit [Fintype X] in
/-- One step of `exists_hasSplit_of_forall_displays`: if the smallest cluster `D` containing `S`
(smallest on `Y`) meets `Y - S`, a cluster below it contains `Y - S` and misses a species of `S`. -/
theorem exists_cluster_of_min {𝒞 R : Finset (Finset X)} {C Y S : Finset X}
    (hR : IsBinaryClusterTree 𝒞 C R) (hSY : S ⊆ Y) (hS : S.Nonempty)
    (hq : ∀ a b c d, a ∈ S → b ∈ S → c ∈ Y \ S → d ∈ Y \ S → a ≠ b → c ≠ d → QSep R a b c d)
    {D : Finset X} (hD : D ∈ R) (hSD : S ⊆ D)
    (hmin : ∀ E ∈ R, S ⊆ E → (D ∩ Y).card ≤ (E ∩ Y).card) (hne : D ∩ Y ≠ S) :
    ∃ D₁ ∈ R, D₁ ∩ Y ⊆ D ∩ Y ∧ Y \ S ⊆ D₁ ∧ ∃ b ∈ S, b ∉ D₁ := by
  have hSDY : S ⊆ D ∩ Y := subset_inter hSD hSY
  obtain ⟨c, hcD, hcS⟩ := not_subset.1 fun h => hne (Subset.antisymm h hSDY)
  have h2 : 2 ≤ (D ∩ Y).card := by
    have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSDY, fun h => hcS (h ▸ hcD)⟩)
    have := card_pos.2 hS
    omega
  obtain ⟨D₁, h₁, D₂, h₂, hne₁, hne₂, hdisj, hun⟩ := exists_split_of_isBinaryClusterTree hR Y D hD h2
  have hlam := hR.laminar
  -- neither child contains `S`
  have hnot : ∀ E ∈ R, ∀ E' ∈ R, (E' ∩ Y).Nonempty → Disjoint (E ∩ Y) (E' ∩ Y) →
      E ∩ Y ∪ E' ∩ Y = D ∩ Y → ¬ S ⊆ E := by
    intro E hE E' _ hne' hd hu hSE
    have hlt : (E ∩ Y).card < (D ∩ Y).card := by
      rw [← hu, card_union_of_disjoint hd]
      have := card_pos.2 hne'
      omega
    exact absurd (hmin E hE hSE) (not_le.2 hlt)
  -- the step for a child containing `c`
  have key : ∀ E ∈ R, ∀ E' ∈ R, Disjoint (E ∩ Y) (E' ∩ Y) → E ∩ Y ∪ E' ∩ Y = D ∩ Y →
      ¬ S ⊆ E → ¬ S ⊆ E' → c ∈ E →
      ∃ D₁ ∈ R, D₁ ∩ Y ⊆ D ∩ Y ∧ Y \ S ⊆ D₁ ∧ ∃ b ∈ S, b ∉ D₁ := by
    intro E hE E' hE' hd hu hSE hSE' hcE
    obtain ⟨b, hbS, hbE⟩ := not_subset.1 hSE
    obtain ⟨a, haS, haE'⟩ := not_subset.1 hSE'
    have haE : a ∈ E := by
      have : a ∈ D ∩ Y := hSDY haS
      rw [← hu] at this
      rcases mem_union.1 this with h | h
      · exact (mem_inter.1 h).1
      · exact absurd (mem_inter.1 h).1 haE'
    refine ⟨E, hE, hu ▸ subset_union_left, fun d hd => ?_, b, hbS, hbE⟩
    by_contra hdE
    have hab : a ≠ b := fun h => hbE (h ▸ haE)
    have hcd : c ≠ d := fun h => hdE (h ▸ hcE)
    exact not_qSep_of_mem hlam hE haE hbE hcE hdE
      (hq a b c d haS hbS (mem_sdiff.2 ⟨(mem_inter.1 hcD).2, hcS⟩) hd hab hcd)
  have hcD' : c ∈ D₁ ∩ Y ∪ D₂ ∩ Y := hun ▸ hcD
  have hun' : D₂ ∩ Y ∪ D₁ ∩ Y = D ∩ Y := by rw [union_comm]; exact hun
  rcases mem_union.1 hcD' with hc | hc
  · exact key D₁ h₁ D₂ h₂ hdisj hun (hnot D₁ h₁ D₂ h₂ hne₂ hdisj hun)
      (hnot D₂ h₂ D₁ h₁ hne₁ hdisj.symm hun') (mem_inter.1 hc).1
  · exact key D₂ h₂ D₁ h₁ hdisj.symm hun' (hnot D₂ h₂ D₁ h₁ hne₁ hdisj.symm hun')
      (hnot D₁ h₁ D₂ h₂ hne₂ hdisj hun) (mem_inter.1 hc).1

omit [Fintype X] in
/-- A smallest cluster, on `Y`, containing a subset `S` of `Y`. -/
theorem exists_min_cluster {𝒞 R : Finset (Finset X)} {C Y S : Finset X}
    (hR : IsBinaryClusterTree 𝒞 C R) (hY : Y ⊆ C) (hSY : S ⊆ Y) :
    ∃ D ∈ R, S ⊆ D ∧ ∀ E ∈ R, S ⊆ E → (D ∩ Y).card ≤ (E ∩ Y).card := by
  obtain ⟨D, hD, hmin⟩ := (R.filter fun E => S ⊆ E).exists_min_image (fun E => (E ∩ Y).card)
    ⟨C, mem_filter.2 ⟨hR.self_mem, hSY.trans hY⟩⟩
  exact ⟨D, (mem_filter.1 hD).1, (mem_filter.1 hD).2, fun E hE hSE =>
    hmin E (mem_filter.2 ⟨hE, hSE⟩)⟩

omit [Fintype X] in
/-- **Splits from quartets.** In a rooted binary tree on `C ⊇ Y`, if every quartet `ab|cd` with
`a, b ∈ S` and `c, d ∈ Y - S` is separated by a cluster, some cluster restricts to `S` or to `Y - S`
on `Y`. -/
theorem exists_hasSplit_of_qSep {𝒞 R : Finset (Finset X)} {C Y S : Finset X}
    (hR : IsBinaryClusterTree 𝒞 C R) (hY : Y ⊆ C) (hSY : S ⊆ Y) (hS : 2 ≤ S.card)
    (hS' : 2 ≤ (Y \ S).card)
    (hq : ∀ a b c d, a ∈ S → b ∈ S → c ∈ Y \ S → d ∈ Y \ S → a ≠ b → c ≠ d → QSep R a b c d) :
    ∃ D ∈ R, D ∩ Y = S ∨ D ∩ Y = Y \ S := by
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hS'ne : (Y \ S).Nonempty := card_pos.1 (by omega)
  have hYS : Y \ (Y \ S) = S := Finset.sdiff_sdiff_eq_self hSY
  obtain ⟨D, hD, hSD, hmin⟩ := exists_min_cluster hR hY hSY
  obtain ⟨D', hD', hSD', hmin'⟩ := exists_min_cluster hR hY (sdiff_subset : Y \ S ⊆ Y)
  by_cases h1 : D ∩ Y = S
  · exact ⟨D, hD, Or.inl h1⟩
  by_cases h2 : D' ∩ Y = Y \ S
  · exact ⟨D', hD', Or.inr h2⟩
  exfalso
  obtain ⟨D₁, hD₁, -, hYD₁, b, hbS, hbD₁⟩ := exists_cluster_of_min hR hSY hSne hq hD hSD hmin h1
  have hq' : ∀ a b c d, a ∈ Y \ S → b ∈ Y \ S → c ∈ Y \ (Y \ S) → d ∈ Y \ (Y \ S) → a ≠ b →
      c ≠ d → QSep R a b c d := by
    intro a b c d ha hb hc hd hab hcd
    rw [hYS] at hc hd
    exact (hq c d a b hc hd ha hb hcd hab).symm
  obtain ⟨D'₁, hD'₁, hsub, hSD'₁, -⟩ :=
    exists_cluster_of_min hR sdiff_subset hS'ne hq' hD' hSD' hmin' h2
  rw [hYS] at hSD'₁
  -- `D' ⊆ D₁` on `Y`
  have hD'D₁ : D' ∩ Y ⊆ D₁ ∩ Y := by
    obtain ⟨y, hy⟩ := hS'ne
    rcases hR.laminar D' hD' D₁ hD₁ with h | h | h
    · exact inter_subset_inter_right h
    · have hle := hmin' D₁ hD₁ hYD₁
      have := eq_of_subset_of_card_le (inter_subset_inter_right h) hle
      rw [this]
    · exact absurd (hYD₁ hy) (disjoint_left.1 h (hSD' hy))
  exact hbD₁ (mem_inter.1 (hD'D₁ (hsub (mem_inter.2 ⟨hSD'₁ hbS, hSY hbS⟩)))).1

omit [Fintype X] in
/-- **Splits from quartets**, with the quartet trees of the collection. -/
theorem exists_hasSplit_of_forall_displays {𝒞 R : Finset (Finset X)} {C Y S : Finset X}
    (hR : IsBinaryClusterTree 𝒞 C R) (hY : Y ⊆ C) (hSY : S ⊆ Y) (hS : 2 ≤ S.card)
    (hS' : 2 ≤ (Y \ S).card)
    (hq : ∀ a b c d (h : ({a, b, c, d} : Finset X).card = 4), a ∈ S → b ∈ S → c ∈ Y \ S →
      d ∈ Y \ S → Displays R (quartetTree a b c d h)) :
    ∃ D ∈ R, D ∩ Y = S ∨ D ∩ Y = Y \ S := by
  refine exists_hasSplit_of_qSep hR hY hSY hS hS' fun a b c d ha hb hc hd hab hcd => ?_
  have hac : a ≠ c := fun h => (mem_sdiff.1 hc).2 (h ▸ ha)
  have had : a ≠ d := fun h => (mem_sdiff.1 hd).2 (h ▸ ha)
  have hbc : b ≠ c := fun h => (mem_sdiff.1 hc).2 (h ▸ hb)
  have hbd : b ≠ d := fun h => (mem_sdiff.1 hd).2 (h ▸ hb)
  have h4 := card_four_of_ne hab hac had hbc hbd hcd
  exact (displays_quartetTree_iff h4).1 (hq a b c d h4 ha hb hc hd)

omit [Fintype X] in
/-- **Transfer of splits.** If a rooted binary tree `R₁` on `C₁ ⊇ Y` displays every quartet tree on
`Y` that a family `R₂` displays, every split `S | Y - S` of `Y` (both sides nonempty) given by a
cluster of `R₂` is given by a cluster of `R₁`. -/
theorem exists_hasSplit_of_displays_imp {𝒞 R₁ R₂ : Finset (Finset X)} {C₁ Y S : Finset X}
    (hR₁ : IsBinaryClusterTree 𝒞 C₁ R₁) (hY : Y ⊆ C₁)
    (himp : ∀ s : QuartetTree X, s.taxa ⊆ Y → Displays R₂ s → Displays R₁ s) (hSY : S ⊆ Y)
    (hS : S.Nonempty) (hS' : (Y \ S).Nonempty) (h₂ : ∃ D ∈ R₂, D ∩ Y = S ∨ D ∩ Y = Y \ S) :
    ∃ D ∈ R₁, D ∩ Y = S ∨ D ∩ Y = Y \ S := by
  by_cases h1 : S.card = 1
  · obtain ⟨y, rfl⟩ := card_eq_one.1 h1
    have hy : y ∈ Y := hSY (mem_singleton_self y)
    exact ⟨{y}, hR₁.singleton_mem y (hY hy), Or.inl (by
      rw [inter_comm, inter_singleton_of_mem hy])⟩
  by_cases h1' : (Y \ S).card = 1
  · obtain ⟨y, hy⟩ := card_eq_one.1 h1'
    have hy' : y ∈ Y := (mem_sdiff.1 (hy ▸ mem_singleton_self y : y ∈ Y \ S)).1
    exact ⟨{y}, hR₁.singleton_mem y (hY hy'), Or.inr (by
      rw [hy, inter_comm, inter_singleton_of_mem hy'])⟩
  have hS2 : 2 ≤ S.card := by have := card_pos.2 hS; omega
  have hS'2 : 2 ≤ (Y \ S).card := by have := card_pos.2 hS'; omega
  obtain ⟨D, hD, hDS⟩ := h₂
  refine exists_hasSplit_of_forall_displays hR₁ hY hSY hS2 hS'2 fun a b c d h ha hb hc hd => ?_
  have hq : (quartetTree a b c d h).taxa ⊆ Y := by
    rw [quartetTree_taxa]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hSY ha, hSY hb, (mem_sdiff.1 hc).1, (mem_sdiff.1 hd).1]
  refine himp _ hq ((displays_quartetTree_iff h).2 ⟨D, hD, ?_⟩)
  have hmem : ∀ x ∈ Y, (x ∈ D ↔ x ∈ D ∩ Y) := fun x hx => by simp [hx]
  rcases hDS with hDS | hDS
  · left
    refine ⟨(hmem a (hSY ha)).2 (hDS ▸ ha), (hmem b (hSY hb)).2 (hDS ▸ hb), fun h' => ?_,
      fun h' => ?_⟩
    · have := (hmem c (mem_sdiff.1 hc).1).1 h'
      rw [hDS] at this
      exact (mem_sdiff.1 hc).2 this
    · have := (hmem d (mem_sdiff.1 hd).1).1 h'
      rw [hDS] at this
      exact (mem_sdiff.1 hd).2 this
  · right
    refine ⟨(hmem c (mem_sdiff.1 hc).1).2 (hDS ▸ hc), (hmem d (mem_sdiff.1 hd).1).2 (hDS ▸ hd),
      fun h' => ?_, fun h' => ?_⟩
    · have := (hmem a (hSY ha)).1 h'
      rw [hDS] at this
      exact (mem_sdiff.1 this).2 ha
    · have := (hmem b (hSY hb)).1 h'
      rw [hDS] at this
      exact (mem_sdiff.1 this).2 hb

/-! ### Placements -/

omit [Fintype X] in
/-- The clusters of the placement of `i` above the node `U` of `R`: `{i}`, `U`, the clusters `V`
of `R` not containing `U`, and `V ∪ {i}` for the clusters `V` of `R` containing `U`. -/
theorem mem_place {R : Finset (Finset X)} {U : Finset X} {i : X} {K : Finset X} :
    K ∈ place R U i ↔
      K = {i} ∨ K = U ∨ ∃ V ∈ R, (U ⊆ V ∧ K = insert i V) ∨ (¬ U ⊆ V ∧ K = V) := by
  unfold place
  simp only [mem_insert, mem_image]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨V, hV, rfl⟩
    refine ⟨V, hV, ?_⟩
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · rintro ⟨V, hV, ⟨h, hK⟩ | ⟨h, hK⟩⟩ <;> exact ⟨V, hV, by simp [h, hK]⟩

omit [Fintype X] in
theorem singleton_mem_place (R : Finset (Finset X)) (U : Finset X) (i : X) :
    {i} ∈ place R U i := mem_place.2 (Or.inl rfl)

omit [Fintype X] in
theorem self_mem_place (R : Finset (Finset X)) (U : Finset X) (i : X) : U ∈ place R U i :=
  mem_place.2 (Or.inr (Or.inl rfl))

omit [Fintype X] in
theorem insert_mem_place {R : Finset (Finset X)} {U V : Finset X} (i : X) (hV : V ∈ R)
    (h : U ⊆ V) : insert i V ∈ place R U i :=
  mem_place.2 (Or.inr (Or.inr ⟨V, hV, Or.inl ⟨h, rfl⟩⟩))

omit [Fintype X] in
theorem mem_place_of_not_subset {R : Finset (Finset X)} {U V : Finset X} (i : X) (hV : V ∈ R)
    (h : ¬ U ⊆ V) : V ∈ place R U i :=
  mem_place.2 (Or.inr (Or.inr ⟨V, hV, Or.inr ⟨h, rfl⟩⟩))

/-- `Place` reports the node above which the new species hangs: the sibling of `{i}` in
`place R U i` is `U`. -/
theorem attachNode_place {𝒞 R : Finset (Finset X)} {LS U : Finset X} {i : X}
    (hR : IsBinaryClusterTree 𝒞 LS R) (hU : U ∈ R) (hi : i ∉ LS) :
    attachNode (place R U i) {i} = U := by
  have hiU : i ∉ U := fun h => hi (hR.subset U hU h)
  have hUne := hR.nonempty U hU
  have hmem : insert i U ∈ (place R U i).filter fun V => {i} ⊂ V := by
    refine mem_filter.2 ⟨insert_mem_place i hU Subset.rfl, ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨singleton_subset_iff.2 (mem_insert_self _ _), fun h => ?_⟩
    obtain ⟨u, hu⟩ := hUne
    have : u ∈ ({i} : Finset X) := h ▸ mem_insert_of_mem hu
    rw [mem_singleton] at this
    exact hiU (this ▸ hu)
  have hinf : ((place R U i).filter fun V => {i} ⊂ V).inf id = insert i U := by
    refine le_antisymm (Finset.inf_le (f := id) hmem) (Finset.le_inf fun V hV => ?_)
    obtain ⟨hV, hiV⟩ := mem_filter.1 hV
    rcases mem_place.1 hV with rfl | rfl | ⟨W, hW, ⟨hUW, hK⟩ | ⟨-, hK⟩⟩
    · exact absurd hiV (ssubset_irrefl _)
    · exact absurd (hiV.subset (mem_singleton_self i)) hiU
    · subst hK
      exact insert_subset_insert i hUW
    · subst hK
      exact absurd (hiV.subset (mem_singleton_self i)) fun h => hi (hR.subset _ hW h)
  unfold attachNode
  rw [hinf, insert_sdiff_of_mem _ (mem_singleton_self i), sdiff_singleton_eq_erase,
    erase_eq_of_notMem hiU]

/-- The children of the root of a rooted binary tree on at least two species: two disjoint clusters
covering it. -/
theorem childClusters_root {𝒞 R : Finset (Finset X)} {C : Finset X}
    (hR : IsBinaryClusterTree 𝒞 C R) (hC : 2 ≤ C.card) :
    ∃ A ∈ R, ∃ B ∈ R, Disjoint A B ∧ A ∪ B = C ∧ childClusters R C = {A, B} ∧
      ∀ V ∈ R, V ≠ C → V ⊆ A ∨ V ⊆ B := by
  cases hR with
  | leaf x => simp at hC
  | @node A B RA RB _ _ hAB hRA hRB =>
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hAT : A ⊂ A ∪ B := by
      obtain ⟨x, hx⟩ := hBne
      exact (Finset.ssubset_iff_of_subset subset_union_left).2
        ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
    have hBT : B ⊂ A ∪ B := by
      obtain ⟨x, hx⟩ := hAne
      exact (Finset.ssubset_iff_of_subset subset_union_right).2
        ⟨x, mem_union_left _ hx, fun hxB => disjoint_left.1 hAB hx hxB⟩
    have hAm : A ∈ insert (A ∪ B) (RA ∪ RB) := mem_insert_of_mem (mem_union_left _ hRA.self_mem)
    have hBm : B ∈ insert (A ∪ B) (RA ∪ RB) := mem_insert_of_mem (mem_union_right _ hRB.self_mem)
    refine ⟨A, hAm, B, hBm, hAB, rfl, ?_, fun V hV hVC => ?_⟩
    swap
    · rcases mem_insert.1 hV with rfl | hV
      · exact absurd rfl hVC
      · rcases mem_union.1 hV with hV | hV
        · exact Or.inl (hRA.subset V hV)
        · exact Or.inr (hRB.subset V hV)
    ext V
    rw [mem_childClusters]
    constructor
    · rintro ⟨hV, hVT, hmax⟩
      rcases mem_insert.1 hV with rfl | hV
      · exact absurd hVT (ssubset_irrefl _)
      · rcases mem_union.1 hV with hV | hV
        · have hVA : V = A := by
            by_contra hne
            exact hmax A hAm ((hRA.subset V hV).ssubset_of_ne hne) hAT
          simp [hVA]
        · have hVB : V = B := by
            by_contra hne
            exact hmax B hBm ((hRB.subset V hV).ssubset_of_ne hne) hBT
          simp [hVB]
    · intro hV
      rcases mem_insert.1 hV with rfl | hV
      · refine ⟨hAm, hAT, fun W hW hVW hWT => ?_⟩
        rcases mem_insert.1 hW with rfl | hW
        · exact ssubset_irrefl _ hWT
        · rcases mem_union.1 hW with hW | hW
          · exact not_subset_of_ssubset hVW (hRA.subset W hW)
          · obtain ⟨x, hx⟩ := hAne
            exact disjoint_left.1 hAB hx (hRB.subset W hW (hVW.subset hx))
      · rw [mem_singleton] at hV
        subst hV
        refine ⟨hBm, hBT, fun W hW hVW hWT => ?_⟩
        rcases mem_insert.1 hW with rfl | hW
        · exact ssubset_irrefl _ hWT
        · rcases mem_union.1 hW with hW | hW
          · obtain ⟨x, hx⟩ := hBne
            exact disjoint_left.1 hAB (hRA.subset W hW (hVW.subset hx)) hx
          · exact not_subset_of_ssubset hVW (hRB.subset W hW)

/-- Two disjoint clusters of a rooted binary tree covering its species are the children of the
root. -/
theorem eq_childClusters_root {𝒞 R : Finset (Finset X)} {C : Finset X}
    (hR : IsBinaryClusterTree 𝒞 C R) {V₁ V₂ : Finset X} (h₁ : V₁ ∈ R) (h₂ : V₂ ∈ R)
    (hd : Disjoint V₁ V₂) (hu : V₁ ∪ V₂ = C) : childClusters R C = {V₁, V₂} := by
  have hne₁ := hR.nonempty V₁ h₁
  have hne₂ := hR.nonempty V₂ h₂
  have hC : 2 ≤ C.card := by
    rw [← hu, card_union_of_disjoint hd]
    have := card_pos.2 hne₁
    have := card_pos.2 hne₂
    omega
  obtain ⟨A, hA, B, hB, hAB, hABC, hch, hside⟩ := childClusters_root hR hC
  rw [hch]
  have hAne := hR.nonempty A hA
  have hBne := hR.nonempty B hB
  have hV₁C : V₁ ≠ C := fun h => by
    obtain ⟨x, hx⟩ := hne₂
    exact disjoint_left.1 hd (h ▸ hu ▸ mem_union_right _ hx) hx
  have hV₂C : V₂ ≠ C := fun h => by
    obtain ⟨x, hx⟩ := hne₁
    exact disjoint_left.1 hd hx (h ▸ hu ▸ mem_union_left _ hx)
  have hpart : ∀ W₁ W₂ : Finset X, W₁ ⊆ A → W₂ ⊆ B → W₁ ∪ W₂ = A ∪ B → W₁ = A ∧ W₂ = B := by
    intro W₁ W₂ h₁ h₂ h
    refine ⟨Subset.antisymm h₁ fun x hx => ?_, Subset.antisymm h₂ fun x hx => ?_⟩
    · have : x ∈ W₁ ∪ W₂ := h ▸ mem_union_left _ hx
      rcases mem_union.1 this with h' | h'
      · exact h'
      · exact absurd (h₂ h') (disjoint_left.1 hAB hx)
    · have : x ∈ W₁ ∪ W₂ := h ▸ mem_union_right _ hx
      rcases mem_union.1 this with h' | h'
      · exact absurd (h₁ h') (disjoint_right.1 hAB hx)
      · exact h'
  have hu' : V₁ ∪ V₂ = A ∪ B := hu.trans hABC.symm
  rcases hside V₁ h₁ hV₁C with h₁A | h₁B <;> rcases hside V₂ h₂ hV₂C with h₂A | h₂B
  · obtain ⟨y, hy⟩ := hBne
    have : y ∈ V₁ ∪ V₂ := hu' ▸ mem_union_right _ hy
    rcases mem_union.1 this with h | h
    · exact absurd (h₁A h) (disjoint_right.1 hAB hy)
    · exact absurd (h₂A h) (disjoint_right.1 hAB hy)
  · obtain ⟨rfl, rfl⟩ := hpart V₁ V₂ h₁A h₂B hu'
    rfl
  · obtain ⟨rfl, rfl⟩ := hpart V₂ V₁ h₂A h₁B (by rw [union_comm]; exact hu')
    exact pair_comm _ _
  · obtain ⟨y, hy⟩ := hAne
    have : y ∈ V₁ ∪ V₂ := hu' ▸ mem_union_left _ hy
    rcases mem_union.1 this with h | h
    · exact absurd (h₁B h) (disjoint_left.1 hAB hy)
    · exact absurd (h₂B h) (disjoint_left.1 hAB hy)

end Wastral
