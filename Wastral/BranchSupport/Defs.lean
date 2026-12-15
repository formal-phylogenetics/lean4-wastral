module

public import Wastral.Score.Defs
public import Phylogenetics.Tree.Splits
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Branch support: the normalized quartet counts and localPP

Zhang, Mirarab 2022, Material and Methods, "Branch Support", and the Discussion.

Removing an internal branch `e` of a binary species tree and its four adjacent branches leaves a
quadripartition `A|B|C|D` of the species, with `(A ∪ B)|(C ∪ D)` the bipartition of `e`
(`IsQuadripartitionAt`). Every `(a, b, c, d) ∈ A × B × C × D` gives a quartet tree `ab|cd` whose
internal branch is `e` (`quadripartition_quartet`).

For the gene trees `𝒢` with a leaf in each of `A`, `B`, `C`, `D` (`genesAround`), equation (7)
defines the normalized quartet count of `e`,
`x₁ = ∑_G n_G / sqrt((1/|𝒢|) ∑_G N_G²)`, where `n_G = ∑_{A×B×C×D} w_G(ab|cd)` and
`N_G = ∑_{A×B×C×D} (w_G(ab|cd) + w_G(ac|bd) + w_G(ad|bc))` (`normalizedCount`, `x1`); `x₂`, `x₃`
are the counts of `(A ∪ C)|(B ∪ D)` and `(A ∪ D)|(B ∪ C)`. The definition of Sayyari and Mirarab
(2016) is `∑_G n_G / N_G` (`perGeneNormalizedCount`). The localPP support of `e` is
`h(x₁) / (h(x₁) + h(x₂) + h(x₃))` with
`h(x) = 2^x B(x + 1, x₁ + x₂ + x₃ - x + 2λ)(1 - I_{1/3}(x + 1, x₁ + x₂ + x₃ - x + 2λ))`
(`localPP`), `B` the beta function, `I` the regularized incomplete beta function and `λ` the birth
rate of the Yule prior (default `1/2`).

## Main statements

* `quadripartition_quartet` (`bs:quadripartition`).
* `x1_unweighted` (`bs:reduce`): with all weights `1`, (7) is (8).
* `normalizedCount_eq_perGene_of_const`, `x1_unweighted_eq_perGene` (`bs:identical`): without
  missing data, (8) agrees with the definition of Sayyari and Mirarab.
* `normalizedCount_eq_perGene_iff` (`bs:only-when`).
* `perGeneNormalizedCount_votes` (`bs:old-votes`), `normalizedCount_votes` (`bs:new-votes`).
* `totalVote_le_card` (`disc:localpp-decrease`, the part about counts; the localPP itself is in
  `Wastral.BranchSupport.LocalPP`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The quadripartition around an internal branch -/

/-- `A|B|C|D` is the quadripartition at the edge with sides `U`, `Uᶜ` of the unrooted tree `T`
(given by the sides of its splits): `A`, `B` are the sides, away from the edge, of the two edges
adjacent to it on the side `U`, which partition `U`, and `C`, `D` those on the side `Uᶜ`. -/
def IsQuadripartitionAt (T : Finset (Finset X)) (U A B C D : Finset X) : Prop :=
  U ∈ T ∧ A ∈ T ∧ B ∈ T ∧ C ∈ T ∧ D ∈ T ∧ Disjoint A B ∧ A ∪ B = U ∧ Disjoint C D ∧
    C ∪ D = Uᶜ

/-- In a binary rooting, a cluster with at least two taxa is the union of two disjoint clusters
strictly inside it, one of them any given child. -/
theorem exists_sibling {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ #A → #(childClusters H A) = 2) {A B : Finset X} (hA : A ∈ H)
    (h2 : 2 ≤ #A) (hB : B ∈ childClusters H A) :
    ∃ C ∈ childClusters H A, Disjoint B C ∧ B ∪ C = A := by
  obtain ⟨x, y, hxy, hch⟩ := card_eq_two.1 (hbin A hA h2)
  have hsup := hH.sup_childClusters h2
  rw [hch] at hsup hB
  rw [hch]
  rcases mem_insert.1 hB with rfl | hB
  · refine ⟨y, by simp, hH.disjoint_of_mem_childClusters (A := A) (by rw [hch]; simp)
      (by rw [hch]; simp) hxy, ?_⟩
    simpa using hsup
  · rw [mem_singleton] at hB
    subst hB
    refine ⟨x, by simp, hH.disjoint_of_mem_childClusters (A := A) (by rw [hch]; simp)
      (by rw [hch]; simp) (Ne.symm hxy), ?_⟩
    rw [union_comm]
    simpa using hsup

/-- In a binary rooting, a cluster with at least two taxa is the union of two disjoint clusters
strictly inside it. -/
theorem exists_children {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ #A → #(childClusters H A) = 2) {A : Finset X} (hA : A ∈ H)
    (h2 : 2 ≤ #A) : ∃ B ∈ childClusters H A, ∃ C ∈ childClusters H A, Disjoint B C ∧ B ∪ C = A := by
  obtain ⟨x, hx⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨B, hB, -⟩ := hH.exists_mem_childClusters h2 hx
  obtain ⟨C, hC, h⟩ := exists_sibling hH hbin hA h2 hB
  exact ⟨B, hB, C, hC, h⟩

/-- Every internal edge of a binary tree has a quadripartition. -/
theorem exists_isQuadripartitionAt {T : Finset (Finset X)} (hT : IsBinaryTree T) {U : Finset X}
    (hU : U ∈ internalSides T) : ∃ A B C D, IsQuadripartitionAt T U A B C D := by
  obtain ⟨hUT, hU2, hUc2⟩ := mem_filter.1 hU
  obtain ⟨H, hH, rfl, hbin⟩ := hT
  -- a member of `H` other than `univ` is a side of the unrooted tree
  have hmem : ∀ V ∈ H, V ≠ univ → V ∈ unroot H := fun V hV hVu => mem_unroot.2 (Or.inl ⟨hV, hVu⟩)
  have hchild : ∀ {A B : Finset X}, B ∈ childClusters H A → B ∈ unroot H := fun hB =>
    hmem _ (mem_childClusters.1 hB).1 fun e =>
      not_subset_of_ssubset (mem_childClusters.1 hB).2.1 (e ▸ subset_univ _)
  -- the quadripartition at a cluster `V` of the rooting
  have key : ∀ V ∈ H, V ≠ univ → 2 ≤ #V → 2 ≤ #Vᶜ →
      ∃ A B C D, IsQuadripartitionAt (unroot H) V A B C D := by
    intro V hV hVu hV2 hVc2
    obtain ⟨A, hA, B, hB, hAB, hABV⟩ := exists_children hH hbin hV hV2
    -- the parent `P = V ∪ S` of `V`, with `S` the sibling of `V`
    have hPH := hH.parentCluster_mem hV hVu
    have hVP := hH.ssubset_parentCluster hV hVu
    have hch := hH.mem_childClusters_parentCluster hV hVu
    generalize parentCluster H V = P at hPH hVP hch
    have hP2 : 2 ≤ #P := hV2.trans (card_lt_card hVP).le
    obtain ⟨S, hS, hVS, hVSP⟩ := exists_sibling hH hbin hPH hP2 hch
    by_cases hPu : P = univ
    · -- `S` is the complement of `V`: its children are `C` and `D`
      have hSc : S = Vᶜ := by
        ext x
        rw [mem_compl]
        constructor
        · exact fun hx hxV => disjoint_left.1 hVS hxV hx
        · intro hx
          have : x ∈ V ∪ S := by rw [hVSP, hPu]; exact mem_univ x
          exact (mem_union.1 this).resolve_left hx
      have hS2 : 2 ≤ #S := hSc ▸ hVc2
      obtain ⟨C, hC, D, hD, hCD, hCDS⟩ :=
        exists_children hH hbin (mem_childClusters.1 hS).1 hS2
      exact ⟨A, B, C, D, mem_unroot.2 (Or.inl ⟨hV, hVu⟩), hchild hA, hchild hB, hchild hC,
        hchild hD, hAB, hABV, hCD, hCDS.trans hSc⟩
    · -- the other side of `V` is `S` and the complement of `P`
      refine ⟨A, B, S, Pᶜ, mem_unroot.2 (Or.inl ⟨hV, hVu⟩), hchild hA, hchild hB, hchild hS,
        mem_unroot.2 (Or.inr ⟨by rwa [compl_compl], by rwa [compl_compl]⟩), hAB, hABV,
        disjoint_left.2 fun x hxS hxP => mem_compl.1 hxP (hVSP ▸ mem_union_right _ hxS), ?_⟩
      ext x
      simp only [mem_union, mem_compl]
      constructor
      · rintro (hx | hx) hxV
        · exact disjoint_left.1 hVS hxV hx
        · exact hx (hVP.subset hxV)
      · intro hx
        by_cases hxP : x ∈ P
        · rw [← hVSP] at hxP
          exact Or.inl ((mem_union.1 hxP).resolve_left hx)
        · exact Or.inr hxP
  rcases mem_unroot.1 hUT with ⟨hUH, hUu⟩ | ⟨hUH, hUu⟩
  · exact key U hUH hUu hU2 hUc2
  · obtain ⟨A, B, C, D, -, hA, hB, hC, hD, hAB, hABU, hCD, hCDU⟩ :=
      key Uᶜ hUH hUu hUc2 (by rwa [compl_compl])
    rw [compl_compl] at hCDU
    exact ⟨C, D, A, B, hUT, hC, hD, hA, hB, hCD, hCDU, hAB, hABU⟩

/-- A side `V` of an unrooted tree containing `a ∈ A`, `b ∈ B` and neither `c ∈ C` nor `d ∈ D`,
for sides `A`, `B` partitioning `U` and `C`, `D` partitioning `Uᶜ`, is `U`. -/
theorem eq_of_quadripartition {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {U A B C D V : Finset X} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (hD : D ∈ T)
    (hAB : Disjoint A B) (hABU : A ∪ B = U) (hCD : Disjoint C D) (hCDU : C ∪ D = Uᶜ)
    {a b c d : X} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D) (hV : V ∈ T)
    (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∉ V) (hdV : d ∉ V) : V = U := by
  have hAU : A ⊆ U := hABU ▸ subset_union_left
  have hBU : B ⊆ U := hABU ▸ subset_union_right
  have hCU : ∀ x ∈ C, x ∉ U := fun x hx => mem_compl.1 (hCDU ▸ mem_union_left _ hx)
  have hDU : ∀ x ∈ D, x ∉ U := fun x hx => mem_compl.1 (hCDU ▸ mem_union_right _ hx)
  -- `V` contains `A` and `B`
  have sub : ∀ {A' : Finset X} {a' b' : X}, A' ∈ T → A' ⊆ U → a' ∈ A' → a' ∈ V → b' ∈ V →
      b' ∉ A' → A' ⊆ V := by
    intro A' a' b' hA' hA'U ha' ha'V hb'V hb'A'
    rcases hT.compatible hV hA' with h | h | h | h
    · exact absurd (h hb'V) hb'A'
    · exact h
    · exact absurd ha' (disjoint_left.1 h ha'V)
    · have : c ∈ V ∪ A' := h ▸ mem_univ c
      rcases mem_union.1 this with h' | h'
      · exact absurd h' hcV
      · exact absurd (hA'U h') (hCU c hc)
  have hAV : A ⊆ V := sub hA hAU ha haV hbV (fun h => disjoint_left.1 hAB h hb)
  have hBV : B ⊆ V := sub hB hBU hb hbV haV (fun h => disjoint_left.1 hAB ha h)
  -- `V` misses `C` and `D`
  have dis : ∀ {C' : Finset X} {c' d' : X}, C' ∈ T → (∀ x ∈ C', x ∉ U) → c' ∈ C' → c' ∉ V →
      d' ∉ V → d' ∉ C' → Disjoint V C' := by
    intro C' c' d' hC' hC'U hc' hc'V hd'V hd'C'
    rcases hT.compatible hV hC' with h | h | h | h
    · exact absurd (hAU ha) (hC'U a (h haV))
    · exact absurd (h hc') hc'V
    · exact h
    · have : d' ∈ V ∪ C' := h ▸ mem_univ d'
      rcases mem_union.1 this with h' | h'
      · exact absurd h' hd'V
      · exact absurd h' hd'C'
  have hVC : Disjoint V C := dis hC hCU hc hcV hdV (fun h => disjoint_left.1 hCD h hd)
  have hVD : Disjoint V D := dis hD hDU hd hdV hcV (fun h => disjoint_left.1 hCD hc h)
  refine Subset.antisymm (fun x hx => ?_) (hABU ▸ union_subset hAV hBV)
  by_contra hxU
  have : x ∈ C ∪ D := hCDU ▸ mem_compl.2 hxU
  rcases mem_union.1 this with h | h
  · exact disjoint_left.1 hVC hx h
  · exact disjoint_left.1 hVD hx h

omit [Fintype X] in
/-- The trace of a set on four distinct taxa `{a, b, c, d}` is `{a, b}` exactly when the set
contains `a` and `b` and neither `c` nor `d`. -/
theorem inter_eq_pair_iff {V : Finset X} {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    V ∩ {a, b, c, d} = {a, b} ↔ a ∈ V ∧ b ∈ V ∧ c ∉ V ∧ d ∉ V := by
  constructor
  · intro h
    have hm : ∀ x, x ∈ V ∩ {a, b, c, d} ↔ x ∈ ({a, b} : Finset X) := fun x => by rw [h]
    simp only [mem_inter, mem_insert, mem_singleton] at hm
    refine ⟨((hm a).2 (Or.inl rfl)).1, ((hm b).2 (Or.inr rfl)).1, fun hc => ?_, fun hd => ?_⟩
    · rcases (hm c).1 ⟨hc, by simp⟩ with h' | h'
      · exact hac h'.symm
      · exact hbc h'.symm
    · rcases (hm d).1 ⟨hd, by simp⟩ with h' | h'
      · exact had h'.symm
      · exact hbd h'.symm
  · rintro ⟨ha, hb, hc, hd⟩
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx hc
      · exact absurd hx hd
    · rintro (rfl | rfl)
      · simp [ha]
      · simp [hb]

/-- **The quartets around a branch** (`bs:quadripartition`). Let `A|B|C|D` be the quadripartition
at the edge `e` with sides `U = A ∪ B` and `Uᶜ = C ∪ D` of a binary tree `T`. For every
`(a, b, c, d) ∈ A × B × C × D`, `T` displays the quartet tree `ab|cd`, and `e` is the only edge of
`T` separating `{a, b}` from `{c, d}`: the sides of `T` that meet `{a, b, c, d}` in `{a, b}` or in
`{c, d}` are `U` and `Uᶜ`. -/
theorem quadripartition_quartet {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {U A B C D : Finset X} (h : IsQuadripartitionAt T U A B C D) {a b c d : X} (ha : a ∈ A)
    (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D) :
    ∃ s : QuartetTree X, s.val = {{a, b}, {c, d}} ∧ Displays T s ∧
      ∀ V ∈ T, (V ∩ s.taxa ∈ s.val ↔ V = U ∨ V = Uᶜ) := by
  obtain ⟨hU, hA, hB, hC, hD, hAB, hABU, hCD, hCDU⟩ := h
  have hTu : IsUnrootedTree T := by
    obtain ⟨H, hH, rfl, -⟩ := hT
    exact ⟨H, hH, rfl⟩
  have haU : a ∈ U := hABU ▸ mem_union_left _ ha
  have hbU : b ∈ U := hABU ▸ mem_union_right _ hb
  have hcU : c ∉ U := mem_compl.1 (hCDU ▸ mem_union_left _ hc)
  have hdU : d ∉ U := mem_compl.1 (hCDU ▸ mem_union_right _ hd)
  have hab : a ≠ b := fun h => disjoint_left.1 hAB ha (h ▸ hb)
  have hcd : c ≠ d := fun h => disjoint_left.1 hCD hc (h ▸ hd)
  have hac : a ≠ c := fun h => hcU (h ▸ haU)
  have had : a ≠ d := fun h => hdU (h ▸ haU)
  have hbc : b ≠ c := fun h => hcU (h ▸ hbU)
  have hbd : b ≠ d := fun h => hdU (h ▸ hbU)
  have hcard : ({a, b, c, d} : Finset X).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
      card_pair hcd]
  have hq' : ({a, b, c, d} : Finset X) = {c, d, a, b} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  -- the traces on `{a, b, c, d}` that are cherries
  have hcherry : ∀ V : Finset X, V ∩ {a, b, c, d} ∈ ({{a, b}, {c, d}} : Finset (Finset X)) ↔
      (a ∈ V ∧ b ∈ V ∧ c ∉ V ∧ d ∉ V) ∨ (c ∈ V ∧ d ∈ V ∧ a ∉ V ∧ b ∉ V) := by
    intro V
    rw [mem_insert, mem_singleton, inter_eq_pair_iff hab hac had hbc hbd, hq',
      inter_eq_pair_iff hcd (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd)]
  refine ⟨quartetTree a b c d hcard, rfl, ⟨U, hU, ?_⟩, fun V hV => ?_⟩
  · rw [quartetTree_val, quartetTree_taxa, hcherry]
    exact Or.inl ⟨haU, hbU, hcU, hdU⟩
  · rw [quartetTree_val, quartetTree_taxa, hcherry]
    constructor
    · rintro (⟨haV, hbV, hcV, hdV⟩ | ⟨hcV, hdV, haV, hbV⟩)
      · exact Or.inl (eq_of_quadripartition hTu hA hB hC hD hAB hABU hCD hCDU ha hb hc hd hV haV
          hbV hcV hdV)
      · exact Or.inr (eq_of_quadripartition hTu hC hD hA hB hCD hCDU hAB
          (by rw [compl_compl, hABU]) hc hd ha hb hV hcV hdV haV hbV)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨haU, hbU, hcU, hdU⟩
      · exact Or.inr ⟨mem_compl.2 hcU, mem_compl.2 hdU, fun h => mem_compl.1 h haU,
          fun h => mem_compl.1 h hbU⟩

/-! ### The normalized quartet counts -/

/-- The weight `w(ab|cd)` of the quartet tree with cherries `{a, b}` and `{c, d}`; `0` when
`a, b, c, d` are not distinct. -/
def pairWeight (w : QuartetTree X → ℝ) (a b c d : X) : ℝ :=
  ∑ s : QuartetTree X, if s.val = {{a, b}, {c, d}} then w s else 0

/-- `∑_{(a, b, c, d) ∈ A × B × C × D} w(ab|cd)`: the weight of the quartets around the branch that
agree with `(A ∪ B)|(C ∪ D)`. -/
def quadWeight (w : QuartetTree X → ℝ) (A B C D : Finset X) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, pairWeight w a b c d

/-- `∑_{(a, b, c, d) ∈ A × B × C × D} (w(ab|cd) + w(ac|bd) + w(ad|bc))`: the weight of all the
quartets around the branch. -/
def quadTotal (w : QuartetTree X → ℝ) (A B C D : Finset X) : ℝ :=
  quadWeight w A B C D + quadWeight w A C B D + quadWeight w A D B C

/-- The normalized count `(∑_{g ∈ 𝒢} n_g) / sqrt((1/|𝒢|) ∑_{g ∈ 𝒢} N_g²)`, the form of equations
(7) and (8). -/
def normalizedCount {ι : Type*} (𝒢 : Finset ι) (n N : ι → ℝ) : ℝ :=
  (∑ g ∈ 𝒢, n g) / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2)

/-- The normalized count of Sayyari and Mirarab (2016), `∑_{g ∈ 𝒢} n_g / N_g`. -/
def perGeneNormalizedCount {ι : Type*} (𝒢 : Finset ι) (n N : ι → ℝ) : ℝ := ∑ g ∈ 𝒢, n g / N g

/-- The gene trees of `𝒢` with at least one leaf in each of `A`, `B`, `C`, `D`. -/
def genesAround {ι : Type*} (𝒢 : Finset ι) (G : ι → GeneTreeData X) (A B C D : Finset X) :
    Finset ι :=
  𝒢.filter fun g => (A ∩ (G g).leafSet).Nonempty ∧ (B ∩ (G g).leafSet).Nonempty ∧
    (C ∩ (G g).leafSet).Nonempty ∧ (D ∩ (G g).leafSet).Nonempty

/-- **Equation (7)** (`eq:7`): the normalized quartet count `x₁` of the branch with quadripartition
`A|B|C|D`, for the gene trees `G g`, `g ∈ 𝒢`, and a weighting `wt` (one of equations (2)-(5)).
The counts `x₂` and `x₃` of `(A ∪ C)|(B ∪ D)` and `(A ∪ D)|(B ∪ C)` are `x1 wt 𝒢 G A C B D` and
`x1 wt 𝒢 G A D B C`. -/
def x1 (wt : GeneTreeData X → QuartetTree X → ℝ) {ι : Type*} (𝒢 : Finset ι)
    (G : ι → GeneTreeData X) (A B C D : Finset X) : ℝ :=
  normalizedCount (genesAround 𝒢 G A B C D) (fun g => quadWeight (wt (G g)) A B C D)
    (fun g => quadTotal (wt (G g)) A B C D)

/-- `n_g`: the number of the quartets `(a, b, c, d) ∈ A × B × C × D` that the gene tree displays
as `ab|cd`, compatible with `(A ∪ B)|(C ∪ D)`. -/
def compatibleCount (G : GeneTreeData X) (A B C D : Finset X) : ℕ :=
  #((A ×ˢ B ×ˢ C ×ˢ D).filter fun x =>
    ∃ s : QuartetTree X, s.val = {{x.1, x.2.1}, {x.2.2.1, x.2.2.2}} ∧ G.Displays s)

/-- `N_g = |A ∩ L_g| × |B ∩ L_g| × |C ∩ L_g| × |D ∩ L_g|`: the number of the quartets around the
branch present in the gene tree. -/
def presentCount (G : GeneTreeData X) (A B C D : Finset X) : ℕ :=
  #(A ∩ G.leafSet) * #(B ∩ G.leafSet) * #(C ∩ G.leafSet) * #(D ∩ G.leafSet)

/-! ### Gene trees display one topology on four of their taxa -/

omit [Fintype X] in
/-- The clusters of a gene tree with distinct leaf labels are nested or disjoint. -/
theorem geneTree_clusters_laminar (t : GeneTree X) (ht : t.leaves.Nodup) :
    ∀ C ∈ t.clusters, ∀ D ∈ t.clusters, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  induction t with
  | leaf x =>
    intro C hC D hD
    simp only [GeneTree.clusters, mem_singleton] at hC hD
    subst hC hD
    exact Or.inl (Subset.refl _)
  | node l r ihl ihr =>
    simp only [GeneTree.leaves, List.nodup_append] at ht
    obtain ⟨hl, hr, hlr⟩ := ht
    have hdis : Disjoint l.leafSet r.leafSet := disjoint_left.2 fun x hxl hxr =>
      hlr x (GeneTree.mem_leafSet.1 hxl) x (GeneTree.mem_leafSet.1 hxr) rfl
    have hsub : ∀ C ∈ (GeneTree.node l r).clusters, C ⊆ l.leafSet ∪ r.leafSet := fun C hC =>
      GeneTree.leafSet_node l r ▸ GeneTree.subset_leafSet_of_mem_clusters hC
    intro C hC D hD
    have hD' := hsub D hD
    have hC' := hsub C hC
    simp only [GeneTree.clusters, mem_insert, mem_union] at hC hD
    rcases hC with rfl | hCl | hCr
    · exact Or.inr (Or.inl hD')
    · rcases hD with rfl | hDl | hDr
      · exact Or.inl hC'
      · exact ihl hl C hCl D hDl
      · exact Or.inr (Or.inr (hdis.mono (GeneTree.subset_leafSet_of_mem_clusters hCl)
          (GeneTree.subset_leafSet_of_mem_clusters hDr)))
    · rcases hD with rfl | hDl | hDr
      · exact Or.inl hC'
      · exact Or.inr (Or.inr (hdis.symm.mono (GeneTree.subset_leafSet_of_mem_clusters hCr)
          (GeneTree.subset_leafSet_of_mem_clusters hDl)))
      · exact ihr hr C hCr D hDr

omit [Fintype X] in
/-- A set with at least two taxa of a gene tree meets some cluster in exactly two taxa. -/
theorem geneTree_exists_cluster_card_inter (t : GeneTree X) :
    ∀ q : Finset X, 2 ≤ #(q ∩ t.leafSet) → ∃ C ∈ t.clusters, #(C ∩ q) = 2 := by
  induction t with
  | leaf x =>
    intro q hq
    rw [GeneTree.leafSet_leaf] at hq
    have := card_le_card (inter_subset_right : q ∩ {x} ⊆ {x})
    rw [card_singleton] at this
    omega
  | node l r ihl ihr =>
    intro q hq
    by_cases hl : 2 ≤ #(q ∩ l.leafSet)
    · obtain ⟨C, hC, h⟩ := ihl q hl
      exact ⟨C, by simp [GeneTree.clusters, hC], h⟩
    by_cases hr : 2 ≤ #(q ∩ r.leafSet)
    · obtain ⟨C, hC, h⟩ := ihr q hr
      exact ⟨C, by simp [GeneTree.clusters, hC], h⟩
    refine ⟨l.leafSet ∪ r.leafSet, by simp [GeneTree.clusters], ?_⟩
    rw [GeneTree.leafSet_node] at hq
    rw [inter_comm]
    have : #(q ∩ (l.leafSet ∪ r.leafSet)) ≤ #(q ∩ l.leafSet) + #(q ∩ r.leafSet) := by
      rw [inter_union_distrib_left]
      exact card_union_le _ _
    omega

omit [Fintype X] in
/-- A gene tree with distinct leaf labels displays at most one quartet tree on four taxa. -/
theorem GeneTreeData.displays_unique {G : GeneTreeData X} (hG : G.tree.leaves.Nodup)
    {s s' : QuartetTree X} (hs : G.Displays s) (hs' : G.Displays s') (h : s.taxa = s'.taxa) :
    s = s' := by
  obtain ⟨-, A, hA, hAs⟩ := hs
  obtain ⟨-, A', hA', hAs'⟩ := hs'
  rw [← h] at hAs'
  have hc := s.card_of_mem hAs
  have hc' := s'.card_of_mem hAs'
  have hq := s.card_taxa
  rcases geneTree_clusters_laminar G.tree hG A hA A' hA' with hsub | hsub | hdis
  · have : A ∩ s.taxa = A' ∩ s.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h hAs (this ▸ hAs')
  · have : A' ∩ s.taxa = A ∩ s.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h (this ▸ hAs) hAs'
  · have hsd := s.sdiff_mem hAs
    have : A' ∩ s.taxa = s.taxa \ (A ∩ s.taxa) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_inter.1 hx
        exact mem_sdiff.2 ⟨h2, fun h3 => disjoint_left.1 hdis (mem_inter.1 h3).1 h1⟩
      · rw [card_sdiff_of_subset inter_subset_right]; omega
    exact QuartetTree.eq_of_taxa_eq_of_mem h (this ▸ hsd) hAs'

/-- A gene tree displays a quartet tree on every set of four of its taxa. -/
theorem GeneTreeData.exists_displays (G : GeneTreeData X) {q : Finset X} (hq : #q = 4)
    (hqL : q ⊆ G.leafSet) : ∃ s ∈ treesOn q, G.Displays s := by
  obtain ⟨C, hC, h2⟩ := geneTree_exists_cluster_card_inter G.tree q
    (by rw [show G.tree.leafSet = G.leafSet from rfl, inter_eq_left.2 hqL, hq]; omega)
  refine ⟨quartetOfCherry q (C ∩ q) hq inter_subset_right h2, by simp [mem_treesOn], ?_, C, hC, ?_⟩
  · rw [quartetOfCherry_taxa]
    exact hqL
  · simp

omit [Fintype X] in
/-- The quartet trees with cherries `{a, b}`, `{a, c}`, `{a, d}` on four distinct taxa
`a, b, c, d` are distinct. -/
theorem quartetTree_three_ne {a b c d : X} (h1 : #({a, b, c, d} : Finset X) = 4)
    (h2 : #({a, c, b, d} : Finset X) = 4) (h3 : #({a, d, b, c} : Finset X) = 4) :
    quartetTree a b c d h1 ≠ quartetTree a c b d h2 ∧
      quartetTree a b c d h1 ≠ quartetTree a d b c h3 ∧
        quartetTree a c b d h2 ≠ quartetTree a d b c h3 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four h1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1' : ({a, b} : Finset X) ∈ (quartetTree a c b d h2).val := h ▸ (by simp)
    simp only [quartetTree_val, mem_insert, mem_singleton] at h1'
    rcases h1' with h1' | h1'
    · have : b ∈ ({a, c} : Finset X) := h1' ▸ (by simp)
      simp [Ne.symm hab, hbc] at this
    · have : a ∈ ({b, d} : Finset X) := h1' ▸ (by simp)
      simp [hab, had] at this
  · have h1' : ({a, b} : Finset X) ∈ (quartetTree a d b c h3).val := h ▸ (by simp)
    simp only [quartetTree_val, mem_insert, mem_singleton] at h1'
    rcases h1' with h1' | h1'
    · have : b ∈ ({a, d} : Finset X) := h1' ▸ (by simp)
      simp [Ne.symm hab, hbd] at this
    · have : a ∈ ({b, c} : Finset X) := h1' ▸ (by simp)
      simp [hab, hac] at this
  · have h1' : ({a, c} : Finset X) ∈ (quartetTree a d b c h3).val := h ▸ (by simp)
    simp only [quartetTree_val, mem_insert, mem_singleton] at h1'
    rcases h1' with h1' | h1'
    · have : c ∈ ({a, d} : Finset X) := h1' ▸ (by simp)
      simp [Ne.symm hac, hcd] at this
    · have : a ∈ ({b, c} : Finset X) := h1' ▸ (by simp)
      simp [hab, hac] at this

/-- The quartet trees with cherries `{a, b}`, `{a, c}`, `{a, d}` are the three quartet trees on
four distinct taxa `a, b, c, d`. -/
theorem treesOn_eq_three {a b c d : X} (h1 : #({a, b, c, d} : Finset X) = 4)
    (h2 : #({a, c, b, d} : Finset X) = 4) (h3 : #({a, d, b, c} : Finset X) = 4) :
    treesOn {a, b, c, d} =
      {quartetTree a b c d h1, quartetTree a c b d h2, quartetTree a d b c h3} := by
  obtain ⟨n12, n13, n23⟩ := quartetTree_three_ne h1 h2 h3
  have e2 : ({a, c, b, d} : Finset X) = {a, b, c, d} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  have e3 : ({a, d, b, c} : Finset X) = {a, b, c, d} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  refine (eq_of_subset_of_card_le (fun r hr => ?_) ?_).symm
  · rw [mem_treesOn]
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact quartetTree_taxa _ _ _ _ _
    · rw [quartetTree_taxa, e2]
    · rw [quartetTree_taxa, e3]
  · rw [card_treesOn h1, card_insert_of_notMem (by simp [n12, n13]), card_pair n23]

/-- **One topology per quartet**: a gene tree with distinct leaf labels displays exactly one of
`ab|cd`, `ac|bd`, `ad|bc` when `a, b, c, d` are taxa of it, and none otherwise. -/
theorem GeneTreeData.delta_add_delta_add_delta {G : GeneTreeData X} (hG : G.tree.leaves.Nodup)
    {a b c d : X} (h1 : #({a, b, c, d} : Finset X) = 4) (h2 : #({a, c, b, d} : Finset X) = 4)
    (h3 : #({a, d, b, c} : Finset X) = 4) :
    G.delta (quartetTree a b c d h1) + G.delta (quartetTree a c b d h2) +
        G.delta (quartetTree a d b c h3) =
      if ({a, b, c, d} : Finset X) ⊆ G.leafSet then 1 else 0 := by
  obtain ⟨n12, n13, n23⟩ := quartetTree_three_ne h1 h2 h3
  have hsum : G.delta (quartetTree a b c d h1) + G.delta (quartetTree a c b d h2) +
      G.delta (quartetTree a d b c h3) = ∑ s ∈ treesOn {a, b, c, d}, G.delta s := by
    rw [treesOn_eq_three h1 h2 h3, sum_insert (by simp [n12, n13]), sum_pair n23, add_assoc]
  rw [hsum]
  by_cases hL : ({a, b, c, d} : Finset X) ⊆ G.leafSet
  · obtain ⟨s₀, hs₀, hd₀⟩ := G.exists_displays h1 hL
    have hδ : ∀ s ∈ treesOn {a, b, c, d}, G.delta s = if s = s₀ then 1 else 0 := by
      intro s hs
      by_cases hs' : G.Displays s
      · have e := G.displays_unique hG hs' hd₀ (by rw [mem_treesOn.1 hs, mem_treesOn.1 hs₀])
        simp [GeneTreeData.delta, e, hd₀]
      · have e : s ≠ s₀ := fun h => hs' (h ▸ hd₀)
        simp [GeneTreeData.delta, hs', e]
    rw [sum_congr rfl hδ]
    simp [hs₀, hL]
  · rw [sum_eq_zero fun s hs => ?_]
    · simp [hL]
    · have : ¬ G.Displays s := fun h => hL (mem_treesOn.1 hs ▸ h.1)
      simp [GeneTreeData.delta, this]

omit [Fintype X] in
/-- Four pairwise distinct taxa form a set of four taxa. -/
theorem card_four_of_ne {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : #({a, b, c, d} : Finset X) = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
    card_pair hcd]

/-- On four distinct taxa, `pairWeight w a b c d` is the weight of the quartet tree `ab|cd`. -/
theorem pairWeight_eq (w : QuartetTree X → ℝ) {a b c d : X}
    (h : #({a, b, c, d} : Finset X) = 4) : pairWeight w a b c d = w (quartetTree a b c d h) := by
  unfold pairWeight
  rw [sum_eq_single (quartetTree a b c d h) (fun s _ hs => ?_) (fun h' => absurd (mem_univ _) h')]
  · simp
  · have : ¬ s.val = {{a, b}, {c, d}} := fun hv => hs (Subtype.ext hv)
    simp [this]

/-- The count `n_g` as a sum over the quartets around the branch. -/
theorem compatibleCount_eq_sum (G : GeneTreeData X) (A B C D : Finset X) :
    (compatibleCount G A B C D : ℝ) = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D,
      if ∃ s : QuartetTree X, s.val = {{a, b}, {c, d}} ∧ G.Displays s then (1 : ℝ) else 0 := by
  unfold compatibleCount
  rw [card_filter]
  push_cast
  simp only [sum_product]

omit [Fintype X] in
/-- The count `N_g` as a sum over the quartets around the branch. -/
theorem presentCount_eq_sum (G : GeneTreeData X) (A B C D : Finset X) :
    (presentCount G A B C D : ℝ) = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D,
      if ({a, b, c, d} : Finset X) ⊆ G.leafSet then (1 : ℝ) else 0 := by
  have hcard : ∀ E : Finset X,
      (#(E ∩ G.leafSet) : ℝ) = ∑ x ∈ E, if x ∈ G.leafSet then (1 : ℝ) else 0 := fun E => by
    rw [sum_boole, filter_mem_eq_inter]
  have e : ∀ a b c d : X, (if ({a, b, c, d} : Finset X) ⊆ G.leafSet then (1 : ℝ) else 0) =
      (if a ∈ G.leafSet then 1 else 0) * (if b ∈ G.leafSet then 1 else 0) *
        (if c ∈ G.leafSet then 1 else 0) * (if d ∈ G.leafSet then 1 else 0) := by
    intro a b c d
    simp only [insert_subset_iff, singleton_subset_iff]
    by_cases ha : a ∈ G.leafSet <;> by_cases hb : b ∈ G.leafSet <;>
      by_cases hc : c ∈ G.leafSet <;> by_cases hd : d ∈ G.leafSet <;> simp [ha, hb, hc, hd]
  unfold presentCount
  push_cast
  simp only [hcard, e, ← mul_sum, ← sum_mul]

/-- The total weight of the quartets around a branch, quartet by quartet. -/
theorem quadTotal_eq_sum (w : QuartetTree X → ℝ) (A B C D : Finset X) :
    quadTotal w A B C D = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D,
      (pairWeight w a b c d + pairWeight w a c b d + pairWeight w a d b c) := by
  have h2 : quadWeight w A C B D = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, pairWeight w a c b d :=
    sum_congr rfl fun a _ => sum_comm
  have h3 : quadWeight w A D B C = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, pairWeight w a d b c :=
    sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun b _ => sum_comm)
  rw [quadTotal, h2, h3, quadWeight]
  simp only [← sum_add_distrib]

/-- **All weights `1`** (`bs:reduce`; `eq:8`). For unweighted ASTRAL (weights (2)) and valid gene
trees, equation (7) becomes equation (8), `x₁ = ∑_g n_g / sqrt((1/|𝒢|) ∑_g N_g²)`, with `n_g`
the number of quartets around the branch compatible with `(A ∪ B)|(C ∪ D)` and `N_g` the number of
quartets around the branch present in the gene tree `g`. -/
theorem x1_unweighted {ι : Type*} (𝒢 : Finset ι) (G : ι → GeneTreeData X)
    (hG : ∀ g ∈ 𝒢, (G g).IsValid) {A B C D : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    x1 GeneTreeData.weightUnweighted 𝒢 G A B C D =
      normalizedCount (genesAround 𝒢 G A B C D) (fun g => (compatibleCount (G g) A B C D : ℝ))
        (fun g => (presentCount (G g) A B C D : ℝ)) := by
  have hdist : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, ∃ (h1 : #({a, b, c, d} : Finset X) = 4)
      (h2 : #({a, c, b, d} : Finset X) = 4) (h3 : #({a, d, b, c} : Finset X) = 4), True := by
    intro a ha b hb c hc d hd
    have hab : a ≠ b := fun h => disjoint_left.1 hAB ha (h ▸ hb)
    have hac : a ≠ c := fun h => disjoint_left.1 hAC ha (h ▸ hc)
    have had : a ≠ d := fun h => disjoint_left.1 hAD ha (h ▸ hd)
    have hbc : b ≠ c := fun h => disjoint_left.1 hBC hb (h ▸ hc)
    have hbd : b ≠ d := fun h => disjoint_left.1 hBD hb (h ▸ hd)
    have hcd : c ≠ d := fun h => disjoint_left.1 hCD hc (h ▸ hd)
    exact ⟨card_four_of_ne hab hac had hbc hbd hcd,
      card_four_of_ne hac hab had (Ne.symm hbc) hcd hbd,
      card_four_of_ne had hab hac (Ne.symm hbd) (Ne.symm hcd) hbc, trivial⟩
  -- `n_g` and `N_g` for each gene
  have h1 : ∀ g ∈ genesAround 𝒢 G A B C D,
      quadWeight (GeneTreeData.weightUnweighted (G g)) A B C D = compatibleCount (G g) A B C D := by
    intro g _
    rw [compatibleCount_eq_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
      sum_congr rfl fun d hd => ?_
    obtain ⟨h4, -, -, -⟩ := hdist a ha b hb c hc d hd
    rw [pairWeight_eq _ h4]
    have e : (∃ s : QuartetTree X, s.val = {{a, b}, {c, d}} ∧ (G g).Displays s) ↔
        (G g).Displays (quartetTree a b c d h4) :=
      ⟨fun ⟨s, hs, hd⟩ => (Subtype.ext hs : s = quartetTree a b c d h4) ▸ hd,
        fun h => ⟨_, rfl, h⟩⟩
    simp only [GeneTreeData.weightUnweighted, GeneTreeData.delta, e]
  have h2 : ∀ g ∈ genesAround 𝒢 G A B C D,
      quadTotal (GeneTreeData.weightUnweighted (G g)) A B C D = presentCount (G g) A B C D := by
    intro g hg
    rw [presentCount_eq_sum, quadTotal_eq_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
      sum_congr rfl fun d hd => ?_
    obtain ⟨h4, h4', h4'', -⟩ := hdist a ha b hb c hc d hd
    rw [pairWeight_eq _ h4, pairWeight_eq _ h4', pairWeight_eq _ h4'']
    exact (G g).delta_add_delta_add_delta (hG g (mem_filter.1 hg).1).nodup h4 h4' h4''
  unfold x1 normalizedCount
  rw [sum_congr rfl h1, sum_congr rfl fun g hg =>
    show quadTotal (GeneTreeData.weightUnweighted (G g)) A B C D ^ 2 =
      (presentCount (G g) A B C D : ℝ) ^ 2 by rw [h2 g hg]]

/-- **No missing data, counts** (`bs:identical`). When every gene has the same positive number
`N` of quartets around the branch, the normalized count (8) is the count of Sayyari and Mirarab,
`∑_g n_g / N_g`. -/
theorem normalizedCount_eq_perGene_of_const {ι : Type*} (𝒢 : Finset ι) (n N : ι → ℝ) {N₀ : ℝ}
    (hN : ∀ g ∈ 𝒢, N g = N₀) (hN₀ : 0 < N₀) :
    normalizedCount 𝒢 n N = perGeneNormalizedCount 𝒢 n N := by
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · simp [normalizedCount, perGeneNormalizedCount]
  · have hc : (0 : ℝ) < #𝒢 := by exact_mod_cast hne.card_pos
    have hs : ∑ g ∈ 𝒢, N g ^ 2 = #𝒢 * N₀ ^ 2 := by
      rw [sum_congr rfl (fun g hg => by rw [hN g hg]), sum_const, nsmul_eq_mul]
    simp only [normalizedCount, perGeneNormalizedCount]
    rw [hs, show 1 / (#𝒢 : ℝ) * (#𝒢 * N₀ ^ 2) = N₀ ^ 2 by field_simp, Real.sqrt_sq hN₀.le,
      sum_div]
    exact sum_congr rfl fun g hg => by rw [hN g hg]

/-- **No missing data** (`bs:identical`). "When all weights are set to 1, as in ASTRAL-III, the new
definition is identical to the original one in the absence of missing data": if every gene tree
has all the species of `A`, `B`, `C`, `D`, the count (7) with weights (2) is
`∑_g n_g / N_g`. -/
theorem x1_unweighted_eq_perGene {ι : Type*} (𝒢 : Finset ι) (G : ι → GeneTreeData X)
    (hG : ∀ g ∈ 𝒢, (G g).IsValid) {A B C D : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hfull : ∀ g ∈ 𝒢, A ∪ B ∪ C ∪ D ⊆ (G g).leafSet) :
    x1 GeneTreeData.weightUnweighted 𝒢 G A B C D =
      perGeneNormalizedCount (genesAround 𝒢 G A B C D)
        (fun g => (compatibleCount (G g) A B C D : ℝ))
        (fun g => (presentCount (G g) A B C D : ℝ)) := by
  rw [x1_unweighted 𝒢 G hG hAB hAC hAD hBC hBD hCD]
  rcases (genesAround 𝒢 G A B C D).eq_empty_or_nonempty with he | ⟨g₀, hg₀⟩
  · rw [he]
    simp [normalizedCount, perGeneNormalizedCount]
  -- every gene has all the `#A * #B * #C * #D` quartets around the branch
  have hconst : ∀ g ∈ genesAround 𝒢 G A B C D,
      (presentCount (G g) A B C D : ℝ) = #A * #B * #C * #D := by
    intro g hg
    have hL := hfull g (mem_filter.1 hg).1
    have hA : A ⊆ (G g).leafSet := fun x hx => hL (by simp [hx])
    have hB : B ⊆ (G g).leafSet := fun x hx => hL (by simp [hx])
    have hC : C ⊆ (G g).leafSet := fun x hx => hL (by simp [hx])
    have hD : D ⊆ (G g).leafSet := fun x hx => hL (by simp [hx])
    simp only [presentCount, inter_eq_left.2 hA, inter_eq_left.2 hB, inter_eq_left.2 hC,
      inter_eq_left.2 hD]
    push_cast
    ring
  obtain ⟨-, hA, hB, hC, hD⟩ := mem_filter.1 hg₀
  have hpos : (0 : ℝ) < #A * #B * #C * #D := by
    have := (hA.mono inter_subset_left).card_pos
    have := (hB.mono inter_subset_left).card_pos
    have := (hC.mono inter_subset_left).card_pos
    have := (hD.mono inter_subset_left).card_pos
    positivity
  exact normalizedCount_eq_perGene_of_const _ _ _ hconst hpos

/-- **Only when all `N_g` are equal** (`bs:only-when`). For positive numbers `N_g` of quartets
around the branch, the count (8) agrees with `∑_g n_g / N_g` for every count vector
`0 ≤ n_g ≤ N_g` exactly when all the `N_g` are equal. -/
theorem normalizedCount_eq_perGene_iff {ι : Type*} (𝒢 : Finset ι) (N : ι → ℝ)
    (hN : ∀ g ∈ 𝒢, 0 < N g) :
    (∀ n : ι → ℝ, (∀ g ∈ 𝒢, 0 ≤ n g ∧ n g ≤ N g) →
        normalizedCount 𝒢 n N = perGeneNormalizedCount 𝒢 n N) ↔
      ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, N g = N g' := by
  constructor
  · -- the count vector of a single gene: `N_g / sqrt((1/|𝒢|) ∑ N²) = 1`
    intro h
    have hr : ∀ g ∈ 𝒢, N g = Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) := by
      intro g hg
      have h1 := h (fun g' => if g' = g then N g else 0) fun g' _ => by
        split_ifs with h'
        · exact ⟨(hN g hg).le, h' ▸ le_rfl⟩
        · exact ⟨le_rfl, (hN g' ‹_›).le⟩
      have e : ∀ g' ∈ 𝒢, (if g' = g then N g else 0) / N g' = if g' = g then 1 else 0 := by
        intro g' _
        split_ifs with h'
        · rw [h', div_self (hN g hg).ne']
        · exact zero_div _
      simp only [normalizedCount, perGeneNormalizedCount] at h1
      rw [sum_congr rfl e] at h1
      simp only [sum_ite_eq', hg, ↓reduceIte] at h1
      by_cases hz : Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) = 0
      · rw [hz, div_zero] at h1
        exact absurd h1 zero_ne_one
      · exact (div_eq_one_iff_eq hz).1 h1
    intro g hg g' hg'
    rw [hr g hg, hr g' hg']
  · intro h n _
    rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · simp [normalizedCount, perGeneNormalizedCount]
    · exact normalizedCount_eq_perGene_of_const 𝒢 n N (fun g hg => h g hg g₀ hg₀) (hN g₀ hg₀)

/-- **Votes under the count of Sayyari and Mirarab** (`bs:old-votes`). Each gene votes `1`:
when the counts `n¹_g, n²_g, n³_g` of the three topologies add up to `N_g ≠ 0`,
`x₁ + x₂ + x₃ = |𝒢|`. -/
theorem perGeneNormalizedCount_votes {ι : Type*} (𝒢 : Finset ι) (n₁ n₂ n₃ N : ι → ℝ)
    (h : ∀ g ∈ 𝒢, n₁ g + n₂ g + n₃ g = N g) (hN : ∀ g ∈ 𝒢, N g ≠ 0) :
    perGeneNormalizedCount 𝒢 n₁ N + perGeneNormalizedCount 𝒢 n₂ N +
      perGeneNormalizedCount 𝒢 n₃ N = #𝒢 := by
  simp only [perGeneNormalizedCount, ← sum_add_distrib]
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_congr rfl fun g hg => ?_
  rw [← add_div, ← add_div, h g hg, div_self (hN g hg)]

/-- **Votes under the normalized count** (`bs:new-votes`). With (8) (or (7)), each gene votes in
proportion to its number (or weight) `N_g` of quartets around the branch: when the counts of the
three topologies add up to `N_g`, `x₁ + x₂ + x₃ = ∑_g N_g / sqrt((1/|𝒢|) ∑_g N_g²)`. -/
theorem normalizedCount_votes {ι : Type*} (𝒢 : Finset ι) (n₁ n₂ n₃ N : ι → ℝ)
    (h : ∀ g ∈ 𝒢, n₁ g + n₂ g + n₃ g = N g) :
    normalizedCount 𝒢 n₁ N + normalizedCount 𝒢 n₂ N + normalizedCount 𝒢 n₃ N =
      ∑ g ∈ 𝒢, N g / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) := by
  simp only [normalizedCount, ← add_div, ← sum_add_distrib, ← sum_div]
  congr 1
  exact sum_congr rfl h

/-- **The total vote decreases** (`disc:localpp-decrease`, the part about counts). The Discussion
says that "all else being equal, this change will decrease the localPP". What the counts show:
for positive numbers `N_g` of quartets around the branch, the total vote of the genes under (8),
`∑_g N_g / sqrt((1/|𝒢|) ∑_g N_g²)`, is at most their total vote `|𝒢|` under the count of Sayyari
and Mirarab, with equality exactly when all the `N_g` are equal. -/
theorem totalVote_le_card {ι : Type*} (𝒢 : Finset ι) (N : ι → ℝ) (hN : ∀ g ∈ 𝒢, 0 < N g) :
    ∑ g ∈ 𝒢, N g / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) ≤ #𝒢 ∧
      (∑ g ∈ 𝒢, N g / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) = #𝒢 ↔
        ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, N g = N g') := by
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < #𝒢 := by exact_mod_cast hne.card_pos
  obtain ⟨S1, hS1⟩ : ∃ S1, S1 = ∑ g ∈ 𝒢, N g := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = ∑ g ∈ 𝒢, N g ^ 2 := ⟨_, rfl⟩
  have hS1pos : 0 < S1 := hS1 ▸ sum_pos (fun g hg => hN g hg) hne
  have hS2pos : 0 < S2 := hS2 ▸ sum_pos (fun g hg => pow_pos (hN g hg) 2) hne
  rw [← hS2, ← sum_div, ← hS1]
  have hr : 0 < Real.sqrt (1 / (#𝒢 : ℝ) * S2) := Real.sqrt_pos.2 (by positivity)
  have hnr : ((#𝒢 : ℝ) * Real.sqrt (1 / (#𝒢 : ℝ) * S2)) ^ 2 = #𝒢 * S2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  -- `|𝒢| ∑ (|𝒢| N_g - ∑ N)² = |𝒢|² (|𝒢| ∑ N² - (∑ N)²)`: the Cauchy-Schwarz inequality
  have key : ∑ g ∈ 𝒢, ((#𝒢 : ℝ) * N g - S1) ^ 2 = #𝒢 * (#𝒢 * S2 - S1 ^ 2) := by
    calc ∑ g ∈ 𝒢, ((#𝒢 : ℝ) * N g - S1) ^ 2
        = ∑ g ∈ 𝒢, ((#𝒢 : ℝ) ^ 2 * N g ^ 2 - (2 * #𝒢 * S1) * N g + S1 ^ 2) :=
          sum_congr rfl fun g _ => by ring
      _ = (#𝒢 : ℝ) ^ 2 * S2 - 2 * #𝒢 * S1 * S1 + #𝒢 * S1 ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul,
            ← hS2, ← hS1]
      _ = #𝒢 * (#𝒢 * S2 - S1 ^ 2) := by ring
  have hsq : 0 ≤ ∑ g ∈ 𝒢, ((#𝒢 : ℝ) * N g - S1) ^ 2 := sum_nonneg fun g _ => sq_nonneg _
  have hCS : S1 ^ 2 ≤ #𝒢 * S2 := by nlinarith
  have hnr0 : 0 ≤ (#𝒢 : ℝ) * Real.sqrt (1 / (#𝒢 : ℝ) * S2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hr, ← pow_le_pow_iff_left₀ hS1pos.le hnr0 two_ne_zero, hnr]
    exact hCS
  · rw [div_eq_iff hr.ne', ← pow_left_inj₀ hS1pos.le hnr0 two_ne_zero, hnr]
    constructor
    · intro he g hg g' hg'
      have h0 : ∑ g ∈ 𝒢, ((#𝒢 : ℝ) * N g - S1) ^ 2 = 0 := by rw [key, ← he]; ring
      rw [sum_eq_zero_iff_of_nonneg fun g _ => sq_nonneg _] at h0
      have e1 := h0 g hg
      have e2 := h0 g' hg'
      rw [sq_eq_zero_iff, sub_eq_zero] at e1 e2
      exact mul_left_cancel₀ hn.ne' (e1.trans e2.symm)
    · intro h
      obtain ⟨g₀, hg₀⟩ := hne
      have hS : S1 = #𝒢 * N g₀ := by
        rw [hS1, sum_congr rfl fun g hg => h g hg g₀ hg₀, sum_const, nsmul_eq_mul]
      have hS' : S2 = #𝒢 * N g₀ ^ 2 := by
        rw [hS2, sum_congr rfl fun g hg => by rw [h g hg g₀ hg₀], sum_const, nsmul_eq_mul]
      rw [hS, hS']
      ring

/-! ### localPP -/

/-- The regularized incomplete beta function
`I_x(a, b) = (1 / B(a, b)) ∫_0^x t^{a-1} (1 - t)^{b-1} dt`. -/
def incBetaReg (x a b : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / ProbabilityTheory.beta a b

open MeasureTheory in
/-- For `a, b > 0` and `x ∈ [0, 1]`, `I_x(a, b)` is the distribution function of the beta law
`Beta(a, b)` at `x`. -/
theorem incBetaReg_eq_betaMeasure {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    incBetaReg x a b = (ProbabilityTheory.betaMeasure a b (Set.Iic x)).toReal := by
  obtain ⟨hx0, hx1⟩ := hx
  have hB := ProbabilityTheory.beta_pos ha hb
  have hpdf : ∀ t, 0 ≤ ProbabilityTheory.betaPDFReal a b t := by
    intro t
    unfold ProbabilityTheory.betaPDFReal
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h.1.le _))
        (Real.rpow_nonneg (by linarith [h.2]) _)
    · exact le_rfl
  -- the measure of `(-∞, x]` is the integral of the density over it
  have hmeas : (ProbabilityTheory.betaMeasure a b (Set.Iic x)).toReal =
      ∫ t in Set.Iic x, ProbabilityTheory.betaPDFReal a b t := by
    rw [ProbabilityTheory.betaMeasure, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpdf)
        (ProbabilityTheory.measurable_betaPDFReal a b).aestronglyMeasurable]
    rfl
  rw [hmeas, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    Set.Ioc_subset_Iic_self (fun t ht => ?_), integral_Ioc_eq_integral_Ioo]
  · unfold incBetaReg
    rw [intervalIntegral.integral_of_le hx0, integral_Ioc_eq_integral_Ioo, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [ProbabilityTheory.betaPDFReal, ht.1, ht.2.trans_le hx1, and_self, ↓reduceIte]
    ring
  · -- the density vanishes on `(-∞, 0]`
    obtain ⟨htx, ht0⟩ := ht
    have : ¬ 0 < t := fun h => ht0 ⟨h, htx⟩
    simp [ProbabilityTheory.betaPDFReal, this]

/-- The function `h(x) = 2^x B(x + 1, s - x + 2λ)(1 - I_{1/3}(x + 1, s - x + 2λ))` of localPP, with
`s = x₁ + x₂ + x₃` and `λ` the birth rate of the Yule prior. -/
def localPPWeight (lam s x : ℝ) : ℝ :=
  (2 : ℝ) ^ x * ProbabilityTheory.beta (x + 1) (s - x + 2 * lam) *
    (1 - incBetaReg (1 / 3) (x + 1) (s - x + 2 * lam))

/-- **localPP** (`localpp`): the support `h(x₁) / (h(x₁) + h(x₂) + h(x₃))` of the branch whose
quartet counts are `x₁` (its own topology), `x₂`, `x₃`, for the Yule birth rate `λ = lam`. -/
def localPP (lam x₁ x₂ x₃ : ℝ) : ℝ :=
  localPPWeight lam (x₁ + x₂ + x₃) x₁ /
    (localPPWeight lam (x₁ + x₂ + x₃) x₁ + localPPWeight lam (x₁ + x₂ + x₃) x₂ +
      localPPWeight lam (x₁ + x₂ + x₃) x₃)

/-- localPP with the default birth rate `λ = 1/2`. -/
def localPPDefault (x₁ x₂ x₃ : ℝ) : ℝ := localPP (1 / 2) x₁ x₂ x₃

end Wastral
