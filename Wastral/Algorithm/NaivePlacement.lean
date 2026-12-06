module

public import Wastral.Algorithm.Place
public import Wastral.Score.Condition6
public import Phylogenetics.Tree.Detach

/-!
# The base algorithm `NaivePlacement` (Algorithm S2; Corollary 1, Theorem 4)

Zhang, Mirarab 2022, Supplementary Algorithm S2 (procedure `NaivePlacement`), Methods "Dynamic
Programming" (Theorem 4, condition (6)) and the proof of Theorem 4 in the supplement (Corollary 1).

## The algorithm

`NaivePlacement(T, 𝒢, r)` runs `r` rounds. Round `i` shuffles `T` (line 4; the shuffle is an input
here, a list `π i` of the species of `T` without repetition), starts from the tree on
`T_1, T_2, T_3` (line 5), places `T_4, …, T_{|T|}` one by one with `Place` (lines 6-7), and adds the
table `W_i` of the last call to `Place` to `W*` (line 8, after the loop over `j`). The output is
`OptimalTreeDP(T, T, W*)` (line 9). When `|T| = 3` the loop of line 6 is empty and `W_i` is never
assigned; it is read as the empty table, and the dynamic program then has no tree on three species:
the algorithm needs `|T| ≥ 4`.

## Condition (6) and the claims

`GeneCondition6 w 𝒢 S*`: for every quartet tree `ab|cd` of `S*`,
`Σ_G w_G(ab|cd) > max(Σ_G w_G(ac|bd), Σ_G w_G(ad|bc))`. `Agrees R C T`: the rooted tree `R` and the
unrooted tree `T` display the same quartet trees on the species `C`, that is (for binary trees), `T`
restricted to `C` is the unrooted tree of `R`: the paper's "`S` is compatible with `S*`".

* Corollary 1 (`placeSpecies_agrees`): under (6), if `S` is compatible with `S*`, then so is the
  output `S'` of `Place`.
* Theorem 4 (`naivePlacement_agrees`, `naivePlacement_eq`): under (6), for every `r ≥ 1` and all
  shuffles, `NaivePlacement` outputs `S*`, restricted to `T`.
* Under (6), `S*` is the unique maximizer of the score among the binary trees
  (`score_lt_of_condition6`), and every species is a leaf of some gene tree
  (`GeneCondition6.exists_mem_leafSet`, when there are at least four species).

## Proofs

Corollary 1 follows from Theorem 3 (`placeSpecies_optimal`). If `S` is compatible with `S*`, some
placement of `i` onto `S` is (`exists_place_agrees`): by Steel's theorem on the species of `S`, the
clusters of `S` are traces of sides of `S*`; in `S*`, `i` hangs from the edge above some cluster `U`
of `S` (`exists_attach`), and every cluster of the placement of `i` above `U` is the trace of a side
of `S*`. Under (6), a tree displaying one quartet tree on each set of four species scores less than
`S*` on these species unless it agrees with `S*` (`quartetSupport_restrictWeight_lt`), so the
placement of largest score is compatible with `S*`.

Theorem 4: by Corollary 1 and induction over the placements of a round, each greedy tree `S_i` is
`S*` restricted to `T` (`naiveRound_spec`); the last table of the round holds the true weights of the
tripartitions of all the nodes of `S_i` (Propositions 5 and 6), so `S_i` is in the search space of
the final dynamic program. Its output maximizes the sum of the table values, twice the score, and
under (6) only the trees agreeing with `S*` on `T` reach the score of `S_i`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Condition (6) -/

/-- **Condition (6)** of Theorem 4 for the weighting `w` (one of `weightUnweighted`,
`weightSupport`, `weightLength`, `weightHybrid`): for every quartet tree `ab|cd` of `S*`,
`Σ_{G ∈ 𝒢} w(ab|cd) > max(Σ_{G ∈ 𝒢} w(ac|bd), Σ_{G ∈ 𝒢} w(ad|bc))`. -/
def GeneCondition6 (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ} (𝒢 : Fin k → GeneTreeData X)
    (Sstar : Finset (Finset X)) : Prop :=
  Condition6 (fun s => ∑ g, w (𝒢 g) s) Sstar

/-- The rooted tree `R` and the unrooted tree `T` display the same quartet trees on the species
`C`: for binary trees, `T` restricted to `C` is the unrooted tree of `R`. -/
def Agrees (R : Finset (Finset X)) (C : Finset X) (T : Finset (Finset X)) : Prop :=
  ∀ s : QuartetTree X, s.taxa ⊆ C → (Displays R s ↔ Displays T s)

/-! ### Rooted binary trees and placements -/

omit [Fintype X] in
/-- A family of nested or disjoint clusters displays at most one quartet tree on four taxa. -/
theorem displays_eq_of_nested_or_disjoint {F : Finset (Finset X)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) {s s' : QuartetTree X}
    (hs : Displays F s) (hs' : Displays F s') (h : s.taxa = s'.taxa) : s = s' := by
  obtain ⟨A, hA, hAs⟩ := hs
  obtain ⟨A', hA', hAs'⟩ := hs'
  rw [← h] at hAs'
  have hc := s.card_of_mem hAs
  have hc' := s'.card_of_mem hAs'
  have hq := s.card_taxa
  rcases hF A hA A' hA' with hsub | hsub | hdis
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

omit [Fintype X] in
/-- A binary cluster tree on `C` has a cluster meeting a subset of `C` of two taxa or more in
two. -/
theorem exists_card_inter_eq_two {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {t : Finset X} (ht : t ⊆ C) (h2 : 2 ≤ t.card) :
    ∃ V ∈ R, (V ∩ t).card = 2 := by
  induction hR generalizing t with
  | leaf x =>
    have := card_le_card ht
    rw [card_singleton] at this
    omega
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    by_cases hA2 : 2 ≤ (t ∩ A).card
    · obtain ⟨V, hV, hVt⟩ := ihA inter_subset_right hA2
      refine ⟨V, mem_insert_of_mem (mem_union_left _ hV), ?_⟩
      have hVA := hRA.subset V hV
      rw [← hVt]
      congr 1
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1, h.2, hVA h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    by_cases hB2 : 2 ≤ (t ∩ B).card
    · obtain ⟨V, hV, hVt⟩ := ihB inter_subset_right hB2
      refine ⟨V, mem_insert_of_mem (mem_union_right _ hV), ?_⟩
      have hVB := hRB.subset V hV
      rw [← hVt]
      congr 1
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1, h.2, hVB h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    · refine ⟨A ∪ B, mem_insert_self _ _, ?_⟩
      have h1 : (A ∪ B) ∩ t = t := inter_eq_right.2 ht
      have h3 : t ∩ A ∪ t ∩ B = t := by rw [← inter_union_distrib_left, inter_eq_left.2 ht]
      have := card_union_le (t ∩ A) (t ∩ B)
      rw [h3] at this
      rw [h1]
      omega

/-- A binary cluster tree on `C` displays a quartet tree on every set of four taxa of `C`. -/
theorem exists_displays_of_isBinaryClusterTree {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {q : Finset X} (hq : q ⊆ C)
    (h4 : q.card = 4) : ∃ s ∈ treesOn q, Displays R s := by
  obtain ⟨V, hV, hV2⟩ := exists_card_inter_eq_two hR hq (by omega)
  exact ⟨quartetOfCherry q (V ∩ q) h4 inter_subset_right hV2, by simp [mem_treesOn],
    displays_quartetOfCherry hV h4 hV2⟩

omit [Fintype X] in
/-- A cluster of two taxa or more of a binary cluster tree is a disjoint union of two clusters. -/
theorem exists_union_eq_of_isBinaryClusterTree {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {U : Finset X} (hU : U ∈ R)
    (h2 : 2 ≤ U.card) : ∃ U₁ ∈ R, ∃ U₂ ∈ R, U₁ ∪ U₂ = U ∧ Disjoint U₁ U₂ ∧ U₁.Nonempty ∧
      U₂.Nonempty := by
  induction hR generalizing U with
  | leaf x =>
    rw [mem_singleton] at hU
    subst hU
    simp at h2
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    rcases mem_insert.1 hU with rfl | hU
    · exact ⟨A, mem_insert_of_mem (mem_union_left _ hRA.self_mem), B,
        mem_insert_of_mem (mem_union_right _ hRB.self_mem), rfl, hAB,
        hRA.nonempty A hRA.self_mem, hRB.nonempty B hRB.self_mem⟩
    · rcases mem_union.1 hU with hU | hU
      · obtain ⟨U₁, h₁, U₂, h₂, h⟩ := ihA hU h2
        exact ⟨U₁, mem_insert_of_mem (mem_union_left _ h₁), U₂,
          mem_insert_of_mem (mem_union_left _ h₂), h⟩
      · obtain ⟨U₁, h₁, U₂, h₂, h⟩ := ihB hU h2
        exact ⟨U₁, mem_insert_of_mem (mem_union_right _ h₁), U₂,
          mem_insert_of_mem (mem_union_right _ h₂), h⟩

omit [Fintype X] in
/-- Clusters that do not contain `U` are unchanged by placing a species above `U`. -/
theorem image_place_eq_self {R : Finset (Finset X)} {U : Finset X} (i : X)
    (h : ∀ V ∈ R, ¬ U ⊆ V) : R.image (fun V => if U ⊆ V then insert i V else V) = R := by
  ext W
  simp only [mem_image]
  constructor
  · rintro ⟨V, hV, rfl⟩
    rw [ite_eq_right (h V hV)]
    exact hV
  · intro hW
    exact ⟨W, hW, ite_eq_right (h W hW)⟩

/-- Placing a species above the root of a binary tree gives a binary tree. -/
theorem isBinaryClusterTree_place_self {Y : Finset X} {R : Finset (Finset X)} {i : X}
    (hR : IsBinaryClusterTree univ Y R) (hi : i ∉ Y) :
    IsBinaryClusterTree univ (insert i Y) (place R Y i) := by
  have h := IsBinaryClusterTree.node (mem_univ Y) (mem_univ {i}) (disjoint_singleton_right.2 hi)
    hR (.leaf i)
  rw [union_comm Y, ← insert_eq, union_comm R, ← insert_eq] at h
  convert h using 1
  have hY := hR.self_mem
  have h' : ∀ V ∈ R.erase Y, ¬ Y ⊆ V := fun V hV hYV =>
    (mem_erase.1 hV).1 (Subset.antisymm (hR.subset V (mem_erase.1 hV).2) hYV)
  unfold place
  conv_lhs => rw [← insert_erase hY, image_insert, ite_eq_left (Subset.refl Y),
    image_place_eq_self i h', insert_comm Y (insert i Y), insert_erase hY, insert_comm]

/-- Placing a new species above a cluster of a binary tree gives a binary tree. -/
theorem isBinaryClusterTree_place_insert {Y U : Finset X} {R : Finset (Finset X)} {i : X}
    (hR : IsBinaryClusterTree univ Y R) (hU : U ∈ R) (hi : i ∉ Y) :
    IsBinaryClusterTree univ (insert i Y) (place R U i) := by
  induction hR generalizing U with
  | leaf x =>
    rw [mem_singleton] at hU
    subst hU
    exact isBinaryClusterTree_place_self (IsBinaryClusterTree.leaf x) hi
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    rcases mem_insert.1 hU with rfl | hU
    · exact isBinaryClusterTree_place_self
        (IsBinaryClusterTree.node (mem_univ A) (mem_univ B) hAB hRA hRB) hi
    have hiA : i ∉ A := fun h => hi (mem_union_left _ h)
    have hiB : i ∉ B := fun h => hi (mem_union_right _ h)
    rcases mem_union.1 hU with hU | hU
    · have hUA := hRA.subset U hU
      obtain ⟨x, hx⟩ := hRA.nonempty U hU
      have hRB' : ∀ V ∈ RB, ¬ U ⊆ V := fun V hV hUV =>
        disjoint_left.1 hAB (hUA hx) (hRB.subset V hV (hUV hx))
      have h := IsBinaryClusterTree.node (mem_univ (insert i A)) (mem_univ B)
        (disjoint_insert_left.2 ⟨hiB, hAB⟩) (ihA hU hiA) hRB
      rw [insert_union] at h
      convert h using 1
      unfold place
      rw [image_insert, ite_eq_left (hUA.trans subset_union_left), image_union,
        image_place_eq_self i hRB',
        insert_union, insert_union, insert_comm U, insert_comm ({i} : Finset X) (insert i (A ∪ B))]
    · have hUB := hRB.subset U hU
      obtain ⟨x, hx⟩ := hRB.nonempty U hU
      have hRA' : ∀ V ∈ RA, ¬ U ⊆ V := fun V hV hUV =>
        disjoint_left.1 hAB (hRA.subset V hV (hUV hx)) (hUB hx)
      have h := IsBinaryClusterTree.node (mem_univ A) (mem_univ (insert i B))
        (disjoint_insert_right.2 ⟨hiA, hAB⟩) hRA (ihB hU hiB)
      rw [union_insert] at h
      convert h using 1
      unfold place
      rw [image_insert, ite_eq_left (hUB.trans subset_union_right), image_union,
        image_place_eq_self i hRA',
        union_insert, union_insert, insert_comm U, insert_comm ({i} : Finset X) (insert i (A ∪ B))]


/-- The unrooted tree of a family displays what the family displays. -/
theorem displays_unroot_iff (O : Finset (Finset X)) (s : QuartetTree X) :
    Displays (unroot O) s ↔ Displays O s := by
  constructor
  · rintro ⟨A, hA, hAs⟩
    rcases mem_unroot.1 hA with ⟨hA, -⟩ | ⟨hA, -⟩
    · exact ⟨A, hA, hAs⟩
    · refine ⟨Aᶜ, hA, ?_⟩
      have := s.sdiff_mem hAs
      have e : s.taxa \ (A ∩ s.taxa) = Aᶜ ∩ s.taxa := by
        ext x
        simp only [mem_sdiff, mem_inter, mem_compl]
        tauto
      rwa [e] at this
  · rintro ⟨A, hA, hAs⟩
    have hAu : A ≠ univ := by
      rintro rfl
      rw [univ_inter] at hAs
      have := s.card_of_mem hAs
      rw [s.card_taxa] at this
      omega
    exact ⟨A, mem_unroot.2 (Or.inl ⟨hA, hAu⟩), hAs⟩

/-! ### The placement compatible with `S*` -/

section Compatible

variable {Sstar : Finset (Finset X)} {R : Finset (Finset X)} {LS : Finset X} {i : X}

/-- Two sides of an unrooted tree that avoid a taxon are nested or disjoint. -/
theorem nested_or_disjoint_of_notMem {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {A B : Finset X} (hA : A ∈ T) (hB : B ∈ T) (hiA : i ∉ A) (hiB : i ∉ B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  rcases hT.compatible hA hB with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have : i ∈ A ∪ B := h ▸ mem_univ i
    rcases mem_union.1 this with h' | h'
    · exact absurd h' hiA
    · exact absurd h' hiB

/-- Two sides of an unrooted tree that avoid a taxon and share a taxon are nested. -/
theorem nested_of_notMem {T : Finset (Finset X)} (hT : IsUnrootedTree T) {A B : Finset X}
    (hA : A ∈ T) (hB : B ∈ T) (hiA : i ∉ A) (hiB : i ∉ B) {x : X} (hxA : x ∈ A) (hxB : x ∈ B) :
    A ⊆ B ∨ B ⊆ A := by
  rcases nested_or_disjoint_of_notMem hT hA hB hiA hiB with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hxB (disjoint_left.1 h hxA)

/-- A cluster `V ≠ L_S` of a rooted tree agreeing with `S*` on `L_S` is the trace of a side of
`S*`. -/
theorem exists_mem_inter_eq_of_agrees (hS : IsBinaryTree Sstar)
    (hR : IsBinaryClusterTree univ LS R) (hRS : Agrees R LS Sstar) {V : Finset X} (hV : V ∈ R)
    (hVL : V ≠ LS) : ∃ B ∈ Sstar, B ∩ LS = V := by
  have hVsub := hR.subset V hV
  have hVne := hR.nonempty V hV
  have hVss : V ⊂ LS := ssubset_of_subset_of_ne hVsub hVL
  have hLV : (LS \ V).Nonempty := sdiff_nonempty.2 (not_subset_of_ssubset hVss)
  have hLS2 : 2 ≤ LS.card := by
    have := card_lt_card hVss
    have := card_pos.2 hVne
    omega
  have hX : 2 ≤ Fintype.card X := hLS2.trans (card_le_univ LS)
  have hSF := hS.isUnrootedTree.isSplitFamily hX
  by_cases h1 : V.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    exact ⟨{x}, hSF.singleton_mem x, inter_eq_left.2 hVsub⟩
  by_cases h2 : (LS \ V).card = 1
  · obtain ⟨y, hy⟩ := card_eq_one.1 h2
    refine ⟨{y}ᶜ, hSF.compl_mem _ (hSF.singleton_mem y), ?_⟩
    ext x
    simp only [mem_inter, mem_compl, mem_singleton]
    constructor
    · rintro ⟨hxy, hxL⟩
      by_contra hxV
      have : x ∈ LS \ V := mem_sdiff.2 ⟨hxL, hxV⟩
      rw [hy, mem_singleton] at this
      exact hxy this
    · intro hxV
      refine ⟨fun hxy => ?_, hVsub hxV⟩
      have : y ∈ LS \ V := hy ▸ mem_singleton_self y
      exact (mem_sdiff.1 this).2 (hxy ▸ hxV)
  have hV2 : 2 ≤ V.card := by
    have := card_pos.2 hVne
    omega
  have hLV2 : 2 ≤ (LS \ V).card := by
    have := card_pos.2 hLV
    omega
  -- Steel's theorem on the species of `L_S`
  have hι : Function.Injective (Subtype.val : LS → X) := Subtype.val_injective
  set V' : Finset LS := univ.filter fun y => (y : X) ∈ V with hV'
  have hmemV' : ∀ y : LS, y ∈ V' ↔ (y : X) ∈ V := fun y => by simp [V']
  have hmap : V'.map (Function.Embedding.subtype _) = V := by
    ext x
    simp only [mem_map, Function.Embedding.coe_subtype, hmemV']
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hVsub hx⟩, hx, rfl⟩
  have hcV' : V'.card = V.card := by rw [← hmap, card_map]
  have hcV'c : V'ᶜ.card = (LS \ V).card := by
    rw [card_compl, hcV', Fintype.card_coe, card_sdiff_of_subset hVsub]
  have hT := pullTree_isUnrootedTree hι hS.isUnrootedTree (by rw [Fintype.card_coe]; exact hLS2)
  have hmem : V' ∈ pullTree Subtype.val Sstar := by
    refine mem_of_forall_displays hT (by omega) (by omega) fun s₀ hs₀ => ?_
    have hs₀' : V' ∩ s₀.taxa ∈ s₀.val := (mem_filter.1 hs₀).2
    rw [displays_pullTree_iff hι]
    refine (hRS _ ?_).1 ⟨V, hV, ?_⟩
    · rw [QuartetTree.map_taxa]
      intro x hx
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact y.2
    · rw [QuartetTree.map_taxa, QuartetTree.map_val]
      have : V ∩ s₀.taxa.image Subtype.val = (V' ∩ s₀.taxa).image Subtype.val := by
        ext x
        simp only [mem_inter, mem_image, hmemV']
        constructor
        · rintro ⟨hx, y, hy, rfl⟩
          exact ⟨y, ⟨hx, hy⟩, rfl⟩
        · rintro ⟨y, ⟨hx, hy⟩, rfl⟩
          exact ⟨hx, y, hy, rfl⟩
      rw [this]
      exact mem_image_of_mem _ hs₀'
  obtain ⟨⟨C, hC, hCV⟩, -, -⟩ := mem_pullTree.1 hmem
  refine ⟨C, hC, ?_⟩
  ext x
  rw [mem_inter]
  constructor
  · rintro ⟨hxC, hxL⟩
    have : (⟨x, hxL⟩ : LS) ∈ V' := hCV ▸ mem_filter.2 ⟨mem_univ _, hxC⟩
    exact (hmemV' _).1 this
  · intro hxV
    have : (⟨x, hVsub hxV⟩ : LS) ∈ univ.filter fun y : LS => (y : X) ∈ C :=
      hCV ▸ (hmemV' _).2 hxV
    exact ⟨(mem_filter.1 this).2, hVsub hxV⟩

/-- A cluster `V ≠ L_S` of a rooted tree agreeing with `S*`, or `L_S - V`, is the trace of a side
avoiding `i`. -/
theorem trace_or_trace_compl (hS : IsBinaryTree Sstar) (hR : IsBinaryClusterTree univ LS R)
    (hRS : Agrees R LS Sstar) {V : Finset X} (hV : V ∈ R) (hVL : V ≠ LS) (i : X) :
    (∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = V) ∨ (∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ V) := by
  obtain ⟨B, hB, hBV⟩ := exists_mem_inter_eq_of_agrees hS hR hRS hV hVL
  by_cases hiB : i ∈ B
  · have hX : 2 ≤ Fintype.card X := by
      have hVss : V ⊂ LS := ssubset_of_subset_of_ne (hR.subset V hV) hVL
      have := card_lt_card hVss
      have := card_pos.2 (hR.nonempty V hV)
      have := card_le_univ LS
      omega
    refine Or.inr ⟨Bᶜ, (hS.isUnrootedTree.isSplitFamily hX).compl_mem B hB,
      fun h => mem_compl.1 h hiB, ?_⟩
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff, ← hBV]
    tauto
  · exact Or.inl ⟨B, hB, hiB, hBV⟩


omit [Fintype X] in
/-- Two of three distinct taxa lie in a set meeting them in two. -/
theorem two_of_three_of_card_inter {B : Finset X} {a b c : X} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : (B ∩ {a, b, c}).card = 2) :
    (a ∈ B ∧ b ∈ B ∧ c ∉ B) ∨ (a ∈ B ∧ c ∈ B ∧ b ∉ B) ∨ (b ∈ B ∧ c ∈ B ∧ a ∉ B) := by
  by_cases h1 : a ∈ B <;> by_cases h2 : b ∈ B <;> by_cases h3 : c ∈ B <;>
    simp_all [inter_insert_of_mem, inter_insert_of_notMem, inter_singleton_of_notMem]

/-- A side avoiding `i` containing `u₁ ∈ U₁` and `x ∈ L_S - U` but not `u₂ ∈ U₂` has the trace
`L_S - U₂`. -/
theorem inter_eq_sdiff_of_mem_of_mem {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {U₁ U₂ U : Finset X} (hU : U₁ ∪ U₂ = U) {A₁ A₂ A₃ B : Finset X} (hA₁ : A₁ ∈ T) (hA₂ : A₂ ∈ T)
    (hA₃ : A₃ ∈ T) (hB : B ∈ T) (hi₁ : i ∉ A₁) (hi₂ : i ∉ A₂) (hi₃ : i ∉ A₃) (hiB : i ∉ B)
    (h₁ : A₁ ∩ LS = U₁) (h₂ : A₂ ∩ LS = U₂) (h₃ : A₃ ∩ LS = LS \ U) {u₁ u₂ x : X}
    (hu₁ : u₁ ∈ U₁) (hu₂ : u₂ ∈ U₂) (hx : x ∈ LS \ U) (hu₁B : u₁ ∈ B) (hxB : x ∈ B)
    (hu₂B : u₂ ∉ B) : B ∩ LS = LS \ U₂ := by
  have hu₁A : u₁ ∈ A₁ ∩ LS := h₁ ▸ hu₁
  have hu₂A : u₂ ∈ A₂ ∩ LS := h₂ ▸ hu₂
  have hxA : x ∈ A₃ ∩ LS := h₃ ▸ hx
  have hxU := (mem_sdiff.1 hx).2
  have hU₁ : U₁ ⊆ U := hU ▸ subset_union_left
  have hU₂ : U₂ ⊆ U := hU ▸ subset_union_right
  have h1 : A₁ ⊆ B := by
    rcases nested_of_notMem hT hA₁ hB hi₁ hiB (mem_inter.1 hu₁A).1 hu₁B with h | h
    · exact h
    · exact absurd (hU₁ (h₁ ▸ mem_inter.2 ⟨h hxB, (mem_sdiff.1 hx).1⟩)) hxU
  have h3 : A₃ ⊆ B := by
    rcases nested_of_notMem hT hA₃ hB hi₃ hiB (mem_inter.1 hxA).1 hxB with h | h
    · exact h
    · have : u₁ ∈ LS \ U := h₃ ▸ mem_inter.2 ⟨h hu₁B, (mem_inter.1 hu₁A).2⟩
      exact absurd (hU₁ hu₁) (mem_sdiff.1 this).2
  have h2 : Disjoint B A₂ := by
    rcases nested_or_disjoint_of_notMem hT hB hA₂ hiB hi₂ with h | h | h
    · exact absurd (hU₂ (h₂ ▸ mem_inter.2 ⟨h hxB, (mem_sdiff.1 hx).1⟩)) hxU
    · exact absurd (h (mem_inter.1 hu₂A).1) hu₂B
    · exact h
  ext y
  simp only [mem_inter, mem_sdiff]
  constructor
  · rintro ⟨hyB, hyL⟩
    refine ⟨hyL, fun hyU => disjoint_left.1 h2 hyB ?_⟩
    exact (mem_inter.1 (h₂ ▸ hyU : y ∈ A₂ ∩ LS)).1
  · rintro ⟨hyL, hyU₂⟩
    refine ⟨?_, hyL⟩
    by_cases hyU : y ∈ U
    · rw [← hU, mem_union] at hyU
      rcases hyU with hy | hy
      · exact h1 (mem_inter.1 (h₁ ▸ hy : y ∈ A₁ ∩ LS)).1
      · exact absurd hy hyU₂
    · exact h3 (mem_inter.1 (h₃ ▸ mem_sdiff.2 ⟨hyL, hyU⟩ : y ∈ A₃ ∩ LS)).1

/-- A side avoiding `i` containing `u₁ ∈ U₁` and `u₂ ∈ U₂` but not `x ∈ L_S - U` has the trace
`U`. -/
theorem inter_eq_of_mem_of_mem {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {U₁ U₂ U : Finset X} (hU : U₁ ∪ U₂ = U) (hd : Disjoint U₁ U₂) (hUL : U ⊆ LS)
    {A₁ A₂ A₃ B : Finset X} (hA₁ : A₁ ∈ T) (hA₂ : A₂ ∈ T)
    (hA₃ : A₃ ∈ T) (hB : B ∈ T) (hi₁ : i ∉ A₁) (hi₂ : i ∉ A₂) (hi₃ : i ∉ A₃) (hiB : i ∉ B)
    (h₁ : A₁ ∩ LS = U₁) (h₂ : A₂ ∩ LS = U₂) (h₃ : A₃ ∩ LS = LS \ U) {u₁ u₂ x : X}
    (hu₁ : u₁ ∈ U₁) (hu₂ : u₂ ∈ U₂) (hx : x ∈ LS \ U) (hu₁B : u₁ ∈ B) (hu₂B : u₂ ∈ B)
    (hxB : x ∉ B) : B ∩ LS = U := by
  have hu₁A : u₁ ∈ A₁ ∩ LS := h₁ ▸ hu₁
  have hu₂A : u₂ ∈ A₂ ∩ LS := h₂ ▸ hu₂
  have hxA : x ∈ A₃ ∩ LS := h₃ ▸ hx
  have hU₁ : U₁ ⊆ U := hU ▸ subset_union_left
  have h1 : A₁ ⊆ B := by
    rcases nested_of_notMem hT hA₁ hB hi₁ hiB (mem_inter.1 hu₁A).1 hu₁B with h | h
    · exact h
    · exact absurd (h₁ ▸ mem_inter.2 ⟨h hu₂B, (mem_inter.1 hu₂A).2⟩ : u₂ ∈ U₁)
        (disjoint_right.1 hd hu₂)
  have h2 : A₂ ⊆ B := by
    rcases nested_of_notMem hT hA₂ hB hi₂ hiB (mem_inter.1 hu₂A).1 hu₂B with h | h
    · exact h
    · exact absurd (h₂ ▸ mem_inter.2 ⟨h hu₁B, (mem_inter.1 hu₁A).2⟩ : u₁ ∈ U₂)
        (disjoint_left.1 hd hu₁)
  have h3 : Disjoint B A₃ := by
    rcases nested_or_disjoint_of_notMem hT hB hA₃ hiB hi₃ with h | h | h
    · have : u₁ ∈ LS \ U := h₃ ▸ mem_inter.2 ⟨h hu₁B, (mem_inter.1 hu₁A).2⟩
      exact absurd (hU₁ hu₁) (mem_sdiff.1 this).2
    · exact absurd (h (mem_inter.1 hxA).1) hxB
    · exact h
  ext y
  simp only [mem_inter]
  constructor
  · rintro ⟨hyB, hyL⟩
    by_contra hyU
    exact disjoint_left.1 h3 hyB (mem_inter.1 (h₃ ▸ mem_sdiff.2 ⟨hyL, hyU⟩ : y ∈ A₃ ∩ LS)).1
  · intro hyU
    refine ⟨?_, hUL hyU⟩
    rw [← hU, mem_union] at hyU
    rcases hyU with hy | hy
    · exact h1 (mem_inter.1 (h₁ ▸ hy : y ∈ A₁ ∩ LS)).1
    · exact h2 (mem_inter.1 (h₂ ▸ hy : y ∈ A₂ ∩ LS)).1

/-- The quartet tree of `S*` on `i`, `u₁ ∈ U₁`, `u₂ ∈ U₂`, `x ∈ L_S - U` gives a side avoiding `i`
with the trace `U`, `L_S - U₁` or `L_S - U₂`. -/
theorem exists_trace_of_three (hS : IsBinaryTree Sstar) (hi : i ∉ LS) {U₁ U₂ U : Finset X}
    (hU : U₁ ∪ U₂ = U) (hd : Disjoint U₁ U₂) (hUL : U ⊆ LS) {A₁ A₂ A₃ : Finset X}
    (hA₁ : A₁ ∈ Sstar) (hA₂ : A₂ ∈ Sstar) (hA₃ : A₃ ∈ Sstar) (hi₁ : i ∉ A₁) (hi₂ : i ∉ A₂)
    (hi₃ : i ∉ A₃) (h₁ : A₁ ∩ LS = U₁) (h₂ : A₂ ∩ LS = U₂) (h₃ : A₃ ∩ LS = LS \ U) {u₁ u₂ x : X}
    (hu₁ : u₁ ∈ U₁) (hu₂ : u₂ ∈ U₂) (hx : x ∈ LS \ U) :
    ∃ B ∈ Sstar, i ∉ B ∧ (B ∩ LS = U ∨ B ∩ LS = LS \ U₁ ∨ B ∩ LS = LS \ U₂) := by
  have hT := hS.isUnrootedTree
  have hU₁ : U₁ ⊆ U := hU ▸ subset_union_left
  have hU₂ : U₂ ⊆ U := hU ▸ subset_union_right
  have hu₁L := hUL (hU₁ hu₁)
  have hu₂L := hUL (hU₂ hu₂)
  have hxL := (mem_sdiff.1 hx).1
  have hxU := (mem_sdiff.1 hx).2
  have hiu₁ : i ≠ u₁ := fun h => hi (h ▸ hu₁L)
  have hiu₂ : i ≠ u₂ := fun h => hi (h ▸ hu₂L)
  have hix : i ≠ x := fun h => hi (h ▸ hxL)
  have hu₁₂ : u₁ ≠ u₂ := fun h => disjoint_left.1 hd hu₁ (h ▸ hu₂)
  have hu₁x : u₁ ≠ x := fun h => hxU (h ▸ hU₁ hu₁)
  have hu₂x : u₂ ≠ x := fun h => hxU (h ▸ hU₂ hu₂)
  have hq : ({i, u₁, u₂, x} : Finset X).card = 4 := by
    rw [card_insert_of_notMem (by simp [hiu₁, hiu₂, hix]),
      card_insert_of_notMem (by simp [hu₁₂, hu₁x]), card_pair hu₂x]
  have hX : 2 ≤ Fintype.card X := by
    have := card_le_univ ({i, u₁, u₂, x} : Finset X)
    omega
  obtain ⟨s, hs, B₀, hB₀, hB₀s⟩ := hS.exists_displays hq
  have hst : s.taxa = {i, u₁, u₂, x} := mem_treesOn.1 hs
  have hc₀ : (B₀ ∩ {i, u₁, u₂, x}).card = 2 := hst ▸ s.card_of_mem hB₀s
  obtain ⟨B, hB, hiB, hcB⟩ : ∃ B ∈ Sstar, i ∉ B ∧ (B ∩ {i, u₁, u₂, x}).card = 2 := by
    by_cases hiB₀ : i ∈ B₀
    · refine ⟨B₀ᶜ, (hT.isSplitFamily hX).compl_mem B₀ hB₀, fun h => mem_compl.1 h hiB₀, ?_⟩
      have : B₀ᶜ ∩ {i, u₁, u₂, x} = {i, u₁, u₂, x} \ (B₀ ∩ {i, u₁, u₂, x}) := by
        ext y
        simp only [mem_inter, mem_compl, mem_sdiff]
        tauto
      rw [this, card_sdiff_of_subset inter_subset_right, hq, hc₀]
    · exact ⟨B₀, hB₀, hiB₀, hc₀⟩
  rw [inter_insert_of_notMem hiB] at hcB
  refine ⟨B, hB, hiB, ?_⟩
  rcases two_of_three_of_card_inter hu₁₂ hu₁x hu₂x hcB with ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ |
    ⟨h2, h3, h1⟩
  · exact Or.inl (inter_eq_of_mem_of_mem hT hU hd hUL hA₁ hA₂ hA₃ hB hi₁ hi₂ hi₃ hiB h₁ h₂ h₃
      hu₁ hu₂ hx h1 h2 h3)
  · exact Or.inr (Or.inr (inter_eq_sdiff_of_mem_of_mem hT hU hA₁ hA₂ hA₃ hB hi₁ hi₂ hi₃ hiB h₁ h₂
      h₃ hu₁ hu₂ hx h1 h3 h2))
  · rw [union_comm] at hU
    exact Or.inr (Or.inl (inter_eq_sdiff_of_mem_of_mem hT hU hA₂ hA₁ hA₃ hB hi₂ hi₁ hi₃ hiB h₂ h₁
      h₃ hu₂ hu₁ hx h2 h3 h1))


/-- Some cluster `U ≠ L_S` of `R` and `L_S - U` are traces of sides avoiding `i`: in `S*`, `i` hangs
from the edge above `U`. -/
theorem exists_attach (hS : IsBinaryTree Sstar) (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hRS : Agrees R LS Sstar) (hLS : 2 ≤ LS.card) :
    ∃ U ∈ R, U ≠ LS ∧ (∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = U) ∧
      (∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ U) := by
  have hX : 2 ≤ Fintype.card X := hLS.trans (card_le_univ LS)
  have hSF := hS.isUnrootedTree.isSplitFamily hX
  have hne_of_ssubset : ∀ {V}, V ⊂ LS → V ≠ LS := fun h e => (ssubset_irrefl _) (e ▸ h)
  obtain ⟨R₁, hR₁, R₂, hR₂, hR12, hd12, hne1, hne2⟩ :=
    exists_union_eq_of_isBinaryClusterTree hR hR.self_mem hLS
  have hR₁L : R₁ ≠ LS := by
    rintro rfl
    obtain ⟨y, hy⟩ := hne2
    exact disjoint_right.1 hd12 hy (hR12 ▸ mem_union_right _ hy)
  have hR₂L : R₂ ≠ LS := by
    rintro rfl
    obtain ⟨y, hy⟩ := hne1
    exact disjoint_left.1 hd12 hy (hR12 ▸ mem_union_left _ hy)
  set 𝒰 := R.filter fun V => V ≠ LS ∧ ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ V with h𝒰def
  have h𝒰 : 𝒰.Nonempty := by
    rcases trace_or_trace_compl hS hR hRS hR₁ hR₁L i with ⟨A, hA, hiA, hAV⟩ | h
    · refine ⟨R₂, mem_filter.2 ⟨hR₂, hR₂L, A, hA, hiA, ?_⟩⟩
      rw [hAV, ← hR12, union_sdiff_right, sdiff_eq_self_of_disjoint hd12]
    · exact ⟨R₁, mem_filter.2 ⟨hR₁, hR₁L, h⟩⟩
  obtain ⟨U, hU𝒰, hmin⟩ := 𝒰.exists_min_image card h𝒰
  obtain ⟨hUR, hUL, hU'⟩ := mem_filter.1 hU𝒰
  refine ⟨U, hUR, hUL, ?_, hU'⟩
  by_contra hnot
  have hUsub := hR.subset U hUR
  have hUss : U ⊂ LS := ssubset_of_subset_of_ne hUsub hUL
  have hU2 : 2 ≤ U.card := by
    have h0 := card_pos.2 (hR.nonempty U hUR)
    by_contra hlt
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : U.card = 1)
    have hxi : i ≠ x := fun h => hi (h ▸ hUsub (mem_singleton_self x))
    exact hnot ⟨{x}, hSF.singleton_mem x, by simpa using hxi, inter_eq_left.2 hUsub⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, hU12, hd, hne₁, hne₂⟩ :=
    exists_union_eq_of_isBinaryClusterTree hR hUR hU2
  have hU₁U : U₁ ⊂ U := by
    refine ssubset_of_subset_of_ne (hU12 ▸ subset_union_left) ?_
    rintro rfl
    obtain ⟨y, hy⟩ := hne₂
    exact disjoint_right.1 hd hy (hU12 ▸ mem_union_right _ hy)
  have hU₂U : U₂ ⊂ U := by
    refine ssubset_of_subset_of_ne (hU12 ▸ subset_union_right) ?_
    rintro rfl
    obtain ⟨y, hy⟩ := hne₁
    exact disjoint_left.1 hd hy (hU12 ▸ mem_union_left _ hy)
  -- a smaller cluster is not in `𝒰`
  have hsmall : ∀ V ∈ R, V ⊂ U → ¬ ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ V := by
    intro V hV hVU h
    have := hmin V (mem_filter.2 ⟨hV, hne_of_ssubset (hVU.trans_subset hUsub), h⟩)
    exact absurd (card_lt_card hVU) (by omega)
  have htr : ∀ V ∈ R, V ⊂ U → ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = V := by
    intro V hV hVU
    rcases trace_or_trace_compl hS hR hRS hV (hne_of_ssubset (hVU.trans_subset hUsub)) i with
      h | h
    · exact h
    · exact absurd h (hsmall V hV hVU)
  obtain ⟨A₁, hA₁, hi₁, h₁⟩ := htr U₁ hU₁ hU₁U
  obtain ⟨A₂, hA₂, hi₂, h₂⟩ := htr U₂ hU₂ hU₂U
  obtain ⟨A₃, hA₃, hi₃, h₃⟩ := hU'
  obtain ⟨u₁, hu₁⟩ := hne₁
  obtain ⟨u₂, hu₂⟩ := hne₂
  obtain ⟨x, hx⟩ := sdiff_nonempty.2 (not_subset_of_ssubset hUss)
  obtain ⟨B, hB, hiB, hBU | hBU | hBU⟩ := exists_trace_of_three hS hi hU12 hd hUsub hA₁ hA₂ hA₃
    hi₁ hi₂ hi₃ h₁ h₂ h₃ hu₁ hu₂ hx
  · exact hnot ⟨B, hB, hiB, hBU⟩
  · exact hsmall U₁ hU₁ hU₁U ⟨B, hB, hiB, hBU⟩
  · exact hsmall U₂ hU₂ hU₂U ⟨B, hB, hiB, hBU⟩

/-- At the edge of `i`, a cluster of `R` not containing `U` is the trace of a side avoiding `i`. -/
theorem trace_of_not_subset (hS : IsBinaryTree Sstar) (hR : IsBinaryClusterTree univ LS R)
    (hRS : Agrees R LS Sstar) {U : Finset X} (hUR : U ∈ R) (hUL : U ≠ LS)
    (hU : ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = U) (hU' : ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ U)
    {V : Finset X} (hV : V ∈ R) (hUV : ¬ U ⊆ V) : ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = V := by
  have hT := hS.isUnrootedTree
  obtain ⟨AU, hAU, hiAU, hAUe⟩ := hU
  obtain ⟨AU', hAU', hiAU', hAUe'⟩ := hU'
  have hUsub := hR.subset U hUR
  have hVsub := hR.subset V hV
  have hVL : V ≠ LS := fun h => hUV (h ▸ hUsub)
  obtain ⟨z, hz⟩ := sdiff_nonempty.2 (not_subset_of_ssubset (ssubset_of_subset_of_ne hUsub hUL))
  obtain ⟨v, hv⟩ := hR.nonempty V hV
  obtain ⟨u, hu⟩ := hR.nonempty U hUR
  rcases hR.laminar U hUR V hV with h | h | h
  · exact absurd h hUV
  · rcases trace_or_trace_compl hS hR hRS hV hVL i with h' | ⟨A, hA, hiA, hAV⟩
    · exact h'
    exfalso
    obtain ⟨y, hyU, hyV⟩ := not_subset.1 hUV
    have hyA : y ∈ A := (mem_inter.1 (hAV ▸ mem_sdiff.2 ⟨hUsub hyU, hyV⟩ : y ∈ A ∩ LS)).1
    have hyAU : y ∈ AU := (mem_inter.1 (hAUe ▸ hyU : y ∈ AU ∩ LS)).1
    rcases nested_of_notMem hT hA hAU hiA hiAU hyA hyAU with h' | h'
    · have hzV : z ∉ V := fun hzV => (mem_sdiff.1 hz).2 (h hzV)
      have hzA : z ∈ A := (mem_inter.1 (hAV ▸ mem_sdiff.2 ⟨(mem_sdiff.1 hz).1, hzV⟩ :
        z ∈ A ∩ LS)).1
      exact (mem_sdiff.1 hz).2 (hAUe ▸ mem_inter.2 ⟨h' hzA, (mem_sdiff.1 hz).1⟩)
    · have hvA : v ∈ A ∩ LS := mem_inter.2 ⟨h' ((mem_inter.1 (hAUe ▸ h hv : v ∈ AU ∩ LS)).1),
        hVsub hv⟩
      rw [hAV] at hvA
      exact (mem_sdiff.1 hvA).2 hv
  · by_cases hcov : U ∪ V = LS
    · refine ⟨AU', hAU', hiAU', ?_⟩
      rw [hAUe', ← hcov, union_sdiff_left, sdiff_eq_self_of_disjoint h.symm]
    rcases trace_or_trace_compl hS hR hRS hV hVL i with h' | ⟨A, hA, hiA, hAV⟩
    · exact h'
    exfalso
    obtain ⟨y, hy⟩ := sdiff_nonempty.2 fun hsub => hcov (Subset.antisymm
      (union_subset hUsub hVsub) hsub)
    have hyU : y ∉ U := fun h' => (mem_sdiff.1 hy).2 (mem_union_left _ h')
    have hyV : y ∉ V := fun h' => (mem_sdiff.1 hy).2 (mem_union_right _ h')
    have hyA : y ∈ A := (mem_inter.1 (hAV ▸ mem_sdiff.2 ⟨(mem_sdiff.1 hy).1, hyV⟩ :
      y ∈ A ∩ LS)).1
    have hyAU' : y ∈ AU' := (mem_inter.1 (hAUe' ▸ mem_sdiff.2 ⟨(mem_sdiff.1 hy).1, hyU⟩ :
      y ∈ AU' ∩ LS)).1
    rcases nested_of_notMem hT hA hAU' hiA hiAU' hyA hyAU' with h' | h'
    · have huV : u ∉ V := fun huV => disjoint_left.1 h hu huV
      have huA : u ∈ A := (mem_inter.1 (hAV ▸ mem_sdiff.2 ⟨hUsub hu, huV⟩ : u ∈ A ∩ LS)).1
      have := hAUe' ▸ mem_inter.2 ⟨h' huA, hUsub hu⟩
      exact (mem_sdiff.1 this).2 hu
    · have hvU : v ∉ U := fun hvU => disjoint_left.1 h hvU hv
      have hvA' : v ∈ AU' := (mem_inter.1 (hAUe' ▸ mem_sdiff.2 ⟨hVsub hv, hvU⟩ :
        v ∈ AU' ∩ LS)).1
      have := hAV ▸ mem_inter.2 ⟨h' hvA', hVsub hv⟩
      exact (mem_sdiff.1 this).2 hv

/-- At the edge of `i`, `L_S - V` for a cluster `V ≠ L_S` containing `U` is the trace of a side
avoiding `i`. -/
theorem trace_compl_of_subset (hS : IsBinaryTree Sstar) (hR : IsBinaryClusterTree univ LS R)
    (hRS : Agrees R LS Sstar) {U : Finset X} (hUR : U ∈ R)
    (hU' : ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ U) {V : Finset X} (hV : V ∈ R) (hUV : U ⊆ V)
    (hVL : V ≠ LS) : ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ V := by
  have hT := hS.isUnrootedTree
  by_cases he : U = V
  · exact he ▸ hU'
  obtain ⟨AU', hAU', hiAU', hAUe'⟩ := hU'
  have hVsub := hR.subset V hV
  rcases trace_or_trace_compl hS hR hRS hV hVL i with ⟨A, hA, hiA, hAV⟩ | h'
  · exfalso
    obtain ⟨y, hyV, hyU⟩ := not_subset.1 fun h => he (Subset.antisymm hUV h)
    have hyA : y ∈ A := (mem_inter.1 (hAV ▸ hyV : y ∈ A ∩ LS)).1
    have hyAU' : y ∈ AU' := (mem_inter.1 (hAUe' ▸ mem_sdiff.2 ⟨hVsub hyV, hyU⟩ :
      y ∈ AU' ∩ LS)).1
    obtain ⟨u, hu⟩ := hR.nonempty U hUR
    rcases nested_of_notMem hT hA hAU' hiA hiAU' hyA hyAU' with h' | h'
    · have huA : u ∈ A := (mem_inter.1 (hAV ▸ hUV hu : u ∈ A ∩ LS)).1
      have := hAUe' ▸ mem_inter.2 ⟨h' huA, hVsub (hUV hu)⟩
      exact (mem_sdiff.1 this).2 hu
    · apply hVL
      refine Subset.antisymm hVsub fun z hz => ?_
      by_cases hzU : z ∈ U
      · exact hUV hzU
      · have hzA' : z ∈ AU' := (mem_inter.1 (hAUe' ▸ mem_sdiff.2 ⟨hz, hzU⟩ : z ∈ AU' ∩ LS)).1
        exact hAV ▸ mem_inter.2 ⟨h' hzA', hz⟩
  · exact h'

/-- At the edge of `i`, placing `i` above `U` gives a tree agreeing with `S*` on `L_S ∪ {i}`. -/
theorem agrees_place_of_traces (hS : IsBinaryTree Sstar) (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) {U : Finset X} (hUR : U ∈ R) (hU : ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = U)
    (h₁ : ∀ V ∈ R, ¬ U ⊆ V → ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = V)
    (h₂ : ∀ V ∈ R, U ⊆ V → V ≠ LS → ∃ A ∈ Sstar, i ∉ A ∧ A ∩ LS = LS \ V) :
    Agrees (place R U i) (insert i LS) Sstar := by
  have hT := hS.isUnrootedTree
  have hX : 2 ≤ Fintype.card X := by
    obtain ⟨u, hu⟩ := hR.nonempty LS hR.self_mem
    have : ({i, u} : Finset X).card = 2 := card_pair fun h => hi (h ▸ hu)
    have := card_le_univ ({i, u} : Finset X)
    omega
  have hSF := hT.isSplitFamily hX
  have htr : ∀ C ∈ place R U i, C ≠ insert i LS → ∃ B ∈ Sstar, B ∩ insert i LS = C := by
    intro C hC hCY
    unfold place at hC
    rcases mem_insert.1 hC with rfl | hC
    · exact ⟨{i}, hSF.singleton_mem i,
        inter_eq_left.2 (singleton_subset_iff.2 (mem_insert_self _ _))⟩
    rcases mem_insert.1 hC with rfl | hC
    · obtain ⟨A, hA, hiA, hAU⟩ := hU
      exact ⟨A, hA, by rw [inter_insert_of_notMem hiA, hAU]⟩
    obtain ⟨V, hV, rfl⟩ := mem_image.1 hC
    have hVsub := hR.subset V hV
    split_ifs with hUV
    · simp only [hUV, ↓reduceIte] at hCY
      have hVL : V ≠ LS := fun h => hCY (h ▸ rfl)
      obtain ⟨A, hA, hiA, hAV⟩ := h₂ V hV hUV hVL
      refine ⟨Aᶜ, hSF.compl_mem A hA, ?_⟩
      ext y
      simp only [mem_inter, mem_compl, mem_insert]
      constructor
      · rintro ⟨hyA, rfl | hyL⟩
        · exact Or.inl rfl
        · refine Or.inr ?_
          by_contra hyV
          exact hyA (mem_inter.1 (hAV ▸ mem_sdiff.2 ⟨hyL, hyV⟩ : y ∈ A ∩ LS)).1
      · rintro (rfl | hyV)
        · exact ⟨hiA, Or.inl rfl⟩
        · refine ⟨fun hyA => ?_, Or.inr (hVsub hyV)⟩
          have := hAV ▸ mem_inter.2 ⟨hyA, hVsub hyV⟩
          exact (mem_sdiff.1 this).2 hyV
    · obtain ⟨A, hA, hiA, hAV⟩ := h₁ V hV hUV
      exact ⟨A, hA, by rw [inter_insert_of_notMem hiA, hAV]⟩
  have hfwd : ∀ s : QuartetTree X, s.taxa ⊆ insert i LS → Displays (place R U i) s →
      Displays Sstar s := by
    rintro s hs ⟨C, hC, hCs⟩
    by_cases hCY : C = insert i LS
    · rw [hCY, inter_eq_right.2 hs] at hCs
      have := s.card_of_mem hCs
      rw [s.card_taxa] at this
      omega
    obtain ⟨B, hB, hBC⟩ := htr C hC hCY
    refine ⟨B, hB, ?_⟩
    rwa [← hBC, inter_assoc, inter_eq_right.2 hs] at hCs
  intro s hs
  refine ⟨hfwd s hs, fun hd => ?_⟩
  obtain ⟨s', hs', hd'⟩ := exists_displays_of_isBinaryClusterTree
    (isBinaryClusterTree_place_insert hR hUR hi) hs s.card_taxa
  have hst := mem_treesOn.1 hs'
  have := hT.displays_unique (hfwd s' (hst ▸ hs) hd') hd hst
  exact this ▸ hd'

/-- If `R` agrees with `S*` on `L_S`, some placement of `i` onto `R` agrees with `S*` on
`L_S ∪ {i}`. -/
theorem exists_place_agrees (hS : IsBinaryTree Sstar) (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) (hRS : Agrees R LS Sstar) :
    ∃ U ∈ R, Agrees (place R U i) (insert i LS) Sstar := by
  by_cases hsmall : LS.card < 3
  · refine ⟨LS, hR.self_mem, fun s hs => ?_⟩
    have := card_le_card hs
    rw [s.card_taxa, card_insert_of_notMem hi] at this
    omega
  obtain ⟨U, hUR, hUL, hU, hU'⟩ := exists_attach hS hR hi hRS (by omega)
  exact ⟨U, hUR, agrees_place_of_traces hS hR hi hUR hU
    (fun V hV h => trace_of_not_subset hS hR hRS hUR hUL hU hU' hV h)
    (fun V hV h h' => trace_compl_of_subset hS hR hRS hUR hU' hV h h')⟩

end Compatible

/-! ### Scores of trees displaying one quartet tree on each set of four species -/

section Score

/-- The score for the weights restricted to `Y`, as a sum over the sets of four taxa. -/
theorem quartetSupport_restrictWeight_eq (c : QuartetTree X → ℝ) (Y : Finset X)
    (P : Finset (Finset X)) :
    quartetSupport (restrictWeight Y c) P =
      ∑ q ∈ powersetCard 4 (univ : Finset X), if q ⊆ Y then quartetPart c P q else 0 := by
  calc quartetSupport (restrictWeight Y c) P
      = ∑ s : QuartetTree X, (if s.taxa ⊆ Y ∧ Displays P s then c s else 0) := by
        unfold quartetSupport restrictWeight
        refine sum_congr rfl fun s _ => ?_
        by_cases h1 : Displays P s <;> by_cases h2 : s.taxa ⊆ Y <;> simp [h1, h2]
    _ = _ := by convert sum_ite_eq_sum_powersetCard (fun q => q ⊆ Y) c P using 4

/-- On the taxa of a displayed quartet tree, a family displaying one per set of four taxa
contributes its weight. -/
theorem quartetPart_eq_of_displays {P : Finset (Finset X)}
    (hu : ∀ s s', Displays P s → Displays P s' → s.taxa = s'.taxa → s = s') (c : QuartetTree X → ℝ)
    {s : QuartetTree X} (hs : Displays P s) : quartetPart c P s.taxa = c s := by
  unfold quartetPart
  rw [sum_eq_single_of_mem s (mem_treesOn.2 rfl)]
  · simp only [hs, ↓reduceIte]
  · intro r hr hne
    exact ite_eq_right fun h => hne (hu r s h hs (mem_treesOn.1 hr))

/-- If `P'` displays on `Y` only quartet trees heavier than their alternatives, `P` scores at most
`P'`, and less when it misses one of them. -/
theorem quartetSupport_restrictWeight_lt {c : QuartetTree X → ℝ} {Y : Finset X}
    {P P' : Finset (Finset X)} (hPe : ∀ q ⊆ Y, q.card = 4 → ∃ s ∈ treesOn q, Displays P s)
    (hPu : ∀ s s', Displays P s → Displays P s' → s.taxa = s'.taxa → s = s')
    (hP'e : ∀ q ⊆ Y, q.card = 4 → ∃ s ∈ treesOn q, Displays P' s)
    (hP'u : ∀ s s', Displays P' s → Displays P' s' → s.taxa = s'.taxa → s = s')
    (h6 : ∀ s, s.taxa ⊆ Y → Displays P' s → ∀ r ∈ s.alternatives, c r < c s) :
    quartetSupport (restrictWeight Y c) P ≤ quartetSupport (restrictWeight Y c) P' ∧
      ((∃ s, s.taxa ⊆ Y ∧ Displays P' s ∧ ¬ Displays P s) →
        quartetSupport (restrictWeight Y c) P < quartetSupport (restrictWeight Y c) P') := by
  rw [quartetSupport_restrictWeight_eq, quartetSupport_restrictWeight_eq]
  have hle : ∀ q ∈ powersetCard 4 (univ : Finset X),
      (if q ⊆ Y then quartetPart c P q else 0) ≤ (if q ⊆ Y then quartetPart c P' q else 0) := by
    intro q hq
    split_ifs with hqY
    · have h4 := (mem_powersetCard.1 hq).2
      obtain ⟨s, hs, hds⟩ := hPe q hqY h4
      obtain ⟨s', hs', hds'⟩ := hP'e q hqY h4
      have e1 := mem_treesOn.1 hs
      have e2 := mem_treesOn.1 hs'
      rw [← e1, quartetPart_eq_of_displays hPu c hds, e1, ← e2,
        quartetPart_eq_of_displays hP'u c hds']
      by_cases he : s = s'
      · rw [he]
      · exact (h6 s' (e2 ▸ hqY) hds' s
          (QuartetTree.mem_alternatives.2 ⟨e1.trans e2.symm, he⟩)).le
    · exact le_rfl
  refine ⟨sum_le_sum hle, ?_⟩
  rintro ⟨s₀, hs₀Y, hd₀', hnd₀⟩
  refine sum_lt_sum hle ⟨s₀.taxa, mem_powersetCard.2 ⟨subset_univ _, s₀.card_taxa⟩, ?_⟩
  simp only [hs₀Y, ↓reduceIte]
  rw [quartetPart_eq_of_displays hP'u c hd₀']
  obtain ⟨s, hs, hds⟩ := hPe s₀.taxa hs₀Y s₀.card_taxa
  have e1 := mem_treesOn.1 hs
  rw [← e1, quartetPart_eq_of_displays hPu c hds]
  exact h6 s₀ hs₀Y hd₀' s (QuartetTree.mem_alternatives.2 ⟨e1, fun h => hnd₀ (h ▸ hds)⟩)

/-- Families agreeing on `Y` have the same score for weights restricted to `Y`. -/
theorem quartetSupport_restrictWeight_congr {c : QuartetTree X → ℝ} {Y : Finset X}
    {P P' : Finset (Finset X)} (h : Agrees P Y P') :
    quartetSupport (restrictWeight Y c) P = quartetSupport (restrictWeight Y c) P' := by
  unfold quartetSupport restrictWeight
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.taxa ⊆ Y
  · simp only [hs, ↓reduceIte, h s hs]
  · simp [hs]

/-- A family displaying one quartet tree per set of four taxa that does not agree with `S*` on `Y`
misses a quartet tree of `S*` on `Y`. -/
theorem exists_of_not_agrees {Sstar P : Finset (Finset X)} {Y : Finset X} (hS : IsBinaryTree Sstar)
    (hPu : ∀ s s', Displays P s → Displays P s' → s.taxa = s'.taxa → s = s')
    (h : ¬ Agrees P Y Sstar) : ∃ s, s.taxa ⊆ Y ∧ Displays Sstar s ∧ ¬ Displays P s := by
  by_contra hcon
  push Not at hcon
  apply h
  intro s hs
  refine ⟨fun hd => ?_, hcon s hs⟩
  obtain ⟨s', hs', hd'⟩ := hS.exists_displays s.card_taxa
  have e := mem_treesOn.1 hs'
  have := hPu s' s (hcon s' (e ▸ hs) hd') hd e
  exact this ▸ hd'

/-- The score of equation (1), as the quartet support of the total weights. -/
theorem score_eq_quartetSupport (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ}
    (𝒢 : Fin k → GeneTreeData X) (T : Finset (Finset X)) :
    score w 𝒢 T = quartetSupport (restrictWeight univ fun s => ∑ g, w (𝒢 g) s) T := by
  unfold score quartetSupport restrictWeight
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : Displays T s <;> simp [h]

/-- The score of a rooted tree on `L`, as the quartet support of the total hybrid weights on `L`. -/
theorem treeScore_eq_quartetSupport {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (L : Finset X)
    (P : Finset (Finset X)) :
    treeScore 𝒢 L P =
      quartetSupport (restrictWeight L fun s => ∑ g, (𝒢 g).weightHybrid s) P := by
  unfold treeScore quartetSupport restrictWeight
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : Displays P s <;> by_cases h' : s.taxa ⊆ L <;> simp [h, h']

end Score

/-- **`S*` is the unique optimum** (proof of Theorem 5: "From the inequality (6), we can trivially
deduct that `S*` is the species tree topology that maximizes the weighted quartet score"): under
(6), every other binary tree has a smaller score. -/
theorem score_lt_of_condition6 (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ}
    {𝒢 : Fin k → GeneTreeData X} {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 w 𝒢 Sstar) {T : Finset (Finset X)} (hT : IsBinaryTree T) (hne : T ≠ Sstar) :
    score w 𝒢 T < score w 𝒢 Sstar := by
  rw [score_eq_quartetSupport, score_eq_quartetSupport]
  have hSu : ∀ s s', Displays Sstar s → Displays Sstar s' → s.taxa = s'.taxa → s = s' :=
    fun s s' h h' e => hS.isUnrootedTree.displays_unique h h' e
  have hTu : ∀ s s', Displays T s → Displays T s' → s.taxa = s'.taxa → s = s' :=
    fun s s' h h' e => hT.isUnrootedTree.displays_unique h h' e
  refine (quartetSupport_restrictWeight_lt (fun q _ h4 => hT.exists_displays h4) hTu
    (fun q _ h4 => hS.exists_displays h4) hSu fun s _ hs r hr => h6 s hs r hr).2 ?_
  by_contra hcon
  push Not at hcon
  apply hne
  refine Subset.antisymm (subset_of_forall_displays hS.isUnrootedTree hT.isUnrootedTree
    fun s hs => ?_) (subset_of_forall_displays hT.isUnrootedTree hS.isUnrootedTree
    fun s hs => hcon s (subset_univ _) hs)
  obtain ⟨s', hs', hd'⟩ := hS.exists_displays s.card_taxa
  have e := mem_treesOn.1 hs'
  have := hTu s' s (hcon s' (subset_univ _) hd') hs e
  exact this ▸ hd'

/-- Under (6), with at least four species, every species is a leaf of some gene tree: a quartet tree
of `S*` containing a species in no gene tree would have weight `0`, as its alternatives. -/
theorem GeneCondition6.exists_mem_leafSet {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hX : 4 ≤ Fintype.card X) (j : X) :
    ∃ g, j ∈ (𝒢 g).leafSet := by
  by_contra hnone
  push Not at hnone
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (s := univ.erase j) (n := 3)
    (by rw [card_erase_of_mem (mem_univ j), card_univ]; omega)
  have hjt : j ∉ t := fun h => (mem_erase.1 (ht h)).1 rfl
  have hq : (insert j t).card = 4 := by rw [card_insert_of_notMem hjt, htc]
  obtain ⟨s, hs, hds⟩ := hS.exists_displays hq
  obtain ⟨r, hr⟩ := card_pos.1 (by rw [s.card_alternatives]; omega : 0 < s.alternatives.card)
  have h0 : ∀ u : QuartetTree X, u.taxa = insert j t → ∑ g, (𝒢 g).weightHybrid u = 0 :=
    fun u hu => sum_eq_zero fun g _ => GeneTreeData.weightHybrid_eq_zero_of_not_subset
      fun hsub => hnone g (hsub (hu ▸ mem_insert_self j t))
  have hlt : ∑ g, (𝒢 g).weightHybrid r < ∑ g, (𝒢 g).weightHybrid s := h6 s hds r hr
  rw [h0 s (mem_treesOn.1 hs),
    h0 r ((QuartetTree.mem_alternatives.1 hr).1.trans (mem_treesOn.1 hs))] at hlt
  exact lt_irrefl _ hlt

/-! ### Corollary 1 -/

/-- **Corollary 1** (`supp:cor1`). Assume (6) for a binary tree `S*` on all the species, for the
hybrid weights of gene trees with distinct leaf labels. If the rooted binary tree `S` on `L_S` is
compatible with `S*`, then the output `S'` of `Place(i, S, 𝒢)` is a placement of `i` onto `S`
compatible with `S*`. Every species of `L_S ∪ {i}` is assumed to be a leaf of some gene tree (as for
Theorem 3); (6) implies it when there are at least four species
(`GeneCondition6.exists_mem_leafSet`). -/
theorem placeSpecies_agrees {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {R : Finset (Finset X)} {LS : Finset X}
    {i : X} (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) (hRS : Agrees R LS Sstar) :
    (placeSpecies 𝒢 R LS i).tree ∈ placements R i ∧
      Agrees (placeSpecies 𝒢 R LS i).tree (LS ∪ {i}) Sstar := by
  obtain ⟨hmem, -, hopt⟩ := placeSpecies_optimal hG hR hi hcov
  refine ⟨hmem, ?_⟩
  have hY : LS ∪ {i} = insert i LS := union_singleton i LS
  -- the placement of `i` compatible with `S*`
  obtain ⟨U, hUR, hU⟩ := exists_place_agrees hS hR hi hRS
  have hPmem : place R U i ∈ placements R i := mem_image_of_mem _ hUR
  obtain ⟨U', hU'R, hU'e⟩ := mem_image.1 hmem
  have hbin : IsBinaryClusterTree univ (insert i LS) (placeSpecies 𝒢 R LS i).tree :=
    hU'e ▸ isBinaryClusterTree_place_insert hR hU'R hi
  have hu : ∀ s s', Displays _ s → Displays _ s' → s.taxa = s'.taxa → s = s' :=
    fun _ _ h h' e => displays_eq_of_nested_or_disjoint hbin.laminar h h' e
  rw [hY]
  by_contra hnot
  obtain ⟨s, hsY, hds, hnds⟩ := exists_of_not_agrees hS hu hnot
  have hlt := (quartetSupport_restrictWeight_lt (c := fun s => ∑ g, (𝒢 g).weightHybrid s)
    (fun q hq h4 => exists_displays_of_isBinaryClusterTree hbin hq h4) hu
    (fun q _ h4 => hS.exists_displays h4)
    (fun s s' h h' e => hS.isUnrootedTree.displays_unique h h' e)
    (fun s _ hs r hr => h6 s hs r hr)).2 ⟨s, hsY, hds, hnds⟩
  have hle := hopt _ hPmem
  rw [treeScore_eq_quartetSupport, treeScore_eq_quartetSupport, hY,
    quartetSupport_restrictWeight_congr hU] at hle
  linarith

/-! ### `NaivePlacement` -/

/-- The rooted tree with leaves `a`, `b`, `c` (line 5), `((a, b), c)`. -/
def threeLeafTree (a b c : X) : Finset (Finset X) := {{a}, {b}, {c}, {a, b}, {a, b, c}}

/-- The state of a round of placements: the current tree `S_i` and its species, the table `W_i` of
the last call to `Place`, and the running time so far. -/
structure RoundState (X : Type*) where
  /-- The current tree. -/
  tree : Finset (Finset X)
  /-- Its species. -/
  taxa : Finset X
  /-- The table of the last call to `Place` (empty before the first). -/
  table : Table X
  /-- The running time of the calls to `Place` so far. -/
  cost : ℕ

/-- Lines 6-7 of Algorithm S2 (and lines 22-23 of Algorithm S3): `W_i, S_i, e ← Place(j, S_i, 𝒢)`
for the species `j` of `rest` in turn. -/
def placeAll {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (ρ : RoundState X) (rest : List X) :
    RoundState X :=
  rest.foldl (fun ρ j =>
    let out := placeSpecies 𝒢 ρ.tree ρ.taxa j
    ⟨out.tree, insert j ρ.taxa, out.table, ρ.cost + out.cost⟩) ρ

/-- One round of Algorithm S2 (lines 5-7) on the shuffled species `π`: the tree on the first three
species, then `Place` for each of the others. -/
def naiveRound {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (π : List X) : RoundState X :=
  match π with
  | a :: b :: c :: rest =>
    placeAll 𝒢 ⟨threeLeafTree a b c, {a, b, c}, fun _ => none, 0⟩ rest
  | _ => ⟨∅, ∅, fun _ => none, 0⟩

/-- "Add all elements of `W_i` to `W*`" for the rounds `i = 1, …, r` in turn, from the empty table
(lines 2 and 8); a later round overwrites an entry of an earlier one. -/
def collectTables {r : ℕ} (W : Fin r → Table X) : Table X :=
  (List.finRange r).foldl (fun acc i t => (W i t).or (acc t)) fun _ => none

/-- `NaivePlacement(T, 𝒢, r)` (Algorithm S2, lines 1-9), with the shuffles `π i` of line 4 as input:
the output tree `OptimalTreeDP(T, T, W*)`, and the running time (the calls to `Place`, and the
entries of `W*` the final dynamic program can examine). -/
def naivePlacement {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (T : Finset X) (r : ℕ)
    (π : Fin r → List X) : Finset (Finset X) × ℕ :=
  let Wstar := collectTables fun i => (naiveRound 𝒢 (π i)).table
  (optimalTreeDP Wstar T T, ∑ i, (naiveRound 𝒢 (π i)).cost + dpCost Wstar T)

/-! ### The tables of `NaivePlacement` -/

section Tables

omit [Fintype X] [DecidableEq X] in
/-- An entry of the collected tables is an entry of one round's table or of the starting table. -/
theorem foldl_collect_eq_some {r : ℕ} (W : Fin r → Table X) (l : List (Fin r)) (init : Table X)
    (t : Tripartition X) {c : ℝ}
    (h : l.foldl (fun acc i t => (W i t).or (acc t)) init t = some c) :
    (∃ i ∈ l, W i t = some c) ∨ init t = some c := by
  induction l generalizing init with
  | nil => exact Or.inr h
  | cons j l ih =>
    rcases ih _ h with ⟨i, hi, hc⟩ | hc
    · exact Or.inl ⟨i, List.mem_cons_of_mem _ hi, hc⟩
    · rcases Option.or_eq_some_iff.1 hc with hc | ⟨-, hc⟩
      · exact Or.inl ⟨j, List.mem_cons_self, hc⟩
      · exact Or.inr hc

omit [Fintype X] [DecidableEq X] in
/-- The collected tables have every entry of each round's table. -/
theorem foldl_collect_isSome {r : ℕ} (W : Fin r → Table X) (l : List (Fin r)) (init : Table X)
    (t : Tripartition X) (h : (∃ i ∈ l, (W i t).isSome) ∨ (init t).isSome) :
    (l.foldl (fun acc i t => (W i t).or (acc t)) init t).isSome := by
  induction l generalizing init with
  | nil =>
    rcases h with ⟨i, hi, -⟩ | h
    · simp at hi
    · exact h
  | cons j l ih =>
    apply ih
    rcases h with ⟨i, hi, hs⟩ | h
    · rcases List.mem_cons.1 hi with rfl | hi
      · right
        simp [Option.isSome_or, hs]
      · exact Or.inl ⟨i, hi, hs⟩
    · right
      simp [Option.isSome_or, h]

omit [Fintype X] [DecidableEq X] in
/-- An entry of `W*` is an entry of the table of some round. -/
theorem collectTables_eq_some {r : ℕ} {W : Fin r → Table X} {t : Tripartition X} {c : ℝ}
    (h : collectTables W t = some c) : ∃ i, W i t = some c := by
  rcases foldl_collect_eq_some W _ _ t h with ⟨i, -, hc⟩ | hc
  · exact ⟨i, hc⟩
  · simp at hc

omit [Fintype X] [DecidableEq X] in
/-- `W*` has every entry of the table of each round. -/
theorem collectTables_isSome {r : ℕ} {W : Fin r → Table X} {t : Tripartition X} (i : Fin r)
    (h : (W i t).isSome) : (collectTables W t).isSome :=
  foldl_collect_isSome W _ _ t (Or.inl ⟨i, List.mem_finRange i, h⟩)

/-- A child of a cluster in the left subtree is a child in the whole tree. -/
theorem mem_childClusters_node_left {𝒞 : Finset (Finset X)} {A B : Finset X}
    {RA RB : Finset (Finset X)} (hRA : IsBinaryClusterTree 𝒞 A RA)
    (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B) {U A' : Finset X} (hU : U ∈ RA)
    (hA' : A' ∈ childClusters RA U) : A' ∈ childClusters (insert (A ∪ B) (RA ∪ RB)) U := by
  obtain ⟨hA'R, hA'U, hmax⟩ := mem_childClusters.1 hA'
  refine mem_childClusters.2 ⟨mem_insert_of_mem (mem_union_left _ hA'R), hA'U,
    fun C hC hA'C hCU => ?_⟩
  rcases mem_insert.1 hC with rfl | hC
  · obtain ⟨b, hb⟩ := hRB.nonempty B hRB.self_mem
    exact disjoint_left.1 hAB (hRA.subset U hU (hCU.subset (mem_union_right _ hb))) hb
  rcases mem_union.1 hC with hC | hC
  · exact hmax C hC hA'C hCU
  · obtain ⟨y, hy⟩ := hRA.nonempty A' hA'R
    exact disjoint_left.1 hAB (hRA.subset A' hA'R hy) (hRB.subset C hC (hA'C.subset hy))

/-- The left subtree's root is a child of the root. -/
theorem mem_childClusters_node_root {𝒞 : Finset (Finset X)} {A B : Finset X}
    {RA RB : Finset (Finset X)} (hRA : IsBinaryClusterTree 𝒞 A RA)
    (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B) :
    A ∈ childClusters (insert (A ∪ B) (RA ∪ RB)) (A ∪ B) := by
  obtain ⟨b, hb⟩ := hRB.nonempty B hRB.self_mem
  obtain ⟨a, ha⟩ := hRA.nonempty A hRA.self_mem
  have hAss : A ⊂ A ∪ B := ssubset_of_subset_of_ne subset_union_left fun h =>
    disjoint_left.1 hAB (h ▸ mem_union_right _ hb) hb
  refine mem_childClusters.2 ⟨mem_insert_of_mem (mem_union_left _ hRA.self_mem), hAss,
    fun C hC hAC hCU => ?_⟩
  rcases mem_insert.1 hC with rfl | hC
  · exact ssubset_irrefl _ hCU
  rcases mem_union.1 hC with hC | hC
  · exact not_subset_of_ssubset hAC (hRA.subset C hC)
  · exact disjoint_left.1 hAB ha (hRB.subset C hC (hAC.subset ha))

/-- A rooted binary tree whose node tripartitions are in the table is in the search space of the
dynamic program. -/
theorem isTableTree_of_forall {W : Table X} {L P : Finset X} {R : Finset (Finset X)}
    {𝒞 : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 P R)
    (hW : ∀ U ∈ R, ∀ A ∈ childClusters R U,
      (W (A, U \ A, L \ U)).isSome ∨ (W (U \ A, A, L \ U)).isSome) :
    ∃ v, IsTableTree W L P R v := by
  induction hR with
  | leaf x => exact ⟨0, .leaf x⟩
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    obtain ⟨v₁, h₁⟩ := ihA fun U hU A' hA' => hW U (mem_insert_of_mem (mem_union_left _ hU)) A'
      (mem_childClusters_node_left hRA hRB hAB hU hA')
    obtain ⟨v₂, h₂⟩ := ihB fun U hU A' hA' => by
      have h := hW U (mem_insert_of_mem (mem_union_right _ hU)) A'
      rw [union_comm A B, union_comm RA RB] at h
      exact h (mem_childClusters_node_left hRB hRA hAB.symm hU hA')
    obtain ⟨a, ha⟩ := hRA.nonempty A hRA.self_mem
    obtain ⟨b, hb⟩ := hRB.nonempty B hRB.self_mem
    have hAss : A ⊂ A ∪ B := ssubset_of_subset_of_ne subset_union_left fun h =>
      disjoint_left.1 hAB (h ▸ mem_union_right _ hb) hb
    have hBss : B ⊂ A ∪ B := ssubset_of_subset_of_ne subset_union_right fun h =>
      disjoint_left.1 hAB ha (h ▸ mem_union_left _ ha)
    have hBA : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hAB' : (A ∪ B) \ B = A := union_sdiff_cancel_right hAB
    rcases hW (A ∪ B) (mem_insert_self _ _) A (mem_childClusters_node_root hRA hRB hAB) with h | h
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
      exact ⟨_, IsTableTree.node ⟨a, ha⟩ hAss hc h₁ (hBA ▸ h₂)⟩
    · rw [hBA] at h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
      have := IsTableTree.node (P := A ∪ B) ⟨b, hb⟩ hBss (by rw [hAB']; exact hc) h₂ (hAB' ▸ h₁)
      rw [union_comm RB RA] at this
      exact ⟨_, this⟩

end Tables

/-! ### The rounds of `NaivePlacement` -/

section Rounds

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {Sstar : Finset (Finset X)}

/-- The tree on three species of line 5 is a rooted binary tree on them. -/
theorem threeLeafTree_isBinaryClusterTree {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsBinaryClusterTree univ {a, b, c} (threeLeafTree a b c) := by
  have h₁ := IsBinaryClusterTree.node (𝒞 := univ) (mem_univ {a}) (mem_univ {b})
    (disjoint_singleton.2 hab) (.leaf a) (.leaf b)
  have h₂ := IsBinaryClusterTree.node (mem_univ ({a} ∪ {b})) (mem_univ {c})
    (by simp [Ne.symm hac, Ne.symm hbc]) h₁ (.leaf c)
  convert h₂ using 1
  · ext x
    simp only [mem_insert, mem_singleton, mem_union]
    tauto
  · unfold threeLeafTree
    have e1 : ({a} ∪ {b} : Finset X) = {a, b} := by ext; simp
    have e2 : ({a, b} ∪ {c} : Finset X) = {a, b, c} := by ext; simp
    rw [e1, e2]
    ext U
    simp only [mem_insert, mem_singleton, mem_union]
    tauto

/-- Under (6), a call to `Place` keeps a binary tree agreeing with `S*`, and its table holds the
true weights of all the node tripartitions of the new tree. -/
theorem placeSpecies_round_step (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar)
    (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet) {R : Finset (Finset X)} {LS : Finset X} {j : X}
    (hR : IsBinaryClusterTree univ LS R) (hRS : Agrees R LS Sstar) (hj : j ∉ LS) :
    IsBinaryClusterTree univ (insert j LS) (placeSpecies 𝒢 R LS j).tree ∧
      Agrees (placeSpecies 𝒢 R LS j).tree (insert j LS) Sstar ∧
      IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) (insert j LS)
        (placeSpecies 𝒢 R LS j).table ∧
      ∀ U ∈ (placeSpecies 𝒢 R LS j).tree, ∀ A ∈ childClusters (placeSpecies 𝒢 R LS j).tree U,
        ((placeSpecies 𝒢 R LS j).table (A, U \ A, insert j LS \ U)).isSome ∨
          ((placeSpecies 𝒢 R LS j).table (U \ A, A, insert j LS \ U)).isSome := by
  have hcov' : ∀ x ∈ LS ∪ {j}, ∃ g, x ∈ (𝒢 g).leafSet := fun x _ => hcov x
  obtain ⟨hmem, hagr⟩ := placeSpecies_agrees hG hS h6 hR hj hcov' hRS
  have hY : LS ∪ {j} = insert j LS := union_singleton j LS
  obtain ⟨U, hU, hUe⟩ := mem_image.1 hmem
  refine ⟨hUe ▸ isBinaryClusterTree_place_insert hR hU hj, hY ▸ hagr, ?_, ?_⟩
  · exact hY ▸ isWeightTable_placeState hG hR hj
  · intro V hV A hA
    exact hY ▸ placeState_W_isSome_of_mem_placements hR hj hcov' hmem hV hA

/-- Under (6), lines 6-7 keep a binary tree agreeing with `S*`, and the last table holds the true
weights of all the node tripartitions of the last tree. -/
theorem placeAll_spec (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar)
    (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet) (rest : List X) (ρ : RoundState X)
    (hR : IsBinaryClusterTree univ ρ.taxa ρ.tree) (hRS : Agrees ρ.tree ρ.taxa Sstar)
    (hnd : rest.Nodup) (hdisj : ∀ j ∈ rest, j ∉ ρ.taxa) :
    (placeAll 𝒢 ρ rest).taxa = ρ.taxa ∪ rest.toFinset ∧
      IsBinaryClusterTree univ (placeAll 𝒢 ρ rest).taxa (placeAll 𝒢 ρ rest).tree ∧
      Agrees (placeAll 𝒢 ρ rest).tree (placeAll 𝒢 ρ rest).taxa Sstar ∧
      (rest ≠ [] →
        IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) (placeAll 𝒢 ρ rest).taxa
          (placeAll 𝒢 ρ rest).table ∧
        ∀ U ∈ (placeAll 𝒢 ρ rest).tree, ∀ A ∈ childClusters (placeAll 𝒢 ρ rest).tree U,
          ((placeAll 𝒢 ρ rest).table (A, U \ A, (placeAll 𝒢 ρ rest).taxa \ U)).isSome ∨
            ((placeAll 𝒢 ρ rest).table (U \ A, A, (placeAll 𝒢 ρ rest).taxa \ U)).isSome) := by
  induction rest generalizing ρ with
  | nil => exact ⟨by simp [placeAll], hR, hRS, fun h => absurd rfl h⟩
  | cons j rest ih =>
    have hj : j ∉ ρ.taxa := hdisj j List.mem_cons_self
    obtain ⟨hjrest, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2, h3, h4⟩ := placeSpecies_round_step hG hS h6 hcov hR hRS hj
    set ρ₁ : RoundState X := ⟨(placeSpecies 𝒢 ρ.tree ρ.taxa j).tree, insert j ρ.taxa,
      (placeSpecies 𝒢 ρ.tree ρ.taxa j).table, ρ.cost + (placeSpecies 𝒢 ρ.tree ρ.taxa j).cost⟩
      with hρ₁
    have hstep : placeAll 𝒢 ρ (j :: rest) = placeAll 𝒢 ρ₁ rest := rfl
    have hdisj' : ∀ x ∈ rest, x ∉ ρ₁.taxa := by
      intro x hx hx'
      rcases mem_insert.1 hx' with rfl | hx'
      · exact hjrest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hx'
    obtain ⟨e1, e2, e3, e4⟩ := ih ρ₁ h1 h2 hnd' hdisj'
    rw [hstep]
    refine ⟨?_, e2, e3, fun _ => ?_⟩
    · rw [e1, List.toFinset_cons]
      ext x
      simp only [ρ₁, mem_union, mem_insert]
      tauto
    · by_cases hrest : rest = []
      · subst hrest
        exact ⟨h3, h4⟩
      · exact e4 hrest

/-- Under (6), a round (lines 5-8) on a shuffle of `T` gives a binary tree on `T` agreeing with
`S*`, and `W_i` holds the true weights of all its node tripartitions. -/
theorem naiveRound_spec (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar)
    (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet) {T : Finset X} (hT : 4 ≤ T.card) {π : List X}
    (hπ : π.Nodup ∧ π.toFinset = T) :
    (naiveRound 𝒢 π).taxa = T ∧ IsBinaryClusterTree univ T (naiveRound 𝒢 π).tree ∧
      Agrees (naiveRound 𝒢 π).tree T Sstar ∧
      IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) T (naiveRound 𝒢 π).table ∧
      ∀ U ∈ (naiveRound 𝒢 π).tree, ∀ A ∈ childClusters (naiveRound 𝒢 π).tree U,
        ((naiveRound 𝒢 π).table (A, U \ A, T \ U)).isSome ∨
          ((naiveRound 𝒢 π).table (U \ A, A, T \ U)).isSome := by
  obtain ⟨hnd, hπT⟩ := hπ
  have hlen : 4 ≤ π.length := hT.trans (hπT ▸ List.toFinset_card_le π)
  obtain ⟨a, b, c, rest, rfl⟩ : ∃ a b c rest, π = a :: b :: c :: rest := by
    rcases π with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · exact ⟨a, b, c, rest, rfl⟩
  have hrest : rest ≠ [] := by
    rintro rfl
    simp at hlen
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hab, hac, harest⟩, ⟨hbc, hbrest⟩, hcrest, hnd'⟩ := hnd
  have hround : naiveRound 𝒢 (a :: b :: c :: rest) =
      placeAll 𝒢 ⟨threeLeafTree a b c, {a, b, c}, fun _ => none, 0⟩ rest := rfl
  have h3 : ∀ s : QuartetTree X, ¬ s.taxa ⊆ {a, b, c} := fun s hs => by
    have := card_le_card hs
    rw [s.card_taxa] at this
    have := card_le_three (a := a) (b := b) (c := c)
    omega
  obtain ⟨e1, e2, e3, e4⟩ := placeAll_spec hG hS h6 hcov rest
    ⟨threeLeafTree a b c, {a, b, c}, fun _ => none, 0⟩
    (threeLeafTree_isBinaryClusterTree hab hac hbc) (fun s hs => absurd hs (h3 s)) hnd'
    (fun j hj hj' => by
      simp only [mem_insert, mem_singleton] at hj'
      rcases hj' with rfl | rfl | rfl
      · exact harest hj
      · exact hbrest hj
      · exact hcrest hj)
  have hTe : (naiveRound 𝒢 (a :: b :: c :: rest)).taxa = T := by
    rw [hround, e1, ← hπT]
    ext x
    simp only [mem_union, mem_insert, mem_singleton, List.mem_toFinset, List.mem_cons]
    tauto
  rw [← hTe]
  rw [hround] at hTe ⊢
  exact ⟨rfl, e2, e3, e4 hrest⟩

end Rounds

/-! ### Theorem 4 -/

/-- **Theorem 4** (`thm:4`), on any set of species. If a binary tree `S*` on all the species
satisfies (6) for the hybrid weights of gene trees with distinct leaf labels, then for every set `T`
of at least four species, every `r ≥ 1` and all shuffles, `NaivePlacement(T, 𝒢, r)` returns a rooted
binary tree on `T` whose unrooted tree is `S*` restricted to `T`. Algorithm S3 uses it on subsets of
the species. On fewer than four species the dynamic program of line 9 has an empty table and returns
no tree. -/
theorem naivePlacement_agrees {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {T : Finset X} (hT : 4 ≤ T.card) {r : ℕ}
    (hr : 0 < r) (π : Fin r → List X) (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = T) :
    IsBinaryClusterTree univ T (naivePlacement 𝒢 T r π).1 ∧
      Agrees (naivePlacement 𝒢 T r π).1 T Sstar := by
  have hX : 4 ≤ Fintype.card X := hT.trans (card_le_univ T)
  have hcov := GeneCondition6.exists_mem_leafSet hS h6 hX
  have hround := fun i => naiveRound_spec hG hS h6 hcov hT (hπ i)
  set Wstar := collectTables fun i => (naiveRound 𝒢 (π i)).table with hWstar
  have hout : (naivePlacement 𝒢 T r π).1 = optimalTreeDP Wstar T T := rfl
  rw [hout]
  -- `W*` holds true weights
  have hWt : IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) T Wstar := fun t v ht => by
    obtain ⟨i, hi⟩ := collectTables_eq_some ht
    exact (hround i).2.2.2.1 t v hi
  -- the tree of the first round is in the search space of the final dynamic program
  obtain ⟨-, hbin₀, hagr₀, -, hcov₀⟩ := hround ⟨0, hr⟩
  obtain ⟨v₀, hv₀⟩ := isTableTree_of_forall (W := Wstar) (L := T) hbin₀ fun U hU A hA => by
    rcases hcov₀ U hU A hA with h | h
    · exact Or.inl (collectTables_isSome ⟨0, hr⟩ h)
    · exact Or.inr (collectTables_isSome ⟨0, hr⟩ h)
  obtain ⟨v, hv, -, hmax⟩ := optimalTreeDP_spec Wstar T ⟨_, v₀, hv₀⟩
  have hbin := hv.isBinaryClusterTree
  refine ⟨hbin, ?_⟩
  -- under (6), `S*` restricted to `T` is the only maximizer
  by_contra hnot
  have hu : ∀ s s', Displays _ s → Displays _ s' → s.taxa = s'.taxa → s = s' :=
    fun _ _ h h' e => displays_eq_of_nested_or_disjoint hbin.laminar h h' e
  obtain ⟨s, hsT, hds, hnds⟩ := exists_of_not_agrees hS hu hnot
  have hlt := (quartetSupport_restrictWeight_lt (c := fun s => ∑ g, (𝒢 g).weightHybrid s)
    (fun q hq h4 => exists_displays_of_isBinaryClusterTree hbin hq h4) hu
    (fun q _ h4 => hS.exists_displays h4)
    (fun s s' h h' e => hS.isUnrootedTree.displays_unique h h' e)
    (fun s _ hs r hr => h6 s hs r hr)).2 ⟨s, hsT, hds, hnds⟩
  have e₀ := hv₀.value_eq hWt
  have e := hv.value_eq hWt
  have hle := hmax _ _ hv₀
  rw [quartetSupport_restrictWeight_congr hagr₀] at e₀
  linarith

/-- **Theorem 4** (`thm:4`). If a binary tree `S*` on the species `L_S` satisfies (6) for the hybrid
weights of gene trees with distinct leaf labels, and there are at least four species, then for every
`r ≥ 1` and all shuffles the output of `NaivePlacement(L_S, 𝒢, r)` is `S*`. -/
theorem naivePlacement_eq {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hX : 4 ≤ Fintype.card X) {r : ℕ}
    (hr : 0 < r) (π : Fin r → List X) (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    unroot (naivePlacement 𝒢 univ r π).1 = Sstar := by
  obtain ⟨hbin, hagr⟩ := naivePlacement_agrees hG hS h6 (T := univ) (by rwa [card_univ]) hr π hπ
  have hO : IsUnrootedTree (unroot (naivePlacement 𝒢 univ r π).1) := ⟨_, hbin.isHierarchy, rfl⟩
  have hd : ∀ s, Displays (unroot (naivePlacement 𝒢 univ r π).1) s ↔ Displays Sstar s :=
    fun s => (displays_unroot_iff _ s).trans (hagr s (subset_univ _))
  exact Subset.antisymm (subset_of_forall_displays hS.isUnrootedTree hO fun s h => (hd s).1 h)
    (subset_of_forall_displays hO hS.isUnrootedTree fun s h => (hd s).2 h)

/-- **Theorem 4 for the other weightings** (`thm:4`, with `hybrid:special`). The algorithm computes
hybrid weights; it computes the weighting `w` on the gene trees `φ G` whose hybrid weights are those
of `w` (`withLengthZero` for the support weights (3), `withSupportOne` for the length weights (4),
both for (2)). If `S*` satisfies (6) for `w`, `NaivePlacement` on the gene trees `φ G` outputs
`S*`. -/
theorem naivePlacement_eq_of_weighting (w : GeneTreeData X → QuartetTree X → ℝ)
    (φ : GeneTreeData X → GeneTreeData X) (hφ : ∀ G, (φ G).weightHybrid = w G ∧ (φ G).tree = G.tree)
    {k : ℕ} {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar) (h6 : GeneCondition6 w 𝒢 Sstar)
    (hX : 4 ≤ Fintype.card X) {r : ℕ} (hr : 0 < r) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    unroot (naivePlacement (fun g => φ (𝒢 g)) univ r π).1 = Sstar := by
  refine naivePlacement_eq (fun g => (hφ (𝒢 g)).2 ▸ hG g) hS ?_ hX hr π hπ
  intro s hs t ht
  simp only [(hφ _).1]
  exact h6 s hs t ht

end Wastral
