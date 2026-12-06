module

public import Wastral.Length.MSCTimes.Valid
public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Support.Consistency

/-!
# The quartet species trees induced by a species tree

Zhang, Mirarab 2022, the assumptions of Theorem 2 (Propositions 2 and 3) on a species tree `S*`
on `n` taxa: for every quartet tree `ab|cd` that `S*` displays, the species tree that `S*`
induces on `{a, b, c, d}` is a four-taxon species tree with unrooted topology `ab|cd`, the
caterpillar or the balanced tree of `QuartetSpeciesTree`.

* `exists_isInducedBy`: for a binary species tree `σ` and a quartet tree `s` displayed by its
  unrooted tree, there are an embedding `e : Fin 4 ↪ X` with `s` the image of `ab|cd` and a
  quartet species tree induced by `σ` on `e 0, …, e 3` (`QuartetSpeciesTree.IsInducedBy`).
* `QuartetSpeciesTree.IsInducedBy.isValid`, `QuartetSpeciesTree.IsInducedBy.f_pos`: an induced
  quartet species tree has nonnegative branch lengths and a positive internal branch `f`, since
  the branches of `σ` have positive lengths.
* `alternatives_map_quartetABCD`: the alternatives of the image of `ab|cd` are the images of
  `ac|bd` and `ad|bc`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Heights in the species tree -/

/-- A cluster containing `S` but not `S'` makes the most recent common ancestor of `S` strictly
lower than that of `S'`. -/
theorem speciesHeight_lt (σ : SpeciesTree X) {S S' : Finset X} (h : S ⊆ S') {A : Finset X}
    (hA : A ∈ σ.clusters) (hSA : S ⊆ A) (hS'A : ¬ S' ⊆ A) :
    speciesHeight σ S < speciesHeight σ S' := by
  have hAu : A ≠ univ := fun h' => hS'A (h' ▸ subset_univ S')
  unfold speciesHeight
  refine neg_lt_neg (Finset.sum_lt_sum_of_subset ?_ (i := A) ?_ ?_ ?_ ?_)
  · intro B hB
    rw [mem_filter] at hB ⊢
    exact ⟨hB.1, h.trans hB.2.1, hB.2.2⟩
  · exact mem_filter.2 ⟨hA, hSA, hAu⟩
  · rw [mem_filter]
    exact fun h' => hS'A h'.2.1
  · exact σ.length_pos A hA hAu
  · intro B hB _
    rw [mem_filter] at hB
    exact (σ.length_pos B hB.1 hB.2.2).le

/-! ### The induced quartet species trees -/

/-- The traces on a quartet of two clusters of a species tree are nested or disjoint. -/
theorem trace_laminar (σ : SpeciesTree X) (e : Fin 4 ↪ X) {A A' : Finset X} (hA : A ∈ σ.clusters)
    (hA' : A' ∈ σ.clusters) {D D' : Finset (Fin 4)} (hD : A ∩ univ.map e = D.map e)
    (hD' : A' ∩ univ.map e = D'.map e) : D ⊆ D' ∨ D' ⊆ D ∨ Disjoint D D' := by
  rcases σ.laminar A hA A' hA' with h | h | h
  · refine Or.inl ((map_subset_map (f := e)).1 ?_)
    rw [← hD, ← hD']
    exact inter_subset_inter_right h
  · refine Or.inr (Or.inl ((map_subset_map (f := e)).1 ?_))
    rw [← hD, ← hD']
    exact inter_subset_inter_right h
  · refine Or.inr (Or.inr ((disjoint_map e).1 ?_))
    rw [← hD, ← hD']
    exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left h)

/-- The clusters of a quartet species tree are the traces of the clusters of `σ` when each of its
clusters is a trace and every set nested or disjoint with all of them is one of them. -/
theorem mem_clusters_iff_of_traces (σ : SpeciesTree X) (e : Fin 4 ↪ X) (S : QuartetSpeciesTree)
    (hne : ∀ D ∈ S.clusters, D.Nonempty)
    (hK : ∀ D ∈ S.clusters, ∃ A ∈ σ.clusters, A ∩ univ.map e = D.map e)
    (hlam : ∀ D : Finset (Fin 4), D.Nonempty →
      (∀ D' ∈ S.clusters, D ⊆ D' ∨ D' ⊆ D ∨ Disjoint D D') → D ∈ S.clusters)
    (D : Finset (Fin 4)) :
    D ∈ S.clusters ↔ D.Nonempty ∧ ∃ A ∈ σ.clusters, A ∩ univ.map e = D.map e := by
  constructor
  · intro hD
    exact ⟨hne D hD, hK D hD⟩
  · rintro ⟨hD, A, hA, hAD⟩
    refine hlam D hD fun D' hD' => ?_
    obtain ⟨A', hA', hAD'⟩ := hK D' hD'
    exact trace_laminar σ e hA hA' hAD hAD'

/-- A singleton is the trace of the cluster of its taxon. -/
theorem trace_singleton (σ : SpeciesTree X) (e : Fin 4 ↪ X) (i : Fin 4) :
    ∃ A ∈ σ.clusters, A ∩ univ.map e = ({i} : Finset (Fin 4)).map e :=
  ⟨{e i}, σ.singleton_mem (e i), by
    rw [map_singleton]
    exact inter_eq_left.2 (singleton_subset_iff.2 (mem_map_of_mem e (mem_univ i)))⟩

/-- The quartet is the trace of the root. -/
theorem trace_univ (σ : SpeciesTree X) (e : Fin 4 ↪ X) :
    ∃ A ∈ σ.clusters, A ∩ univ.map e = (univ : Finset (Fin 4)).map e :=
  ⟨univ, σ.univ_mem, univ_inter _⟩

/-- The caterpillar `(((e 0, e 1), e 2), e 3)` with the heights of the most recent common
ancestors in `σ`. -/
def catOf (σ : SpeciesTree X) (e : Fin 4 ↪ X) : QuartetSpeciesTree :=
  let H : Finset (Fin 4) → ℝ := fun D => speciesHeight σ (D.map e)
  .caterpillar (H {0, 1, 2} - H {0, 1}) (H univ - H {0, 1, 2}) (H {0, 1} - H {0})
    (H {0, 1} - H {1}) (H {0, 1, 2} - H {2}) (H univ - H {3})

/-- The balanced tree `((e 0, e 1), (e 2, e 3))` with the heights of the most recent common
ancestors in `σ`. -/
def balOf (σ : SpeciesTree X) (e : Fin 4 ↪ X) : QuartetSpeciesTree :=
  let H : Finset (Fin 4) → ℝ := fun D => speciesHeight σ (D.map e)
  .balanced (H univ - H {0, 1}) (H univ - H {2, 3}) (H {0, 1} - H {0}) (H {0, 1} - H {1})
    (H {2, 3} - H {2}) (H {2, 3} - H {3})

/-- The caterpillar is induced by `σ` when `{e 0, e 1}` and `{e 0, e 1, e 2}` are traces of
clusters of `σ`. -/
theorem catOf_isInducedBy (σ : SpeciesTree X) (e : Fin 4 ↪ X)
    (h01 : ∃ A ∈ σ.clusters, A ∩ univ.map e = ({0, 1} : Finset (Fin 4)).map e)
    (h012 : ∃ A ∈ σ.clusters, A ∩ univ.map e = ({0, 1, 2} : Finset (Fin 4)).map e) :
    (catOf σ e).IsInducedBy σ e := by
  have hc : (catOf σ e).clusters = {{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} := rfl
  refine ⟨mem_clusters_iff_of_traces σ e _ (by rw [hc]; decide) ?_ (by rw [hc]; decide), ?_⟩
  · intro D hD
    simp only [catOf, QuartetSpeciesTree.clusters, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact trace_singleton σ e 0
    · exact trace_singleton σ e 1
    · exact trace_singleton σ e 2
    · exact trace_singleton σ e 3
    · exact h01
    · exact h012
    · exact trace_univ σ e
  · intro D hD
    simp only [catOf, QuartetSpeciesTree.clusters, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [catOf, QuartetSpeciesTree.nodeHeight]

/-- The balanced tree is induced by `σ` when `{e 0, e 1}` and `{e 2, e 3}` are traces of
clusters of `σ`. -/
theorem balOf_isInducedBy (σ : SpeciesTree X) (e : Fin 4 ↪ X)
    (h01 : ∃ A ∈ σ.clusters, A ∩ univ.map e = ({0, 1} : Finset (Fin 4)).map e)
    (h23 : ∃ A ∈ σ.clusters, A ∩ univ.map e = ({2, 3} : Finset (Fin 4)).map e) :
    (balOf σ e).IsInducedBy σ e := by
  have hc : (balOf σ e).clusters = {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} := rfl
  refine ⟨mem_clusters_iff_of_traces σ e _ (by rw [hc]; decide) ?_ (by rw [hc]; decide), ?_⟩
  · intro D hD
    simp only [balOf, QuartetSpeciesTree.clusters, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact trace_singleton σ e 0
    · exact trace_singleton σ e 1
    · exact trace_singleton σ e 2
    · exact trace_singleton σ e 3
    · exact h01
    · exact h23
    · exact trace_univ σ e
  · intro D hD
    simp only [balOf, QuartetSpeciesTree.clusters, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [balOf, QuartetSpeciesTree.nodeHeight]

/-! ### Validity of the induced quartet species trees -/

/-- A trace of a cluster of `σ` that misses a taxon of `D'` makes the most recent common ancestor
of its taxa strictly lower than that of `D'`. -/
theorem speciesHeight_lt_of_trace (σ : SpeciesTree X) (e : Fin 4 ↪ X) {D D' : Finset (Fin 4)}
    (hDD' : D ⊆ D') {A : Finset X} (hA : A ∈ σ.clusters) (hAD : A ∩ univ.map e = D.map e)
    {i : Fin 4} (hi : i ∈ D') (hiD : i ∉ D) :
    speciesHeight σ (D.map e) < speciesHeight σ (D'.map e) := by
  refine speciesHeight_lt σ (map_subset_map.2 hDD') hA (hAD ▸ inter_subset_left) fun h => hiD ?_
  have : e i ∈ A ∩ univ.map e :=
    mem_inter.2 ⟨h (mem_map_of_mem e hi), mem_map_of_mem e (mem_univ i)⟩
  rw [hAD] at this
  exact (mem_map' e).1 this

/-- **The induced quartet species tree is valid** and its internal branch has a positive length:
the branches of `σ` have positive lengths. -/
theorem QuartetSpeciesTree.IsInducedBy.isValid {σ : SpeciesTree X} {e : Fin 4 ↪ X}
    {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e) : S.IsValid ∧ 0 < S.f := by
  have hmono : ∀ D D' : Finset (Fin 4), D ⊆ D' →
      speciesHeight σ (D.map e) ≤ speciesHeight σ (D'.map e) :=
    fun D D' h => speciesHeight_mono σ (map_subset_map.2 h)
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    have hc : (caterpillar f y₀ la lb lc ld).clusters =
        {{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} := rfl
    have hN : ∀ D ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} : Finset (Finset (Fin 4))),
        (caterpillar f y₀ la lb lc ld).nodeHeight D =
          speciesHeight σ (D.map e) - speciesHeight σ (({0, 1} : Finset (Fin 4)).map e) :=
      fun D hD => hS.nodeHeight D (hc ▸ hD)
    have n0 := hN {0} (by decide)
    have n1 := hN {1} (by decide)
    have n2 := hN {2} (by decide)
    have n3 := hN {3} (by decide)
    have n012 := hN {0, 1, 2} (by decide)
    have nu := hN univ (by decide)
    simp (config := {decide := true}) only [QuartetSpeciesTree.nodeHeight, ↓reduceIte]
      at n0 n1 n2 n3 n012 nu
    obtain ⟨-, A, hA, hAD⟩ := (hS.mem_clusters {0, 1}).1 (hc ▸ by decide)
    have hlt := speciesHeight_lt_of_trace σ e (D' := {0, 1, 2}) (by decide) hA hAD (i := 2)
      (by decide) (by decide)
    have h0 := hmono {0} {0, 1} (by decide)
    have h1 := hmono {1} {0, 1} (by decide)
    have h2 := hmono {2} {0, 1, 2} (by decide)
    have h3 := hmono {3} univ (by decide)
    have hu := hmono {0, 1, 2} univ (by decide)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | linarith
      | (simp only [QuartetSpeciesTree.f]; linarith)
  | balanced x₀ y₀ la lb lc ld =>
    have hc : (balanced x₀ y₀ la lb lc ld).clusters =
        {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} := rfl
    have hN : ∀ D ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} : Finset (Finset (Fin 4))),
        (balanced x₀ y₀ la lb lc ld).nodeHeight D =
          speciesHeight σ (D.map e) - speciesHeight σ (({0, 1} : Finset (Fin 4)).map e) :=
      fun D hD => hS.nodeHeight D (hc ▸ hD)
    have n0 := hN {0} (by decide)
    have n1 := hN {1} (by decide)
    have n2 := hN {2} (by decide)
    have n3 := hN {3} (by decide)
    have n23 := hN {2, 3} (by decide)
    have nu := hN univ (by decide)
    simp (config := {decide := true}) only [QuartetSpeciesTree.nodeHeight, ↓reduceIte]
      at n0 n1 n2 n3 n23 nu
    obtain ⟨-, A, hA, hAD⟩ := (hS.mem_clusters {0, 1}).1 (hc ▸ by decide)
    obtain ⟨-, A', hA', hAD'⟩ := (hS.mem_clusters {2, 3}).1 (hc ▸ by decide)
    have hlt := speciesHeight_lt_of_trace σ e (D' := univ) (by decide) hA hAD (i := 2)
      (by decide) (by decide)
    have hlt' := speciesHeight_lt_of_trace σ e (D' := univ) (by decide) hA' hAD' (i := 0)
      (by decide) (by decide)
    have h0 := hmono {0} {0, 1} (by decide)
    have h1 := hmono {1} {0, 1} (by decide)
    have h2 := hmono {2} {2, 3} (by decide)
    have h3 := hmono {3} {2, 3} (by decide)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | linarith
      | (simp only [QuartetSpeciesTree.f]; linarith)

/-! ### Every displayed quartet tree has an induced quartet species tree -/

omit [Fintype X] [DecidableEq X] in
/-- Four distinct taxa, as a vector. -/
theorem injective_vecFour {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

omit [Fintype X] in
/-- The trace on four taxa of a set containing exactly three of them. -/
theorem inter_four_eq_three {A : Finset X} {a b c d : X} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∉ A) : A ∩ {a, b, c, d} = {a, b, c} := by
  ext x
  simp only [mem_inter, mem_insert, mem_singleton]
  grind

/-- **The quartet species tree induced on a displayed quartet tree.** For a binary species tree
`σ` and a quartet tree `s` that its unrooted tree displays, there are an embedding `e` of the
taxa `a, b, c, d = 0, 1, 2, 3` with `s = e(ab|cd)`, and a quartet species tree induced by `σ` on
`e 0, …, e 3`: the caterpillar when the rooted tree that `σ` induces on the quartet has a cherry,
the balanced tree when it has two. -/
theorem exists_isInducedBy (σ : SpeciesTree X) (hσ : σ.IsBinary) {s : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) :
    ∃ (e : Fin 4 ↪ X) (S : QuartetSpeciesTree),
      quartetABCD.map e.injective = s ∧ S.IsInducedBy σ e := by
  -- a cherry `{a, b}` of `s` is the trace of a cluster `A₁` of `σ`
  obtain ⟨A₁, hA₁, P, hP, hAP⟩ : ∃ A ∈ σ.clusters, ∃ P ∈ s.val, A ∩ s.taxa = P := by
    obtain ⟨A, hA, hAs⟩ := hs
    rcases mem_unroot.1 hA with ⟨hA, -⟩ | ⟨hAc, -⟩
    · exact ⟨A, hA, _, hAs, rfl⟩
    · refine ⟨Aᶜ, hAc, s.taxa \ (A ∩ s.taxa), s.sdiff_mem hAs, ?_⟩
      ext x
      simp only [mem_inter, mem_compl, mem_sdiff]
      tauto
  have hP' := s.sdiff_mem hP
  have hPsub := s.subset_taxa hP
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (s.card_of_mem hP)
  obtain ⟨c, d, hcd, hcdeq⟩ := card_eq_two.1 (s.card_of_mem hP')
  have hc : c ∈ s.taxa \ {a, b} := hcdeq ▸ mem_insert_self c {d}
  have hd : d ∈ s.taxa \ {a, b} := hcdeq ▸ mem_insert_of_mem (mem_singleton_self d)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc hd
  have hQ : s.taxa = {a, b, c, d} := by
    rw [← union_sdiff_of_subset hPsub, hcdeq]
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hval : s.val = {{a, b}, {c, d}} := by
    refine (eq_of_subset_of_card_le (fun B hB => ?_) ?_).symm
    · rcases mem_insert.1 hB with rfl | hB
      · exact hP
      · rw [mem_singleton.1 hB, ← hcdeq]
        exact hP'
    · rw [s.property.1, card_pair]
      intro h
      have : c ∈ ({a, b} : Finset X) := h ▸ mem_insert_self c {d}
      simp only [mem_insert, mem_singleton] at this
      tauto
  have ha₁ : a ∈ A₁ := (mem_inter.1 (hAP ▸ mem_insert_self a {b} : a ∈ A₁ ∩ s.taxa)).1
  have hb₁ : b ∈ A₁ :=
    (mem_inter.1 (hAP ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ A₁ ∩ s.taxa)).1
  have hnot₁ : ∀ x, x ∈ A₁ → x ∈ s.taxa → x = a ∨ x = b := fun x h1 h2 => by
    have : x ∈ A₁ ∩ s.taxa := mem_inter.2 ⟨h1, h2⟩
    rw [hAP] at this
    simpa using this
  have hcA₁ : c ∉ A₁ := fun h => by rcases hnot₁ c h hc.1 with h | h <;> tauto
  have hdA₁ : d ∉ A₁ := fun h => by rcases hnot₁ d h hd.1 with h | h <;> tauto
  -- the two orderings of the other cherry
  have hinj₁ := injective_vecFour hab (Ne.symm hc.2.1) (Ne.symm hd.2.1) (Ne.symm hc.2.2)
    (Ne.symm hd.2.2) hcd
  have hinj₂ := injective_vecFour hab (Ne.symm hd.2.1) (Ne.symm hc.2.1) (Ne.symm hd.2.2)
    (Ne.symm hc.2.2) (Ne.symm hcd)
  let e₁ : Fin 4 ↪ X := ⟨![a, b, c, d], hinj₁⟩
  let e₂ : Fin 4 ↪ X := ⟨![a, b, d, c], hinj₂⟩
  have hU : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hQ₁ : univ.map e₁ = s.taxa := by rw [hU, hQ]; simp [e₁]
  have hQ₂ : univ.map e₂ = s.taxa := by
    rw [hU, hQ]
    simp only [e₂, map_insert, map_singleton, Function.Embedding.coeFn_mk]
    ext x
    simp only [mem_insert, mem_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    tauto
  have h01₁ : ∃ A ∈ σ.clusters, A ∩ univ.map e₁ = ({0, 1} : Finset (Fin 4)).map e₁ :=
    ⟨A₁, hA₁, by rw [hQ₁, hAP]; simp [e₁]⟩
  have h01₂ : ∃ A ∈ σ.clusters, A ∩ univ.map e₂ = ({0, 1} : Finset (Fin 4)).map e₂ :=
    ⟨A₁, hA₁, by rw [hQ₂, hAP]; simp [e₂]⟩
  have hs₁ : quartetABCD.map e₁.injective = s := by
    refine Subtype.ext ?_
    rw [QuartetTree.map_val, hval]
    simp [quartetABCD, e₁]
  have hs₂ : quartetABCD.map e₂.injective = s := by
    refine Subtype.ext ?_
    rw [QuartetTree.map_val, hval]
    simp [quartetABCD, e₂, pair_comm d c]
  -- the smallest cluster `M` containing `c` and `d`
  have hcd₀ : ({c, d} : Finset X).Nonempty := insert_nonempty _ _
  set M := lca σ.clusters {c, d} with hM_def
  have hM : M ∈ σ.clusters := σ.isHierarchy.lca_mem hcd₀
  have hcdM : {c, d} ⊆ M := subset_lca _ _
  have hcM : c ∈ M := hcdM (mem_insert_self c {d})
  have hdM : d ∈ M := hcdM (mem_insert_of_mem (mem_singleton_self d))
  by_cases hMQ : M ∩ s.taxa = {c, d}
  · -- the balanced tree
    refine ⟨e₁, balOf σ e₁, hs₁, balOf_isInducedBy σ e₁ h01₁ ⟨M, hM, ?_⟩⟩
    rw [hQ₁, hMQ]
    simp [e₁]
  · -- the caterpillar: `A₁` is inside `M`
    have hA₁M : A₁ ⊆ M := by
      rcases σ.laminar M hM A₁ hA₁ with h | h | h
      · exact absurd (h hcM) hcA₁
      · exact h
      · refine absurd ?_ hMQ
        have haM : a ∉ M := fun h' => disjoint_left.1 h h' ha₁
        have hbM : b ∉ M := fun h' => disjoint_left.1 h h' hb₁
        rw [hQ]
        ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        grind
    -- the two children of `M` separate `c` and `d`
    have hM2 : 2 ≤ M.card := (card_pair hcd).symm.le.trans (card_le_card hcdM)
    obtain ⟨B, hB, C, hC, hBC, hBCM⟩ := hσ M hM hM2
    have hmin : ∀ B' ∈ σ.clusters, c ∈ B' → d ∈ B' → M ⊆ B' := fun B' hB' hc' hd' =>
      lca_subset hB' (insert_subset hc' (singleton_subset_iff.2 hd'))
    have hBM : B ⊆ M := hBCM ▸ subset_union_left
    have hCM : C ⊆ M := hBCM ▸ subset_union_right
    have hnB : ¬ (c ∈ B ∧ d ∈ B) := fun h => by
      obtain ⟨y, hy⟩ := σ.nonempty_of_mem C hC
      exact disjoint_left.1 hBC (hmin B hB h.1 h.2 (hCM hy)) hy
    have hnC : ¬ (c ∈ C ∧ d ∈ C) := fun h => by
      obtain ⟨y, hy⟩ := σ.nonempty_of_mem B hB
      exact disjoint_left.1 hBC hy (hmin C hC h.1 h.2 (hBM hy))
    obtain ⟨B', hB', C', hC', hBC', hBCM', hcB', hdC'⟩ : ∃ B' ∈ σ.clusters, ∃ C' ∈ σ.clusters,
        Disjoint B' C' ∧ B' ∪ C' = M ∧ c ∈ B' ∧ d ∈ C' := by
      have hc' : c ∈ B ∪ C := hBCM ▸ hcM
      have hd' : d ∈ B ∪ C := hBCM ▸ hdM
      rcases mem_union.1 hc' with hcB | hcC
      · have hdC : d ∈ C := (mem_union.1 hd').resolve_left fun h => hnB ⟨hcB, h⟩
        exact ⟨B, hB, C, hC, hBC, hBCM, hcB, hdC⟩
      · have hdB : d ∈ B := (mem_union.1 hd').resolve_right fun h => hnC ⟨hcC, h⟩
        exact ⟨C, hC, B, hB, hBC.symm, by rw [union_comm]; exact hBCM, hcC, hdB⟩
    have hdB' : d ∉ B' := fun h => disjoint_left.1 hBC' h hdC'
    have hcC' : c ∉ C' := fun h => disjoint_left.1 hBC' hcB' h
    have haM : a ∈ B' ∪ C' := hBCM' ▸ hA₁M ha₁
    rcases mem_union.1 haM with haB | haC
    · -- `A₁ ⊆ B'`: the cherry `{a, b}` joins `c` first
      have hA₁B : A₁ ⊆ B' := by
        rcases σ.laminar A₁ hA₁ B' hB' with h | h | h
        · exact h
        · exact absurd (h hcB') hcA₁
        · exact absurd haB (disjoint_left.1 h ha₁)
      refine ⟨e₁, catOf σ e₁, hs₁, catOf_isInducedBy σ e₁ h01₁ ⟨B', hB', ?_⟩⟩
      rw [hQ₁, hQ, inter_four_eq_three (hA₁B ha₁) (hA₁B hb₁) hcB' hdB']
      simp [e₁]
    · -- `A₁ ⊆ C'`: the cherry `{a, b}` joins `d` first
      have hA₁C : A₁ ⊆ C' := by
        rcases σ.laminar A₁ hA₁ C' hC' with h | h | h
        · exact h
        · exact absurd (h hdC') hdA₁
        · exact absurd haC (disjoint_left.1 h ha₁)
      refine ⟨e₂, catOf σ e₂, hs₂, catOf_isInducedBy σ e₂ h01₂ ⟨C', hC', ?_⟩⟩
      have hQ' : ({a, b, c, d} : Finset X) = {a, b, d, c} := by rw [pair_comm c d]
      rw [hQ₂, hQ, hQ', inter_four_eq_three (hA₁C ha₁) (hA₁C hb₁) hdC' hcC']
      simp [e₂]

/-- The three quartet trees on `a, b, c, d` are distinct. -/
theorem quartetACBD_ne_quartetABCD : quartetACBD ≠ quartetABCD := by
  intro h
  have := congrArg Subtype.val h
  simp only [quartetACBD, quartetABCD] at this
  revert this
  decide

/-- The three quartet trees on `a, b, c, d` are distinct. -/
theorem quartetADBC_ne_quartetABCD : quartetADBC ≠ quartetABCD := by
  intro h
  have := congrArg Subtype.val h
  simp only [quartetADBC, quartetABCD] at this
  revert this
  decide

/-- The three quartet trees on `a, b, c, d` are distinct. -/
theorem quartetACBD_ne_quartetADBC : quartetACBD ≠ quartetADBC := by
  intro h
  have := congrArg Subtype.val h
  simp only [quartetACBD, quartetADBC] at this
  revert this
  decide

/-- The alternatives of the quartet tree `e(ab|cd)` are `e(ac|bd)` and `e(ad|bc)`. -/
theorem alternatives_map_quartetABCD (e : Fin 4 ↪ X) :
    (quartetABCD.map e.injective).alternatives =
      {quartetACBD.map e.injective, quartetADBC.map e.injective} := by
  have htaxa : ∀ q : QuartetTree (Fin 4), q.taxa = univ :=
    QuartetTree.taxa_eq_univ (Fintype.card_fin 4)
  have hinj := QuartetTree.map_injective (X := X) e.injective
  refine QuartetTree.alternatives_eq_pair (QuartetTree.mem_alternatives.2 ⟨?_, ?_⟩)
    (QuartetTree.mem_alternatives.2 ⟨?_, ?_⟩) ?_
  · rw [QuartetTree.map_taxa, QuartetTree.map_taxa, htaxa, htaxa]
  · exact fun h => quartetACBD_ne_quartetABCD (hinj h)
  · rw [QuartetTree.map_taxa, QuartetTree.map_taxa, htaxa, htaxa]
  · exact fun h => quartetADBC_ne_quartetABCD (hinj h)
  · exact fun h => quartetACBD_ne_quartetADBC (hinj h)

end Wastral
