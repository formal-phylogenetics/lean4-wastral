module

public import Wastral.Support.Consistency
public import Wastral.Algorithm.Quartets

/-!
# The per-quartet gaps are not necessary for (9)

Zhang, Mirarab 2022, the proof of Theorem 1 (supplement p. 29, equation (9)).

Equation (9) asks that the expected score of the true species tree `S*` be at least that of every
other species tree `S`, `E[W(S*, 𝒢) - W(S, 𝒢)] = |𝒢| ∑_{Q ∈ Q(S)} E[w_G(S*↾Q) - w_G(S↾Q)] ≥ 0`.
The paper calls the per-quartet gaps `E[w_G(ab|cd) - w_G(ac|bd)] ≥ 0` and
`E[w_G(ab|cd) - w_G(ad|bc)] ≥ 0`, for every quartet `Q = {a, b, c, d}` with `S*↾Q = ab|cd` whose
internal path is one branch of `S*`, necessary for (9). On four taxa they are
(`inconsistent_of_reversed_gap`). On five taxa they are not: a binary tree other than `S*` differs
from it on at least two quartets, so a large gap on the other quartets outweighs a small reversed
gap on one.

* `speciesTree5`: the species tree `S*` on `a, b, c, d, e = 0, 1, 2, 3, 4` with the splits
  `ab|cde` and `abc|de`.
* `displays_of_displays_of_displays`: a tree displaying `ab|xy` and `ab|xz` displays `ab|yz`.
* `eq_speciesTree5_of_displays`: a binary tree displaying the quartet trees of `S*` on every set of
  four taxa other than `{a, b, c, d}` is `S*`.
* `quartetSupport_lt_speciesTree5`: if every quartet tree of `S*` other than `ab|cd` beats its
  alternatives by at least `ε > 0` and the alternatives of `ab|cd` beat it by less than `ε`, then
  `S*` has a larger quartet support than every other binary tree.

## Main statements

* `eq9_necessity_false` (`eq:9`): genes following the support model with a reversed expected gap
  on the quartet `abcd`, for which (9) holds strictly.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open MeasureTheory hiding condExp
open ProbabilityTheory

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The dyadic rule -/

/-- A tree displays `ab|cd` exactly when one of its sides contains `a, b` and neither `c` nor
`d`. -/
theorem displays_quartetTree_iff_side {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {a b c d : X} (h : ({a, b, c, d} : Finset X).card = 4) :
    Displays T (quartetTree a b c d h) ↔ ∃ A ∈ T, a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A := by
  rw [Wastral.displays_quartetTree_iff h]
  constructor
  · rintro ⟨E, hE, hE' | ⟨hc, hd, ha, hb⟩⟩
    · exact ⟨E, hE, hE'⟩
    · exact ⟨Eᶜ, hT.compl_mem hE, by simp [ha, hb, hc, hd]⟩
  · rintro ⟨A, hA, hA'⟩
    exact ⟨A, hA, Or.inl hA'⟩

/-- **The dyadic rule**: a tree displaying `ab|xy` and `ab|xz` displays `ab|yz`. -/
theorem displays_of_displays_of_displays {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {a b x y z : X} (h₁ : ({a, b, x, y} : Finset X).card = 4)
    (h₂ : ({a, b, x, z} : Finset X).card = 4) (h₃ : ({a, b, y, z} : Finset X).card = 4)
    (hy : Displays T (quartetTree a b x y h₁)) (hz : Displays T (quartetTree a b x z h₂)) :
    Displays T (quartetTree a b y z h₃) := by
  obtain ⟨A, hA, haA, hbA, hxA, hyA⟩ := (displays_quartetTree_iff_side hT h₁).1 hy
  obtain ⟨B, hB, haB, hbB, hxB, hzB⟩ := (displays_quartetTree_iff_side hT h₂).1 hz
  rw [displays_quartetTree_iff_side hT h₃]
  rcases hT.compatible hA hB with hAB | hBA | hdis | hun
  · exact ⟨A, hA, haA, hbA, hyA, fun hzA => hzB (hAB hzA)⟩
  · exact ⟨B, hB, haB, hbB, fun hyB => hyA (hBA hyB), hzB⟩
  · exact absurd haB (disjoint_left.1 hdis haA)
  · rcases mem_union.1 (hun ▸ mem_univ x) with hx | hx
    · exact absurd hx hxA
    · exact absurd hx hxB

/-! ### The quartet support of one tree over the quartet trees of another -/

/-- The quartet support of a binary tree `S` is the sum, over the quartet trees `r` that a binary
tree `T` displays, of the weight of the quartet tree `σ r` of `S` on the taxa of `r`. -/
theorem quartetSupport_eq_sum_displays {S T : Finset (Finset X)} (hS : IsBinaryTree S)
    (hT : IsBinaryTree T) (c : QuartetTree X → ℝ) {σ : QuartetTree X → QuartetTree X}
    (hσ : ∀ r, (σ r).taxa = r.taxa ∧ Displays S (σ r)) :
    quartetSupport c S = quartetSupport (fun r => c (σ r)) T := by
  classical
  unfold quartetSupport
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun r _ => σ r) (fun r _ => mem_filter.2 ⟨mem_univ _, (hσ r).2⟩)
    (fun r hr r' hr' h => ?_) (fun s hs => ?_) (fun _ _ => rfl)
  · exact hT.isUnrootedTree.displays_unique (mem_filter.1 hr).2 (mem_filter.1 hr').2
      (by rw [← (hσ r).1, ← (hσ r').1, h])
  · obtain ⟨r, hr, hdr⟩ := hT.exists_displays s.card_taxa
    refine ⟨r, mem_filter.2 ⟨mem_univ _, hdr⟩, ?_⟩
    exact hS.isUnrootedTree.displays_unique (hσ r).2 (mem_filter.1 hs).2
      (by rw [(hσ r).1, mem_treesOn.1 hr])

/-- The quartet support of a difference of weights is the difference of the quartet supports. -/
theorem quartetSupport_sub (c c' : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport (c - c') T = quartetSupport c T - quartetSupport c' T := by
  unfold quartetSupport
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-! ### The species tree on five taxa -/

/-- The species tree `S*` on the taxa `a, b, c, d, e = 0, 1, 2, 3, 4`, with the splits `ab|cde` and
`abc|de`, given by the sides of its splits. -/
def speciesTree5 : Finset (Finset (Fin 5)) :=
  unroot {univ, {0, 1, 2}, {3, 4}, {0, 1}, {0}, {1}, {2}, {3}, {4}}

/-- The quartet tree `ab|cd`, of `S*` on `{a, b, c, d}`. -/
def treeAbCd : QuartetTree (Fin 5) := quartetTree 0 1 2 3 (by decide)

/-- The quartet tree `ac|bd`. -/
def treeAcBd : QuartetTree (Fin 5) := quartetTree 0 2 1 3 (by decide)

/-- The quartet tree `ad|bc`. -/
def treeAdBc : QuartetTree (Fin 5) := quartetTree 0 3 1 2 (by decide)

/-- `S*` is a binary tree. -/
theorem isBinaryTree_speciesTree5 : IsBinaryTree speciesTree5 := by
  rw [isBinaryTree_iff]
  refine ⟨{univ, {0, 1, 2}, {3, 4}, {0, 1}, {0}, {1}, {2}, {3}, {4}}, ?_, rfl⟩
  unfold IsBinaryHierarchy IsHierarchy
  decide

/-- `S*` displays `ab|cd`. -/
theorem displays_treeAbCd : Displays speciesTree5 treeAbCd := by
  rw [treeAbCd, speciesTree5, displays_unroot_quartetTree_iff]
  decide

/-- The internal path of `ab|cd` in `S*` is one branch: the only split of `S*` that restricts to
`ab|cd` on `{a, b, c, d}` is `ab|cde`. -/
theorem filter_speciesTree5_treeAbCd :
    speciesTree5.filter (fun A => A ∩ treeAbCd.taxa ∈ treeAbCd.val) = {{0, 1}, {2, 3, 4}} := by
  simp only [treeAbCd, quartetTree_taxa, quartetTree_val, speciesTree5]
  decide

/-- The alternatives of `ab|cd` are `ac|bd` and `ad|bc`. -/
theorem alternatives_treeAbCd : treeAbCd.alternatives = {treeAcBd, treeAdBc} := by
  have h₁ : treeAcBd ∈ treeAbCd.alternatives := QuartetTree.mem_alternatives.2
    ⟨by simp only [treeAcBd, treeAbCd, quartetTree_taxa]; decide,
      fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  have h₂ : treeAdBc ∈ treeAbCd.alternatives := QuartetTree.mem_alternatives.2
    ⟨by simp only [treeAdBc, treeAbCd, quartetTree_taxa]; decide,
      fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  exact QuartetTree.alternatives_eq_pair h₁ h₂
    (fun h => absurd (congrArg Subtype.val h) (by decide))

/-! ### Two binary trees on five taxa differ on at least two quartets -/

/-- A binary tree on five taxa that displays the quartet trees of `S*` on every set of four taxa
other than `{a, b, c, d}` is `S*`: it displays `ab|ec` and `ab|ed`, hence `ab|cd` by the dyadic
rule. -/
theorem eq_speciesTree5_of_displays {T : Finset (Finset (Fin 5))} (hT : IsBinaryTree T)
    (h : ∀ s, Displays speciesTree5 s → s.taxa ≠ treeAbCd.taxa → Displays T s) :
    T = speciesTree5 := by
  have hS := isBinaryTree_speciesTree5
  have hU := hT.isUnrootedTree
  have hec : Displays T (quartetTree 0 1 4 2 (by decide)) :=
    h _ (by rw [speciesTree5, displays_unroot_quartetTree_iff]; decide)
      (by simp only [treeAbCd, quartetTree_taxa]; decide)
  have hed : Displays T (quartetTree 0 1 4 3 (by decide)) :=
    h _ (by rw [speciesTree5, displays_unroot_quartetTree_iff]; decide)
      (by simp only [treeAbCd, quartetTree_taxa]; decide)
  have hcd : Displays T treeAbCd := displays_of_displays_of_displays hU _ _ _ hec hed
  refine Astral.eq_of_forall_displays hT hS fun r hr => ?_
  by_cases hrt : r.taxa = treeAbCd.taxa
  · rw [hU.displays_unique hr hcd hrt]
    exact displays_treeAbCd
  · obtain ⟨s, hs, hds⟩ := hS.exists_displays r.card_taxa
    have hsr : s.taxa = r.taxa := mem_treesOn.1 hs
    rwa [hU.displays_unique hr (h s hds (hsr ▸ hrt)) hsr.symm]

/-- A binary tree on five taxa other than `S*` displays a quartet tree that `S*` does not display,
on a set of four taxa other than `{a, b, c, d}`. -/
theorem exists_displays_of_ne_speciesTree5 {T : Finset (Finset (Fin 5))} (hT : IsBinaryTree T)
    (hne : T ≠ speciesTree5) :
    ∃ r, Displays T r ∧ ¬ Displays speciesTree5 r ∧ r.taxa ≠ treeAbCd.taxa := by
  by_contra hno
  refine hne (eq_speciesTree5_of_displays hT fun s hs hst => ?_)
  obtain ⟨r, hr, hdr⟩ := hT.exists_displays s.card_taxa
  have hrs : r.taxa = s.taxa := mem_treesOn.1 hr
  have hSr : Displays speciesTree5 r := by
    by_contra hn
    exact hno ⟨r, hdr, hn, hrs ▸ hst⟩
  rwa [isBinaryTree_speciesTree5.isUnrootedTree.displays_unique hSr hs hrs] at hdr

/-- **One reversed gap does not change the optimum.** If every quartet tree of `S*` other than
`ab|cd` has a weight larger by at least `ε > 0` than each of its alternatives, and each alternative
of `ab|cd` has a weight larger by less than `ε` than `ab|cd`, then `S*` has a larger quartet
support than every other binary tree. -/
theorem quartetSupport_lt_speciesTree5 {m : QuartetTree (Fin 5) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ s, Displays speciesTree5 s → s ≠ treeAbCd → ∀ r ∈ s.alternatives, m r + ε ≤ m s)
    (hAbCd : ∀ r ∈ treeAbCd.alternatives, m r < m treeAbCd + ε) {T : Finset (Finset (Fin 5))}
    (hT : IsBinaryTree T) (hne : T ≠ speciesTree5) :
    quartetSupport m T < quartetSupport m speciesTree5 := by
  classical
  have hS := isBinaryTree_speciesTree5
  have hU := hT.isUnrootedTree
  have hUs := hS.isUnrootedTree
  -- the quartet tree `σ r` of `S*` on the taxa of `r`, and the gap `f r` against it
  let σ : QuartetTree (Fin 5) → QuartetTree (Fin 5) := fun r =>
    (hS.exists_displays r.card_taxa).choose
  have hσ : ∀ r, (σ r).taxa = r.taxa ∧ Displays speciesTree5 (σ r) := fun r =>
    ⟨mem_treesOn.1 (hS.exists_displays r.card_taxa).choose_spec.1,
      (hS.exists_displays r.card_taxa).choose_spec.2⟩
  let f : QuartetTree (Fin 5) → ℝ := fun r => m (σ r) - m r
  have hdiff : quartetSupport m speciesTree5 - quartetSupport m T = quartetSupport f T := by
    rw [quartetSupport_eq_sum_displays hS hT m hσ, ← quartetSupport_sub]
    rfl
  -- the gaps away from `{a, b, c, d}`
  have hfε : ∀ r, r.taxa ≠ treeAbCd.taxa → r ≠ σ r → ε ≤ f r := by
    intro r hrt hrσ
    have hσne : σ r ≠ treeAbCd := fun h => hrt (by rw [← (hσ r).1, h])
    have := hgap (σ r) (hσ r).2 hσne r (QuartetTree.mem_alternatives.2 ⟨(hσ r).1.symm, hrσ⟩)
    simp only [f]
    linarith
  have hf0 : ∀ r, r.taxa ≠ treeAbCd.taxa → 0 ≤ f r := by
    intro r hrt
    by_cases hrσ : r = σ r
    · simp only [f, ← hrσ, sub_self, le_refl]
    · exact hε.le.trans (hfε r hrt hrσ)
  -- the quartet tree `r₀` of `T` on `{a, b, c, d}`, and a quartet tree `r₁` of `T` elsewhere that
  -- `S*` does not display
  obtain ⟨r₀, hr₀, hdr₀⟩ := hT.exists_displays treeAbCd.card_taxa
  have hr₀t : r₀.taxa = treeAbCd.taxa := mem_treesOn.1 hr₀
  obtain ⟨r₁, hdr₁, hSr₁, hr₁t⟩ := exists_displays_of_ne_speciesTree5 hT hne
  have hf₀ : -ε < f r₀ := by
    have hσ₀ : σ r₀ = treeAbCd :=
      hUs.displays_unique (hσ r₀).2 displays_treeAbCd (by rw [(hσ r₀).1, hr₀t])
    simp only [f, hσ₀]
    by_cases h : r₀ = treeAbCd
    · rw [h, sub_self]
      linarith
    · have := hAbCd r₀ (QuartetTree.mem_alternatives.2 ⟨hr₀t, h⟩)
      linarith
  have hf₁ : ε ≤ f r₁ := hfε r₁ hr₁t fun h => hSr₁ (h ▸ (hσ r₁).2)
  -- the sum of the gaps over the quartet trees of `T`
  have hsum : 0 < quartetSupport f T := by
    unfold quartetSupport
    rw [← sum_filter]
    have hmem₀ : r₀ ∈ univ.filter (fun r => Displays T r) := mem_filter.2 ⟨mem_univ _, hdr₀⟩
    rw [← add_sum_erase _ _ hmem₀]
    have hrest : ∀ r ∈ (univ.filter (fun r => Displays T r)).erase r₀, 0 ≤ f r := by
      intro r hr
      obtain ⟨hrr₀, hr⟩ := mem_erase.1 hr
      exact hf0 r fun ht => hrr₀ (hU.displays_unique (mem_filter.1 hr).2 hdr₀ (ht.trans hr₀t.symm))
    have hmem₁ : r₁ ∈ (univ.filter (fun r => Displays T r)).erase r₀ :=
      mem_erase.2 ⟨fun h => hr₁t (h ▸ hr₀t), mem_filter.2 ⟨mem_univ _, hdr₁⟩⟩
    have := single_le_sum hrest hmem₁
    linarith
  linarith

/-! ### Genes of the support model -/

/-- Under the support model with a quality of Dirac law `δ_{α₀}` on the quartet of `s`, the
expected weight of the quartet tree `lab s j` is the conditional expectation of `w_G(j)` at
`α₀`. -/
theorem FollowsSupportModel.integral_lab_of_dirac {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w)
    {S : Finset (Finset X)} {lab : QuartetTree X → Fin 3 → QuartetTree X}
    {μ : QuartetTree X → Measure ℝ} {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : FollowsSupportModel P w S lab μ θ β p) {s : QuartetTree X} (hs : Displays S s)
    (hθ : θ s ∈ Set.Icc (0 : ℝ) 1) {α₀ : ℝ} (hμ : μ s = Measure.dirac α₀) (j : Fin 3) :
    ∫ ω, w 0 ω (lab s j) ∂P = condExp (θ s) (p s) (weightEst (p s) j) α₀ := by
  have := hmodel.prob s hs
  have hV : Measurable fun ω (j : Fin 3) => w 0 ω (lab s j) :=
    Measurable.of_eval fun j => hw.measurable_apply 0 _
  have hF : Measurable fun x (j : Fin 3) => onSample (weightEst (p s) j) x :=
    Measurable.of_eval fun j => measurable_onSample_weightEst _ j
  calc ∫ ω, w 0 ω (lab s j) ∂P
      = ∫ v, v j ∂(P.map fun ω (j : Fin 3) => w 0 ω (lab s j)) :=
        (integral_map hV.aemeasurable (measurable_pi_apply j).aestronglyMeasurable).symm
    _ = ∫ v, v j ∂((supportModel (μ s) (θ s) (p s)).map
          fun x (j : Fin 3) => onSample (weightEst (p s) j) x) := by rw [hmodel.law s hs]
    _ = ∫ x, onSample (weightEst (p s) j) x ∂supportModel (μ s) (θ s) (p s) :=
        integral_map hF.aemeasurable (measurable_pi_apply j).aestronglyMeasurable
    _ = ∫ α, condExp (θ s) (p s) (weightEst (p s) j) α ∂μ s :=
        integral_onSample_supportModel (hmodel.support s hs) hθ (hmodel.bias s hs)
          (continuous_weightEst _ j)
    _ = condExp (θ s) (p s) (weightEst (p s) j) α₀ := by rw [hμ, integral_dirac]

/-- The two alternatives of a quartet tree, in some order. -/
def alternativePair (s : QuartetTree X) : QuartetTree X × QuartetTree X :=
  (show ∃ r : QuartetTree X × QuartetTree X, r.1 ≠ r.2 ∧ s.alternatives = {r.1, r.2} by
    obtain ⟨x, y, hxy, h⟩ := card_eq_two.1 s.card_alternatives
    exact ⟨(x, y), hxy, h⟩).choose

/-- The two alternatives of a quartet tree are distinct and are its alternatives. -/
theorem alternativePair_spec (s : QuartetTree X) :
    (alternativePair s).1 ≠ (alternativePair s).2 ∧
      s.alternatives = {(alternativePair s).1, (alternativePair s).2} :=
  (show ∃ r : QuartetTree X × QuartetTree X, r.1 ≠ r.2 ∧ s.alternatives = {r.1, r.2} by
    obtain ⟨x, y, hxy, h⟩ := card_eq_two.1 s.card_alternatives
    exact ⟨(x, y), hxy, h⟩).choose_spec

/-- The labelling of the quartet trees of `S*` for the support model: `ab|cd` with its
alternatives `ac|bd` and `ad|bc`, and every other quartet tree with its two alternatives in some
order. -/
def lab5 (s : QuartetTree (Fin 5)) : Fin 3 → QuartetTree (Fin 5) :=
  if s = treeAbCd then ![treeAbCd, treeAcBd, treeAdBc]
  else ![s, (alternativePair s).1, (alternativePair s).2]

/-- The quality law: `α = 0` on the quartet `{a, b, c, d}` and `α = 1` on the others. -/
def quality5 (s : QuartetTree (Fin 5)) : Measure ℝ :=
  if s = treeAbCd then Measure.dirac 0 else Measure.dirac 1

/-- The bias vector: `(1/3, 1/2, 1/6)` on the quartet `{a, b, c, d}`, toward `ac|bd`, and no bias
on the others. -/
def biasVec5 (s : QuartetTree (Fin 5)) : Fin 3 → ℝ :=
  if s = treeAbCd then ![1 / 3, 1 / 2, 1 / 6] else ![1 / 3, 1 / 3, 1 / 3]

/-- The bias: `1/2` on the quartet `{a, b, c, d}` and `0` on the others. -/
def bias5 (s : QuartetTree (Fin 5)) : ℝ := if s = treeAbCd then 1 / 2 else 0

/-- The labels of `ab|cd` are `ab|cd`, `ac|bd`, `ad|bc`. -/
theorem lab5_treeAbCd : lab5 treeAbCd = ![treeAbCd, treeAcBd, treeAdBc] := by
  simp [lab5]

/-- The labels of a quartet tree other than `ab|cd` are the tree and its two alternatives. -/
theorem lab5_of_ne {s : QuartetTree (Fin 5)} (hs : s ≠ treeAbCd) :
    lab5 s = ![s, (alternativePair s).1, (alternativePair s).2] := by
  simp [lab5, hs]

/-- **The per-quartet necessity claim is false on five taxa** (`eq:9`). The proof of Theorem 1
says that, for every quartet `Q = {a, b, c, d}` with `S*↾Q = ab|cd` whose internal path is one
branch of `S*`, `E[w_G(ab|cd) - w_G(ac|bd)] ≥ 0` and `E[w_G(ab|cd) - w_G(ad|bc)] ≥ 0` are
necessary for (9). Let `S*` be the binary tree on `a, b, c, d, e = 0, 1, 2, 3, 4` with the splits
`ab|cde` and `abc|de`, so that the internal path of `abcd` is the branch `ab|cde`. Let the genes be
independent and follow the support model on every quartet, with `θ = 1/2` (both internal branches
of `ln 2` coalescent units); on `abcd` a quality `α = 0` and the bias vector `(1/3, 1/2, 1/6)`
toward `ac|bd` (bias `1/2`), so that the expected weights of `ab|cd`, `ac|bd`, `ad|bc` are `1/9`,
`1/4`, `1/36`; on every other quartet a quality `α = 1` and no bias, so that the expected weight of
the quartet tree of `S*` is `2/3` and that of each alternative is `1/6`. Then the expected gap of
`ac|bd` against `ab|cd` is negative, yet (9) holds strictly: every binary tree `S ≠ S*` differs
from `S*` on a quartet other than `abcd` (`exists_displays_of_ne_speciesTree5`), where it loses
`1/2`, more than the `5/36` it can gain on `abcd`. On four taxa the necessity holds
(`inconsistent_of_reversed_gap`). -/
theorem eq9_necessity_false :
    ∃ (lab : QuartetTree (Fin 5) → Fin 3 → QuartetTree (Fin 5))
      (μ : QuartetTree (Fin 5) → Measure ℝ) (θ β : QuartetTree (Fin 5) → ℝ)
      (p : QuartetTree (Fin 5) → Fin 3 → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (w : ℕ → Ω → QuartetTree (Fin 5) → ℝ),
      IsProbabilityMeasure P ∧ IsIIDWeightSample P w ∧
        (∀ s, Displays speciesTree5 s → θ s ∈ Set.Icc (0 : ℝ) 1) ∧
        FollowsSupportModel P w speciesTree5 lab μ θ β p ∧
        IsBinaryTree speciesTree5 ∧
        speciesTree5.filter (fun A => A ∩ treeAbCd.taxa ∈ treeAbCd.val) = {{0, 1}, {2, 3, 4}} ∧
        (∀ S, IsBinaryTree S → S ≠ speciesTree5 →
          quartetSupport (fun s => ∫ ω, w 0 ω s ∂P) S <
            quartetSupport (fun s => ∫ ω, w 0 ω s ∂P) speciesTree5) ∧
        ∫ ω, w 0 ω treeAbCd ∂P < ∫ ω, w 0 ω treeAcBd ∂P := by
  have hS := isBinaryTree_speciesTree5
  -- the labelling
  have hlab0 : ∀ s, Displays speciesTree5 s → lab5 s 0 = s := by
    intro s _
    by_cases h : s = treeAbCd
    · rw [h, lab5_treeAbCd]
      rfl
    · rw [lab5_of_ne h]
      rfl
  have hlab : ∀ s, Displays speciesTree5 s →
      lab5 s 1 ∈ s.alternatives ∧ lab5 s 2 ∈ s.alternatives ∧ lab5 s 1 ≠ lab5 s 2 := by
    intro s _
    by_cases h : s = treeAbCd
    · subst h
      rw [lab5_treeAbCd, alternatives_treeAbCd]
      exact ⟨by simp, by simp, fun h => absurd (congrArg Subtype.val h) (by decide)⟩
    · obtain ⟨hne, heq⟩ := alternativePair_spec s
      rw [lab5_of_ne h, heq]
      exact ⟨by simp, by simp, hne⟩
  -- the parameters
  have hμ : ∀ s, Displays speciesTree5 s → IsProbabilityMeasure (quality5 s) := by
    intro s _
    unfold quality5
    split_ifs <;> infer_instance
  have hμ1 : ∀ s, Displays speciesTree5 s → quality5 s (Set.Icc 0 1)ᶜ = 0 := by
    intro s _
    unfold quality5
    split_ifs <;>
      simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
  have hθ : ∀ s, Displays speciesTree5 s → (fun _ => (1 / 2 : ℝ)) s ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ => ⟨by norm_num, by norm_num⟩
  have hp : ∀ s, Displays speciesTree5 s → IsBiasBounded (biasVec5 s) (bias5 s) := by
    intro s _
    unfold biasVec5 bias5
    split_ifs
    · refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]; norm_num, fun i => ?_⟩ <;>
        fin_cases i <;> norm_num [abs_le]
    · refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]; norm_num, fun i => ?_⟩ <;>
        fin_cases i <;> norm_num
  obtain ⟨Ω, _, P, w, hP, hw, hmodel⟩ := exists_followsSupportModel hS hlab0
    (fun s hs => ⟨(hlab s hs).1, (hlab s hs).2.1⟩) (fun s hs => (hlab s hs).2.2) hμ hμ1 hθ hp
  -- the expected weights
  let m : QuartetTree (Fin 5) → ℝ := fun s => ∫ ω, w 0 ω s ∂P
  have hmAbCd : ∀ j, m (lab5 treeAbCd j) = ![1 / 9, 1 / 4, 1 / 36] j := by
    intro j
    simp only [m]
    rw [hmodel.integral_lab_of_dirac hw displays_treeAbCd (hθ _ displays_treeAbCd) (α₀ := 0)
      (by simp [quality5])]
    fin_cases j <;>
      simp [biasVec5, condExp, weightEst, estProb, mscProb, Fin.sum_univ_three] <;> norm_num
  have hm₀ : m treeAbCd = 1 / 9 := by simpa [lab5_treeAbCd] using hmAbCd 0
  have hm₁ : m treeAcBd = 1 / 4 := by simpa [lab5_treeAbCd] using hmAbCd 1
  have hm₂ : m treeAdBc = 1 / 36 := by simpa [lab5_treeAbCd] using hmAbCd 2
  have hmOther : ∀ s, Displays speciesTree5 s → s ≠ treeAbCd →
      ∀ j, m (lab5 s j) = ![2 / 3, 1 / 6, 1 / 6] j := by
    intro s hs hne j
    simp only [m]
    rw [hmodel.integral_lab_of_dirac hw hs (hθ _ hs) (α₀ := 1) (by simp [quality5, hne])]
    fin_cases j <;> simp [biasVec5, hne, condExp, weightEst, estProb, mscProb] <;> norm_num
  refine ⟨lab5, quality5, fun _ => 1 / 2, bias5, biasVec5, Ω, inferInstance, P, w, hP, hw, hθ,
    hmodel, hS, filter_speciesTree5_treeAbCd, fun S hS' hne => ?_, ?_⟩
  · refine quartetSupport_lt_speciesTree5 (ε := 1 / 2) (by norm_num) (fun s hs hne r hr => ?_)
      (fun r hr => ?_) hS' hne
    · have hs0 := hmOther s hs hne 0
      rw [hlab0 s hs] at hs0
      rw [QuartetTree.alternatives_eq_pair (hlab s hs).1 (hlab s hs).2.1 (hlab s hs).2.2,
        mem_insert, mem_singleton] at hr
      change m r + 1 / 2 ≤ m s
      rcases hr with rfl | rfl
      · rw [hmOther s hs hne 1, hs0]
        norm_num
      · rw [hmOther s hs hne 2, hs0]
        norm_num
    · rw [alternatives_treeAbCd, mem_insert, mem_singleton] at hr
      change m r < m treeAbCd + 1 / 2
      rcases hr with rfl | rfl
      · rw [hm₀, hm₁]
        norm_num
      · rw [hm₀, hm₂]
        norm_num
  · change m treeAbCd < m treeAcBd
    rw [hm₀, hm₁]
    norm_num

end Wastral
