module

public import Wastral.Support.Model
public import Wastral.Support.Theorem1
public import Wastral.Score.Condition6
public import Phylogenetics.Tree.Splits
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Astral.Approach.Theorem2
public import Astral.Approach.Relabel

/-!
# Statistical consistency of weighted quartet estimators

Zhang, Mirarab 2022, the proof of Theorem 1 (supplement p. 29, equation (9)), Theorem 4's
condition (6) and Remark 1.

The proof of Theorem 1 reads "(3) guarantees a statistically consistent estimator of `S*`" as:
for every quartet `Q = {a, b, c, d}` with `S*↾Q = ab|cd`, the expected weight of `ab|cd` in a gene
exceeds that of `ac|bd` and that of `ad|bc`. This file states what this gives for the estimator
that maximizes the score (1), `W(S, 𝒢) = ∑_{G ∈ 𝒢} ∑_{Q ∈ Q(S)} w_G(S↾Q)`, when the genes are
independent and identically distributed.

* `IsIIDWeightSample P w`: the quartet weights `w i ω : QuartetTree X → ℝ` of the genes
  `i = 0, 1, 2, …` are independent, identically distributed and bounded by `1`.
* `sampleScore w k ω`: the total weight of each quartet tree over the first `k` genes; the score
  (1) of a tree `S` is `quartetSupport (sampleScore w k ω) S`.
* `IsUniqueOptimum c B`: `B` is the only binary tree of largest score.
* `Condition6 c S`: equation (6), `c(ab|cd) > max(c(ac|bd), c(ad|bc))` for every quartet tree
  `ab|cd` that `S` displays.

## Main statements

* `consistent_of_gap` (`eq:9`, `rem:1`): strict expected gaps for every quartet make `S*` the
  unique optimum, and make it satisfy (6), with probability tending to `1`.
* `inconsistent_of_reversed_gap` (`eq:9`): on four taxa, a reversed expected gap makes the
  probability that `S*` is optimal tend to `0`.
* `theorem1_four_taxa` (`thm:1`): at the point of the proof of Theorem 1 (`θ = 1/4`, `ᾱ = 1/2`,
  `β = 2/5`, worst-case bias), unweighted ASTRAL is inconsistent and wASTRAL-s is consistent.
* `theorem1_consistency` (`thm:1`): whenever the parameters of every quartet are in the strict
  `D'`, they are in the strict `D` and wASTRAL-s is consistent.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology
open MeasureTheory hiding condExp
open ProbabilityTheory

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Samples of quartet weights and the optimum of the score -/

/-- A sample of gene weights: the quartet weights `w i ω` of the genes `i = 0, 1, 2, …` are
measurable, independent, identically distributed, and bounded by `1` in absolute value (as the
weights (2)-(5) are). -/
structure IsIIDWeightSample (P : Measure Ω) (w : ℕ → Ω → QuartetTree X → ℝ) : Prop where
  measurable : ∀ i, Measurable (w i)
  indep : iIndepFun w P
  ident : ∀ i, IdentDistrib (w i) (w 0) P P
  bounded : ∀ i ω s, |w i ω s| ≤ 1

/-- The total weight `∑_{i < k} w_i(s)` of each quartet tree `s` over the first `k` genes. The
score (1) of a species tree `S` against these genes is `quartetSupport (sampleScore w k ω) S`. -/
def sampleScore (w : ℕ → Ω → QuartetTree X → ℝ) (k : ℕ) (ω : Ω) : QuartetTree X → ℝ :=
  fun s => ∑ i ∈ range k, w i ω s

/-- `B` is the unique optimum of the score for the quartet weights `c`: a binary tree whose
quartet support is larger than that of every other binary tree. -/
def IsUniqueOptimum (c : QuartetTree X → ℝ) (B : Finset (Finset X)) : Prop :=
  IsBinaryTree B ∧ ∀ T, IsBinaryTree T → T ≠ B → quartetSupport c T < quartetSupport c B

/-! ### The law of large numbers for the quartet weights -/

omit [Fintype X] in
/-- The weight of a quartet tree in a gene of the sample is measurable. -/
theorem IsIIDWeightSample.measurable_apply {P : Measure Ω} {w : ℕ → Ω → QuartetTree X → ℝ}
    (hw : IsIIDWeightSample P w) (i : ℕ) (s : QuartetTree X) : Measurable fun ω => w i ω s :=
  (measurable_pi_apply s).comp (hw.measurable i)

omit [Fintype X] in
/-- The total weight of a quartet tree over the first `k` genes is measurable. -/
theorem IsIIDWeightSample.measurable_sampleScore {P : Measure Ω}
    {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w) (k : ℕ) (s : QuartetTree X) :
    Measurable fun ω => sampleScore w k ω s :=
  Finset.measurable_sum _ fun i _ => hw.measurable_apply i s

omit [Fintype X] in
/-- **The strong law of large numbers for a quartet tree**: almost surely, the mean weight of a
quartet tree over the first `k` genes tends to its expected weight in a gene. -/
theorem IsIIDWeightSample.ae_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w) (s : QuartetTree X) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => sampleScore w k ω s / k) atTop (𝓝 (∫ ω, w 0 ω s ∂P)) := by
  have hint : Integrable (fun ω => w 0 ω s) P :=
    Integrable.of_bound (hw.measurable_apply 0 s).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hw.bounded 0 ω s)
  exact strong_law_ae_real (fun i ω => w i ω s) hint
    (fun i j hij => (hw.indep.indepFun hij).comp (measurable_pi_apply s) (measurable_pi_apply s))
    (fun i => (hw.ident i).comp (measurable_pi_apply s))

omit [Fintype X] in
/-- A strict gap between the expected weights of two quartet trees holds, almost surely, between
their total weights over the first `k` genes for all large `k`. -/
theorem IsIIDWeightSample.ae_eventually_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w) {s r : QuartetTree X}
    (h : ∫ ω, w 0 ω r ∂P < ∫ ω, w 0 ω s ∂P) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, sampleScore w k ω r < sampleScore w k ω s := by
  filter_upwards [hw.ae_tendsto s, hw.ae_tendsto r] with ω hs hr
  filter_upwards [(hs.sub hr).eventually (lt_mem_nhds (sub_pos.2 h)), eventually_gt_atTop 0]
    with k hk hk0
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  rwa [sub_pos, div_lt_div_iff_of_pos_right hkpos] at hk

/-! ### Condition (6) makes the tree the unique optimum -/

/-- **Condition (6) gives the unique optimum** (the per-quartet conditions are sufficient for (9)).
If each quartet tree of a binary tree `S` has a larger weight than either of its alternatives,
then `S` has a larger quartet support than every other binary tree. -/
theorem quartetSupport_lt_of_condition6 {c : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hc : Condition6 c S) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hne : T ≠ S) : quartetSupport c T < quartetSupport c S := by
  classical
  have hUs := hS.isUnrootedTree
  have hU := hT.isUnrootedTree
  -- the quartet tree of `S` on the four taxa of `q`
  let star : QuartetTree X → QuartetTree X := fun q => (hS.exists_displays q.card_taxa).choose
  have hstar : ∀ q, star q ∈ treesOn q.taxa ∧ Displays S (star q) := fun q =>
    (hS.exists_displays q.card_taxa).choose_spec
  have hlt : ∀ q, q ≠ star q → c q < c (star q) := fun q h =>
    hc (star q) (hstar q).2 q (QuartetTree.mem_alternatives.2
      ⟨(mem_treesOn.1 (hstar q).1).symm, h⟩)
  have hle : ∀ q, c q ≤ c (star q) := fun q => by
    by_cases h : q = star q
    · rw [← h]
    · exact (hlt q h).le
  -- `T` displays a quartet tree that `S` does not
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q, Displays T q ∧ ¬ Displays S q := by
    by_contra hno
    push Not at hno
    exact hne (Astral.eq_of_forall_displays hT hS hno)
  have hq₀s : q₀ ≠ star q₀ := fun h => hq₀' (h ▸ (hstar q₀).2)
  unfold quartetSupport
  rw [← sum_filter, ← sum_filter]
  calc ∑ q ∈ univ.filter (fun q => Displays T q), c q
      < ∑ q ∈ univ.filter (fun q => Displays T q), c (star q) :=
        sum_lt_sum (fun q _ => hle q) ⟨q₀, mem_filter.2 ⟨mem_univ _, hq₀⟩, hlt q₀ hq₀s⟩
    _ = ∑ q ∈ univ.filter (fun q => Displays S q), c q := by
        refine sum_bij (fun q _ => star q) (fun q _ => mem_filter.2 ⟨mem_univ _, (hstar q).2⟩)
          (fun q hq q' hq' h => ?_) (fun q' hq' => ?_) (fun _ _ => rfl)
        · have ht : q.taxa = q'.taxa := by
            rw [← mem_treesOn.1 (hstar q).1, ← mem_treesOn.1 (hstar q').1, h]
          exact hU.displays_unique (mem_filter.1 hq).2 (mem_filter.1 hq').2 ht
        · obtain ⟨q, hq, hdq⟩ := hT.exists_displays q'.card_taxa
          refine ⟨q, mem_filter.2 ⟨mem_univ _, hdq⟩, ?_⟩
          have ht : (star q).taxa = q'.taxa := by
            rw [mem_treesOn.1 (hstar q).1, mem_treesOn.1 hq]
          exact hUs.displays_unique (hstar q).2 (mem_filter.1 hq').2 ht

/-- A binary tree satisfying condition (6) for the weights `c` is their unique optimum. -/
theorem isUniqueOptimum_of_condition6 {c : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hc : Condition6 c S) : IsUniqueOptimum c S :=
  ⟨hS, fun _ hT hne => quartetSupport_lt_of_condition6 hS hc hT hne⟩

/-! ### Consistency from the expected gaps -/

/-- **Sufficiency of the quartet gaps** (`eq:9`; `rem:1`, first part). If `S*` is binary and, for
every quartet tree `s` that `S*` displays, the expected weight of `s` in a gene exceeds that of
each alternative, then with probability tending to `1` as the number `k` of genes grows, `S*` is
the unique optimum of the score and satisfies condition (6). The paper states the gaps with `≥`;
consistency needs them strict (E6). -/
theorem consistent_of_gap {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w) {S : Finset (Finset X)}
    (hS : IsBinaryTree S)
    (hgap : ∀ s, Displays S s → ∀ r ∈ s.alternatives, ∫ ω, w 0 ω r ∂P < ∫ ω, w 0 ω s ∂P) :
    Tendsto (fun k => P {ω | IsUniqueOptimum (sampleScore w k ω) S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | Condition6 (sampleScore w k ω) S}) atTop (𝓝 1) := by
  -- almost surely, for all large `k`, every gap of the expectations holds in the sample
  have hall : ∀ᵐ ω ∂P, ∀ s r : QuartetTree X, Displays S s → r ∈ s.alternatives →
      ∀ᶠ k in atTop, sampleScore w k ω r < sampleScore w k ω s := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun r => ?_
    by_cases hs : Displays S s
    · by_cases hr : r ∈ s.alternatives
      · filter_upwards [hw.ae_eventually_lt (hgap s hs r hr)] with ω hω _ _ using hω
      · exact ae_of_all _ fun _ _ h => absurd h hr
    · exact ae_of_all _ fun _ h => absurd h hs
  have h6 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Condition6 (sampleScore w k ω) S := by
    filter_upwards [hall] with ω hω
    have hev : ∀ᶠ k in atTop, ∀ s r : QuartetTree X, Displays S s → r ∈ s.alternatives →
        sampleScore w k ω r < sampleScore w k ω s := by
      refine eventually_all.2 fun s => eventually_all.2 fun r => ?_
      by_cases hs : Displays S s
      · by_cases hr : r ∈ s.alternatives
        · filter_upwards [hω s r hs hr] with k hk _ _ using hk
        · exact Eventually.of_forall fun _ _ h => absurd h hr
      · exact Eventually.of_forall fun _ h => absurd h hs
    filter_upwards [hev] with k hk s hs r hr using hk s r hs hr
  refine ⟨Astral.tendsto_measure_of_ae_eventually ?_, Astral.tendsto_measure_of_ae_eventually h6⟩
  filter_upwards [h6] with ω hω
  filter_upwards [hω] with k hk using isUniqueOptimum_of_condition6 hS hk

/-! ### Four taxa -/

/-- On four taxa, every quartet tree has all the taxa. -/
theorem QuartetTree.taxa_eq_univ (hX : Fintype.card X = 4) (s : QuartetTree X) :
    s.taxa = univ :=
  eq_univ_of_card _ (by rw [s.card_taxa, hX])

/-- On four taxa, the quartet support of a tree displaying `s` is the weight of `s`. -/
theorem quartetSupport_eq_of_card_four (hX : Fintype.card X = 4) {T : Finset (Finset X)}
    (hT : IsUnrootedTree T) {s : QuartetTree X} (hs : Displays T s) (c : QuartetTree X → ℝ) :
    quartetSupport c T = c s := by
  classical
  unfold quartetSupport
  rw [sum_eq_single s (fun q _ hq => ite_eq_right_iff.2 fun hdq => absurd (hT.displays_unique hdq hs
    (by rw [QuartetTree.taxa_eq_univ hX, QuartetTree.taxa_eq_univ hX])) hq)
    (fun h => absurd (mem_univ s) h)]
  exact ite_eq_left_iff.2 fun h => absurd hs h

/-- Every alternative `r` of a quartet tree `s` is the image of `s` under a permutation of the
taxa (a transposition of a taxon of each cherry). -/
theorem exists_perm_quartetEquiv_eq {s r : QuartetTree X} (hr : r ∈ s.alternatives) :
    ∃ π : Equiv.Perm X, Astral.quartetEquiv π s = r := by
  obtain ⟨hrt, hrs⟩ := QuartetTree.mem_alternatives.1 hr
  obtain ⟨B, C, hs, hB, hC, hBC, hst⟩ := s.exists_eq_pair
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hB
  -- the cherry `{a, x}` of `r`
  have har : a ∈ r.taxa := by rw [hrt, hst]; simp
  obtain ⟨R, hR, haR⟩ : ∃ R ∈ r.val, a ∈ R := by
    simpa [QuartetTree.taxa, mem_sup] using har
  obtain ⟨x, hx⟩ : ∃ x, R.erase a = {x} :=
    card_eq_one.1 (by rw [card_erase_of_mem haR, r.card_of_mem hR])
  have hRe : R = {a, x} := by rw [← hx, insert_erase haR]
  have hxa : x ≠ a := by
    intro h
    have : x ∈ R.erase a := by simp [hx]
    exact (mem_erase.1 this).1 h
  have hxb : x ≠ b := by
    rintro rfl
    exact hrs (QuartetTree.eq_of_taxa_eq_of_mem hrt (hRe ▸ hR) (by rw [hs]; simp))
  have hxt : x ∈ s.taxa := by
    rw [← hrt]
    exact r.subset_taxa hR (by rw [hRe]; simp)
  have hbt : b ∈ s.taxa := by rw [hst]; simp
  refine ⟨Equiv.swap b x, QuartetTree.eq_of_taxa_eq_of_mem (B := {a, x}) ?_ ?_ (hRe ▸ hR)⟩
  · -- the transposition of two taxa of `s` fixes its taxa
    simp only [Astral.quartetEquiv, Equiv.coe_fn_mk, QuartetTree.map_taxa, hrt]
    refine eq_of_subset_of_card_le (fun y hy => ?_)
      (card_image_of_injective _ (Equiv.injective _)).ge
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hxt
    · exact hbt
    · exact hz
  · simp only [Astral.quartetEquiv, Equiv.coe_fn_mk, QuartetTree.map_val, hs]
    refine mem_image.2 ⟨{a, b}, by simp, ?_⟩
    rw [image_insert, image_singleton, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hxa)]

/-- For every alternative `r` of a quartet tree displayed by a binary tree, some binary tree
displays `r`. -/
theorem exists_isBinaryTree_displays_alternative {S : Finset (Finset X)} (hS : IsBinaryTree S)
    {s r : QuartetTree X} (hs : Displays S s) (hr : r ∈ s.alternatives) :
    ∃ T, IsBinaryTree T ∧ Displays T r := by
  obtain ⟨π, hπ⟩ := exists_perm_quartetEquiv_eq hr
  refine ⟨Astral.relabel π S, Astral.isBinaryTree_relabel π hS, ?_⟩
  rw [← hπ]
  exact (Astral.displays_relabel π S s).2 hs

/-- **Necessity of the quartet gaps on four taxa** (`eq:9`). On four taxa, if `S*` is binary and
some alternative `r` of its quartet tree `s` has a strictly larger expected weight, then the
probability that `S*` is an optimum of the score tends to `0`: the estimator is inconsistent. The
paper calls the per-quartet gaps necessary for the quartets whose internal path is one branch of
`S*`. On more taxa a reversed gap on one quartet does not by itself make another tree score higher
(the other quartets crossing that branch can compensate; `eq9_necessity_false` on five taxa), so
the necessity is stated on four taxa, where the binary trees are the three quartet trees. -/
theorem inconsistent_of_reversed_gap (hX : Fintype.card X = 4) {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w)
    {S : Finset (Finset X)} (hS : IsBinaryTree S) {s r : QuartetTree X} (hs : Displays S s)
    (hr : r ∈ s.alternatives) (hgap : ∫ ω, w 0 ω s ∂P < ∫ ω, w 0 ω r ∂P) :
    Tendsto (fun k => P {ω | IsWQCOptimal (sampleScore w k ω) S}) atTop (𝓝 0) := by
  -- the binary tree `T` of `r` has the score of `r`, and `S` that of `s`
  obtain ⟨T, hT, hTr⟩ := exists_isBinaryTree_displays_alternative hS hs hr
  let M : ℕ → Set Ω := fun k => {ω | sampleScore w k ω s < sampleScore w k ω r}
  have hM : Tendsto (fun k => P (M k)) atTop (𝓝 1) :=
    Astral.tendsto_measure_of_ae_eventually (hw.ae_eventually_lt hgap)
  have hMc : Tendsto (fun k => P (M k)ᶜ) atTop (𝓝 0) := by
    have hmeas : ∀ k, MeasurableSet (M k) := fun k =>
      measurableSet_lt (hw.measurable_sampleScore k s) (hw.measurable_sampleScore k r)
    simp_rw [prob_compl_eq_one_sub (hmeas _)]
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hM (Or.inl ENNReal.one_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMc (fun _ => zero_le)
    (fun k => measure_mono fun ω hω hlt => ?_)
  have hle := hω.2 T hT
  rw [quartetSupport_eq_of_card_four hX hS.isUnrootedTree hs,
    quartetSupport_eq_of_card_four hX hT.isUnrootedTree hTr] at hle
  exact absurd hle (not_le.2 hlt)

/-! ### Samples of the support model -/

/-- The indicator `δ_G(j)` is measurable on the sample space of the support model. -/
theorem measurable_onSample_deltaEst (j : Fin 3) : Measurable (onSample (deltaEst j)) :=
  (continuous_onSample (continuous_deltaEst j)).measurable

/-- The weight `w_G(j)` is measurable on the sample space of the support model. -/
theorem measurable_onSample_weightEst (p : Fin 3 → ℝ) (j : Fin 3) :
    Measurable (onSample (weightEst p j)) :=
  (continuous_onSample (continuous_weightEst p j)).measurable

/-- The indicator `δ_G(j)` is at most `1` in absolute value. -/
theorem abs_onSample_deltaEst_le (j : Fin 3) (x : ℝ × Fin 3 × Fin 3) :
    |onSample (deltaEst j) x| ≤ 1 := by
  simp only [onSample, deltaEst]
  split_ifs <;> simp

/-- For a quality in `[0, 1]` and a bias vector, the weight `w_G(j)` is in `[0, 1]`. -/
theorem abs_onSample_weightEst_le {p : Fin 3 → ℝ} {β : ℝ} (hp : IsBiasBounded p β) (j : Fin 3)
    {x : ℝ × Fin 3 × Fin 3} (hx : x.1 ∈ Set.Icc (0 : ℝ) 1) :
    |onSample (weightEst p j) x| ≤ 1 := by
  have h0 := estProb_nonneg hp hx x.2.1 x.2.2
  have h1 := estProb_le_one hp hx x.2.1 x.2.2
  simp only [onSample, weightEst]
  split_ifs
  · rw [abs_of_nonneg h0]
    exact h1
  · simp

/-- The outcome `(α, t, e)` with its quality clamped to `[0, 1]`. -/
def clampSample (x : ℝ × Fin 3 × Fin 3) : ℝ × Fin 3 × Fin 3 := (max 0 (min x.1 1), x.2)

theorem measurable_clampSample : Measurable clampSample := by
  unfold clampSample
  fun_prop

/-- The clamped quality is in `[0, 1]`. -/
theorem clampSample_mem (x : ℝ × Fin 3 × Fin 3) : (clampSample x).1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Clamping fixes the outcomes whose quality is in `[0, 1]`. -/
theorem clampSample_of_mem {x : ℝ × Fin 3 × Fin 3} (h : x.1 ∈ Set.Icc (0 : ℝ) 1) :
    clampSample x = x := by
  obtain ⟨a, b⟩ := x
  simp only [clampSample, min_eq_left h.2, max_eq_right h.1]

/-- Under the support model, clamping changes the outcome only on a null set. -/
theorem ae_clampSample_eq {μ : Measure ℝ} (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) :
    ∀ᵐ x ∂supportModel μ θ p, clampSample x = x :=
  (ae_supportModel_mem_Icc hμ hθ hp).mono fun _ hx => clampSample_of_mem hx

/-- A measurable random quantity of the support model that is at most `1` in absolute value for
the qualities in `[0, 1]` is integrable. -/
theorem integrable_onSample {μ : Measure ℝ} (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β)
    [IsFiniteMeasure (supportModel μ θ p)] {f : ℝ → Fin 3 → Fin 3 → ℝ}
    (hf : Measurable (onSample f))
    (hb : ∀ x : ℝ × Fin 3 × Fin 3, x.1 ∈ Set.Icc (0 : ℝ) 1 → |onSample f x| ≤ 1) :
    Integrable (onSample f) (supportModel μ θ p) :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    ((ae_supportModel_mem_Icc hμ hθ hp).mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hb x hx)

/-- The expectation of a random quantity of a clamped outcome of the support model is its
expectation under the support model. -/
theorem integral_onSample_clampSample {P : Measure Ω} {μ : Measure ℝ}
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) {g : Ω → ℝ × Fin 3 × Fin 3}
    (hg : Measurable g) (hlaw : P.map g = supportModel μ θ p) {f : ℝ → Fin 3 → Fin 3 → ℝ}
    (hf : Measurable (onSample f)) :
    ∫ ω, onSample f (clampSample (g ω)) ∂P = ∫ x, onSample f x ∂supportModel μ θ p := by
  calc ∫ ω, onSample f (clampSample (g ω)) ∂P
      = ∫ y, onSample f (clampSample y) ∂(P.map g) :=
        (integral_map hg.aemeasurable (hf.comp measurable_clampSample).aestronglyMeasurable).symm
    _ = ∫ x, onSample f x ∂supportModel μ θ p := by
        rw [hlaw]
        exact integral_congr_ae ((ae_clampSample_eq hμ hθ hp).mono fun x hx => by simp only [hx])

omit [Fintype X] in
/-- Samples of quartet weights that agree almost surely give the same probabilities to every
property of the total weights. -/
theorem measure_sampleScore_congr {P : Measure Ω} {w w' : ℕ → Ω → QuartetTree X → ℝ}
    (h : ∀ᵐ ω ∂P, ∀ i, w i ω = w' i ω) (Φ : (QuartetTree X → ℝ) → Prop) (k : ℕ) :
    P {ω | Φ (sampleScore w k ω)} = P {ω | Φ (sampleScore w' k ω)} := by
  refine measure_congr (Filter.eventuallyEqSet_iff.2 (h.mono fun ω hω => ?_))
  have he : sampleScore w k ω = sampleScore w' k ω :=
    funext fun s => sum_congr rfl fun i _ => by rw [hω i]
  exact Iff.of_eq (congrArg Φ he)

/-- The alternatives of a quartet tree are any two distinct alternatives. -/
theorem QuartetTree.alternatives_eq_pair {s r₁ r₂ : QuartetTree X} (h₁ : r₁ ∈ s.alternatives)
    (h₂ : r₂ ∈ s.alternatives) (hne : r₁ ≠ r₂) : s.alternatives = {r₁, r₂} := by
  refine (eq_of_subset_of_card_le (fun r hr => ?_) ?_).symm
  · rcases mem_insert.1 hr with rfl | hr
    · exact h₁
    · rw [mem_singleton.1 hr]
      exact h₂
  · rw [s.card_alternatives, card_pair hne]

/-! ### Theorem 1 on four taxa -/

/-- The species tree `01|23` on the four taxa `Fin 4`, given by the sides of its splits. -/
def speciesTree4 : Finset (Finset (Fin 4)) :=
  unroot {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

/-- The three quartet trees on `Fin 4`, labelled as in `Wastral.Support.Model`: `0` is the
species tree's `01|23`, `1` is `02|13`, `2` is `03|12`. -/
def quartet4 : Fin 3 → QuartetTree (Fin 4) :=
  ![quartetTree 0 1 2 3 (by decide), quartetTree 0 2 1 3 (by decide),
    quartetTree 0 3 1 2 (by decide)]

/-- The quartet weights of a gene on `Fin 4` from an outcome `x = (α, t, e)` of the support model:
the quartet tree `quartet4 j` gets `f j α t e` (`deltaEst j` for unweighted ASTRAL,
`weightEst p j` for wASTRAL-s). -/
def quartetWeights4 (f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ) (x : ℝ × Fin 3 × Fin 3) :
    QuartetTree (Fin 4) → ℝ :=
  fun s => ∑ j, if s = quartet4 j then onSample (f j) x else 0

/-- The three quartet trees on `Fin 4` are distinct. -/
theorem quartet4_injective : Function.Injective quartet4 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg Subtype.val h) (by decide)

/-- `01|23` is a binary tree. -/
theorem isBinaryTree_speciesTree4 : IsBinaryTree speciesTree4 := by
  rw [isBinaryTree_iff]
  refine ⟨{univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}, ?_, rfl⟩
  unfold IsBinaryHierarchy IsHierarchy
  decide

/-- The species tree `01|23` displays the quartet tree `01|23`. -/
theorem displays_speciesTree4 : Displays speciesTree4 (quartet4 0) := by
  simp only [quartet4, speciesTree4, Matrix.cons_val_zero]
  rw [displays_unroot_quartetTree_iff]
  decide

/-- The only quartet tree that `01|23` displays is `01|23`. -/
theorem displays_speciesTree4_iff {s : QuartetTree (Fin 4)} :
    Displays speciesTree4 s ↔ s = quartet4 0 := by
  refine ⟨fun h => isBinaryTree_speciesTree4.isUnrootedTree.displays_unique h
    displays_speciesTree4 ?_, fun h => h ▸ displays_speciesTree4⟩
  rw [QuartetTree.taxa_eq_univ (Fintype.card_fin 4), QuartetTree.taxa_eq_univ (Fintype.card_fin 4)]

/-- `02|13` and `03|12` are alternatives of `01|23`. -/
theorem quartet4_mem_alternatives {j : Fin 3} (hj : j ≠ 0) :
    quartet4 j ∈ (quartet4 0).alternatives := by
  refine QuartetTree.mem_alternatives.2 ⟨?_, fun h => hj (quartet4_injective h)⟩
  rw [QuartetTree.taxa_eq_univ (Fintype.card_fin 4), QuartetTree.taxa_eq_univ (Fintype.card_fin 4)]

/-- The alternatives of `01|23` are `02|13` and `03|12`. -/
theorem alternatives_quartet4 : (quartet4 0).alternatives = {quartet4 1, quartet4 2} :=
  QuartetTree.alternatives_eq_pair (quartet4_mem_alternatives (by decide))
    (quartet4_mem_alternatives (by decide)) (fun h => absurd (quartet4_injective h) (by decide))

/-- The weight of the quartet tree `quartet4 j` is the `j`-th weight of the outcome. -/
theorem quartetWeights4_quartet4 (f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ) (x : ℝ × Fin 3 × Fin 3)
    (j : Fin 3) : quartetWeights4 f x (quartet4 j) = onSample (f j) x := by
  simp [quartetWeights4, quartet4_injective.eq_iff]

/-- The weights of a gene on `Fin 4` are measurable in the outcome. -/
theorem measurable_quartetWeights4 {f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ}
    (hf : ∀ j, Measurable (onSample (f j))) : Measurable (quartetWeights4 f) := by
  refine Measurable.of_eval fun s => Finset.measurable_sum _ fun j _ => ?_
  by_cases h : s = quartet4 j
  · simp only [h, ↓reduceIte]
    exact hf j
  · simp only [h, ↓reduceIte]
    exact measurable_const

/-- The weights of a gene on `Fin 4` are at most `1` in absolute value when the weights of the
outcome are. -/
theorem abs_quartetWeights4_le {f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ} {x : ℝ × Fin 3 × Fin 3}
    (hf : ∀ j, |onSample (f j) x| ≤ 1) (s : QuartetTree (Fin 4)) :
    |quartetWeights4 f x s| ≤ 1 := by
  by_cases h : ∃ j, s = quartet4 j
  · obtain ⟨j, rfl⟩ := h
    rw [quartetWeights4_quartet4]
    exact hf j
  · push Not at h
    simp [quartetWeights4, h]

/-- **Theorem 1 on four taxa** (`thm:1`, "there exist conditions where (3) guarantee a
statistically consistent estimator of `S*` but (2) does not"). Let the genes be independent, each
with the law of the MSC+Error+Support model for the species tree `01|23` with `θ = 1/4` (an
internal branch of `-ln 0.75` coalescent units), a quality `α` of mean `1/2` (any law on
`[0, 1]`, for instance `Beta(1/2, 1/2)`) and the worst-case bias `β = 2/5`, the point of the proof
of Theorem 1. Then the probability that the species tree is an optimum of the unweighted score
(2) tends to `0`, and the probability that it is the unique optimum of the score weighted by
support (3) tends to `1`. -/
theorem theorem1_four_taxa {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hmean : ∫ α, α ∂μ = 1 / 2)
    {g : ℕ → Ω → ℝ × Fin 3 × Fin 3} (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g P)
    (hlaw : ∀ i, P.map (g i) = supportModel μ (1 / 4) (worstP (2 / 5))) :
    Tendsto (fun k => P {ω | IsWQCOptimal
        (sampleScore (fun i ω => quartetWeights4 deltaEst (g i ω)) k ω) speciesTree4})
        atTop (𝓝 0) ∧
      Tendsto (fun k => P {ω | IsUniqueOptimum
        (sampleScore (fun i ω => quartetWeights4 (weightEst (worstP (2 / 5))) (g i ω)) k ω)
          speciesTree4}) atTop (𝓝 1) := by
  set p : Fin 3 → ℝ := worstP (2 / 5) with hp_def
  have hθ : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : IsBiasBounded p (2 / 5) := by
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> norm_num [hp_def, worstP]
    · norm_num [hp_def, worstP, Fin.sum_univ_three]
    · fin_cases i <;> norm_num [hp_def, worstP, abs_le]
  have := isProbabilityMeasure_supportModel hμ hθ hp
  -- the outcomes with their qualities clamped to `[0, 1]`, equal to them almost surely
  let g' : ℕ → Ω → ℝ × Fin 3 × Fin 3 := fun i ω => clampSample (g i ω)
  have hae : ∀ᵐ ω ∂P, ∀ i, g' i ω = g i ω := ae_all_iff.2 fun i =>
    ae_of_ae_map (hg i).aemeasurable (by rw [hlaw i]; exact ae_clampSample_eq hμ hθ hp)
  have hcongr : ∀ (f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ) (Φ : (QuartetTree (Fin 4) → ℝ) → Prop)
      (k : ℕ), P {ω | Φ (sampleScore (fun i ω => quartetWeights4 f (g i ω)) k ω)} =
        P {ω | Φ (sampleScore (fun i ω => quartetWeights4 f (g' i ω)) k ω)} := fun f Φ k =>
    measure_sampleScore_congr (hae.mono fun ω hω i => by rw [hω i]) Φ k
  -- the clamped weights form a sample
  have hsample : ∀ f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ, (∀ j, Measurable (onSample (f j))) →
      (∀ j (x : ℝ × Fin 3 × Fin 3), x.1 ∈ Set.Icc (0 : ℝ) 1 → |onSample (f j) x| ≤ 1) →
      IsIIDWeightSample P (fun i ω => quartetWeights4 f (g' i ω)) := by
    intro f hfm hfb
    have hm : Measurable (fun x => quartetWeights4 f (clampSample x)) :=
      (measurable_quartetWeights4 hfm).comp measurable_clampSample
    refine ⟨fun i => hm.comp (hg i), hind.comp (fun _ x => quartetWeights4 f (clampSample x))
      (fun _ => hm), fun i => ?_, fun i ω s => abs_quartetWeights4_le
        (fun j => hfb j _ (clampSample_mem _)) s⟩
    have hid : IdentDistrib (g i) (g 0) P P :=
      ⟨(hg i).aemeasurable, (hg 0).aemeasurable, by rw [hlaw i, hlaw 0]⟩
    exact hid.comp hm
  -- the expected weights are those of the support model
  have hint : ∀ (f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ), (∀ j, Measurable (onSample (f j))) →
      ∀ j, ∫ ω, quartetWeights4 f (g' 0 ω) (quartet4 j) ∂P =
        ∫ x, onSample (f j) x ∂supportModel μ (1 / 4) p := by
    intro f hfm j
    simp only [g', quartetWeights4_quartet4]
    exact integral_onSample_clampSample hμ hθ hp (hg 0) (hlaw 0) (hfm j)
  have hd := hsample deltaEst measurable_onSample_deltaEst
    (fun j x _ => abs_onSample_deltaEst_le j x)
  have hw := hsample (weightEst p) (measurable_onSample_weightEst p)
    (fun j _ hx => abs_onSample_weightEst_le hp j hx)
  have hS := isBinaryTree_speciesTree4
  refine ⟨?_, ?_⟩
  · -- unweighted: the gap is the exact worst-case value `θ ᾱ - (2/3)(1 - ᾱ) β = -1/120`
    have hμI : ∀ᵐ α ∂μ, α ∈ Set.Icc (0 : ℝ) 1 := ae_iff.2 hμ
    have hid : Integrable (fun α : ℝ => α) μ :=
      Integrable.of_bound measurable_id.aestronglyMeasurable 1 (hμI.mono fun α hα => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hα.1], hα.2⟩)
    have hgap : ∫ x, onSample (deltaEst 0) x ∂supportModel μ (1 / 4) p -
        ∫ x, onSample (deltaEst 1) x ∂supportModel μ (1 / 4) p = -1 / 120 := by
      have hb : ∀ j (x : ℝ × Fin 3 × Fin 3), x.1 ∈ Set.Icc (0 : ℝ) 1 →
          |onSample (deltaEst j) x| ≤ 1 := fun j x _ => abs_onSample_deltaEst_le j x
      rw [← integral_sub (integrable_onSample hμ hθ hp (measurable_onSample_deltaEst 0) (hb 0))
        (integrable_onSample hμ hθ hp (measurable_onSample_deltaEst 1) (hb 1))]
      have hF : Measurable fun x => onSample (deltaEst 0) x - onSample (deltaEst 1) x :=
        (measurable_onSample_deltaEst 0).sub (measurable_onSample_deltaEst 1)
      rw [integral_supportModel hμ hθ hp hF ⟨2, fun x => by
        have h0 := abs_onSample_deltaEst_le 0 x
        have h1 := abs_onSample_deltaEst_le 1 x
        calc |onSample (deltaEst 0) x - onSample (deltaEst 1) x|
            ≤ |onSample (deltaEst 0) x| + |onSample (deltaEst 1) x| := abs_sub _ _
          _ ≤ 2 := by linarith⟩]
      have hce : ∀ α, condExp (1 / 4) p
          (fun α t e => onSample (deltaEst 0) (α, t, e) - onSample (deltaEst 1) (α, t, e)) α =
            (1 / 4 + 2 / 3 * (2 / 5)) * α + -(2 / 3 * (2 / 5)) := by
        intro α
        simp [condExp, onSample, deltaEst, estProb, mscProb, hp_def, worstP, Fin.sum_univ_three]
        ring
      simp only [hce]
      rw [integral_add (hid.const_mul _) (integrable_const _), integral_const_mul, hmean,
        integral_const, probReal_univ, one_smul]
      norm_num
    refine inconsistent_of_reversed_gap (Fintype.card_fin 4) hd hS displays_speciesTree4
      (quartet4_mem_alternatives (j := 1) (by decide)) ?_ |>.congr fun k =>
      (hcongr deltaEst (fun c => IsWQCOptimal c speciesTree4) k).symm
    rw [hint deltaEst measurable_onSample_deltaEst, hint deltaEst measurable_onSample_deltaEst]
    linarith
  · -- weighted: Proposition 1 bounds the gaps by `7/720 + 19σ²/180 > 0`
    refine (consistent_of_gap hw hS fun s hs r hr => ?_).1.congr fun k =>
      (hcongr (weightEst p) (fun c => IsUniqueOptimum c speciesTree4) k).symm
    rw [displays_speciesTree4_iff.1 hs] at hr ⊢
    have hb : ∀ j (x : ℝ × Fin 3 × Fin 3), x.1 ∈ Set.Icc (0 : ℝ) 1 →
        |onSample (weightEst p j) x| ≤ 1 := fun j _ hx => abs_onSample_weightEst_le hp j hx
    have hgap : ∀ j : Fin 3, j ≠ 0 → ∫ x, onSample (weightEst p j) x ∂supportModel μ (1 / 4) p <
        ∫ x, onSample (weightEst p 0) x ∂supportModel μ (1 / 4) p := by
      intro j hj
      have h1 := prop1_weighted hμ hθ hp (by norm_num) hj
      rw [hmean] at h1
      have h2 : ∫ x, onSample (weightEst p 0 - weightEst p j) x ∂supportModel μ (1 / 4) p =
          ∫ x, onSample (weightEst p 0) x ∂supportModel μ (1 / 4) p -
            ∫ x, onSample (weightEst p j) x ∂supportModel μ (1 / 4) p :=
        integral_sub (integrable_onSample hμ hθ hp (measurable_onSample_weightEst p 0) (hb 0))
          (integrable_onSample hμ hθ hp (measurable_onSample_weightEst p j) (hb j))
      have hv := variance_nonneg id μ
      rw [h2] at h1
      nlinarith
    rw [alternatives_quartet4, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [hint _ (measurable_onSample_weightEst p), hint _ (measurable_onSample_weightEst p)]
      exact hgap 1 (by decide)
    · rw [hint _ (measurable_onSample_weightEst p), hint _ (measurable_onSample_weightEst p)]
      exact hgap 2 (by decide)

/-- The genes of `theorem1_four_taxa` exist: for every valid set of parameters, some probability
space carries an independent sequence of outcomes of the support model. -/
theorem exists_supportModel_sample {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (g : ℕ → Ω' → ℝ × Fin 3 × Fin 3),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (g i)) ∧ iIndepFun g P ∧
        ∀ i, P.map (g i) = supportModel μ θ p := by
  have := isProbabilityMeasure_supportModel hμ hθ hp
  exact ⟨ℕ → ℝ × Fin 3 × Fin 3, MeasurableSpace.pi, Measure.infinitePi fun _ => supportModel μ θ p,
    fun i ω => ω i, inferInstance, fun i => measurable_pi_apply i,
    iIndepFun_infinitePi (P := fun _ => supportModel μ θ p) (X := fun _ x => x)
      (fun _ => measurable_id),
    fun i => Measure.infinitePi_map_eval _ i⟩

/-! ### Theorem 1 on any number of taxa -/

/-- The parameters `(θ_Q, ᾱ_Q, σ_α, β_Q)` of the quartet of a quartet tree `s`, with `ᾱ_Q` the mean
and `σ_α` the standard deviation of the quality law `μ s`. -/
def quartetParams (μ : QuartetTree X → Measure ℝ) (θ β : QuartetTree X → ℝ) (s : QuartetTree X) :
    ℝ × ℝ × ℝ × ℝ :=
  (θ s, ∫ α, α ∂μ s, √(variance id (μ s)), β s)

/-- The weights of a sample follow the support model on every quartet of `S`: for each quartet
tree `s` that `S` displays, with its alternatives labelled `lab s 1`, `lab s 2` (and `lab s 0 = s`),
the law of the weights `(w_0(lab s j))_j` of a gene is that of `(w_G(j))_j` under
`supportModel (μ s) (θ s) (p s)`. Each `p s` is a bias vector with bias at most `β s`, and each
`μ s` is a probability measure on `[0, 1]`. -/
structure FollowsSupportModel (P : Measure Ω) (w : ℕ → Ω → QuartetTree X → ℝ)
    (S : Finset (Finset X)) (lab : QuartetTree X → Fin 3 → QuartetTree X)
    (μ : QuartetTree X → Measure ℝ) (θ β : QuartetTree X → ℝ) (p : QuartetTree X → Fin 3 → ℝ) :
    Prop where
  lab_zero : ∀ s, Displays S s → lab s 0 = s
  lab_alt : ∀ s, Displays S s → lab s 1 ∈ s.alternatives ∧ lab s 2 ∈ s.alternatives
  lab_ne : ∀ s, Displays S s → lab s 1 ≠ lab s 2
  prob : ∀ s, Displays S s → IsProbabilityMeasure (μ s)
  support : ∀ s, Displays S s → μ s (Set.Icc 0 1)ᶜ = 0
  bias : ∀ s, Displays S s → IsBiasBounded (p s) (β s)
  law : ∀ s, Displays S s →
    P.map (fun ω j => w 0 ω (lab s j)) =
      (supportModel (μ s) (θ s) (p s)).map fun x j => onSample (weightEst (p s) j) x

/-- **wASTRAL-s is consistent on the strict `D`** (`thm:1`, `rem:1`). Let `S*` be binary and let the
support weights of independent, identically distributed genes follow the support model on every
quartet. If the parameters of every quartet are in the strict `D` (Proposition 1 guarantees
wASTRAL-s a positive expected gap on every quartet), then with probability tending to `1`, `S*` is
the unique optimum of the score weighted by support (3) and satisfies condition (6). The strict `D`
contains parameters outside the strict `D'` (`theorem1_strict`), where Proposition 1 gives
unweighted ASTRAL no guarantee. -/
theorem consistent_of_DStrict {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset (Finset X)}
    (hS : IsBinaryTree S) {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : FollowsSupportModel P w S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DStrict _) :
    Tendsto (fun k => P {ω | IsUniqueOptimum (sampleScore w k ω) S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | Condition6 (sampleScore w k ω) S}) atTop (𝓝 1) := by
  refine consistent_of_gap hw hS fun s hs r hr => ?_
  -- Proposition 1 makes every expected gap positive
  obtain ⟨⟨⟨hθ0, hθ1⟩, -, -, ⟨-, hβ1⟩⟩, hpos⟩ := hD ⟨s, hs⟩
  simp only [quartetParams] at hθ0 hθ1 hβ1 hpos
  have := hmodel.prob s hs
  have := isProbabilityMeasure_supportModel (hmodel.support s hs) ⟨hθ0, hθ1⟩ (hmodel.bias s hs)
  have hint : ∀ j, ∫ ω, w 0 ω (lab s j) ∂P =
      ∫ x, onSample (weightEst (p s) j) x ∂supportModel (μ s) (θ s) (p s) := by
    intro j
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
  have hb : ∀ j (x : ℝ × Fin 3 × Fin 3), x.1 ∈ Set.Icc (0 : ℝ) 1 →
      |onSample (weightEst (p s) j) x| ≤ 1 := fun j _ hx =>
    abs_onSample_weightEst_le (hmodel.bias s hs) j hx
  have hgap : ∀ j : Fin 3, j ≠ 0 → ∫ ω, w 0 ω (lab s j) ∂P < ∫ ω, w 0 ω (lab s 0) ∂P := by
    intro j hj
    rw [hint, hint]
    have h1 := prop1_weighted (hmodel.support s hs) ⟨hθ0, hθ1⟩ (hmodel.bias s hs) hβ1 hj
    have h2 : ∫ x, onSample (weightEst (p s) 0 - weightEst (p s) j) x
          ∂supportModel (μ s) (θ s) (p s) =
        ∫ x, onSample (weightEst (p s) 0) x ∂supportModel (μ s) (θ s) (p s) -
          ∫ x, onSample (weightEst (p s) j) x ∂supportModel (μ s) (θ s) (p s) :=
      integral_sub (integrable_onSample (hmodel.support s hs) ⟨hθ0, hθ1⟩ (hmodel.bias s hs)
        (measurable_onSample_weightEst _ 0) (hb 0)) (integrable_onSample (hmodel.support s hs)
          ⟨hθ0, hθ1⟩ (hmodel.bias s hs) (measurable_onSample_weightEst _ j) (hb j))
    rw [h2] at h1
    rw [boundWeighted, Real.sq_sqrt (variance_nonneg _ _)] at hpos
    linarith
  rw [← hmodel.lab_zero s hs] at ⊢
  rw [QuartetTree.alternatives_eq_pair (hmodel.lab_alt s hs).1 (hmodel.lab_alt s hs).2
    (hmodel.lab_ne s hs), mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hgap 1 (by decide)
  · exact hgap 2 (by decide)

/-- **Theorem 1 on any number of taxa** (`thm:1`, "the reverse is not true", with the strict sets
of E6). Let `S*` be binary and let the support weights of independent, identically distributed
genes follow the support model on every quartet. If the parameters of every quartet are in the
strict `D'` (Proposition 1 guarantees unweighted ASTRAL a positive gap), then they are in the
strict `D`, and with probability tending to `1`, `S*` is the unique optimum of the score weighted
by support (3) and satisfies condition (6). -/
theorem theorem1_consistency {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset (Finset X)}
    (hS : IsBinaryTree S) {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : FollowsSupportModel P w S lab μ θ β p)
    (hD' : (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DprimeStrict _) :
    (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DStrict _ ∧
      Tendsto (fun k => P {ω | IsUniqueOptimum (sampleScore w k ω) S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | Condition6 (sampleScore w k ω) S}) atTop (𝓝 1) := by
  -- `D' ⊆ D` (the identity of the proof of Theorem 1)
  have hD : (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DStrict _ := fun Q =>
    ⟨(hD' Q).1, boundWeighted_pos (hD' Q).1 (hD' Q).2⟩
  exact ⟨hD, consistent_of_DStrict hS hw hmodel hD⟩

/-- The samples of `theorem1_consistency` exist: for a binary `S`, a labelling of the quartet
trees as in `FollowsSupportModel` and valid parameters for each quartet, some probability space
carries an independent, identically distributed sample of weights that follows the support model
on every quartet. -/
theorem exists_followsSupportModel {S : Finset (Finset X)} (hS : IsBinaryTree S)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} (hlab0 : ∀ s, Displays S s → lab s 0 = s)
    (hlab : ∀ s, Displays S s → lab s 1 ∈ s.alternatives ∧ lab s 2 ∈ s.alternatives)
    (hlab12 : ∀ s, Displays S s → lab s 1 ≠ lab s 2) {μ : QuartetTree X → Measure ℝ}
    (hμ : ∀ s, Displays S s → IsProbabilityMeasure (μ s))
    (hμ1 : ∀ s, Displays S s → μ s (Set.Icc 0 1)ᶜ = 0) {θ β : QuartetTree X → ℝ}
    (hθ : ∀ s, Displays S s → θ s ∈ Set.Icc (0 : ℝ) 1) {p : QuartetTree X → Fin 3 → ℝ}
    (hp : ∀ s, Displays S s → IsBiasBounded (p s) (β s)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (w : ℕ → Ω' → QuartetTree X → ℝ),
      IsProbabilityMeasure P ∧ IsIIDWeightSample P w ∧ FollowsSupportModel P w S lab μ θ β p := by
  classical
  -- one independent outcome of the support model for each quartet tree of `S`, indexed by
  -- `Fin N` through `e`, for each gene
  let D := {s : QuartetTree X // Displays S s}
  let e : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let ν : Fin (Fintype.card D) → Measure (ℝ × Fin 3 × Fin 3) := fun i =>
    supportModel (μ (e.symm i)) (θ (e.symm i)) (p (e.symm i))
  have hν : ∀ i, IsProbabilityMeasure (ν i) := fun i => by
    have := hμ _ (e.symm i).2
    exact isProbabilityMeasure_supportModel (hμ1 _ (e.symm i).2) (hθ _ (e.symm i).2)
      (hp _ (e.symm i).2)
  -- the weights of a gene: the quartet tree `lab d j` gets `w_G(j)` of the outcome of `d`
  let Ψ : (Fin (Fintype.card D) → ℝ × Fin 3 × Fin 3) → QuartetTree X → ℝ := fun v q =>
    ∑ d : D, ∑ j : Fin 3,
      if q = lab d j then onSample (weightEst (p d) j) (clampSample (v (e d))) else 0
  -- each quartet tree is `lab d j` for at most one `(d, j)`
  have hlabtaxa : ∀ (d : D) (j : Fin 3), (lab d j).taxa = (d : QuartetTree X).taxa := by
    intro d j
    fin_cases j
    · exact congrArg QuartetTree.taxa (hlab0 d d.2)
    · exact (QuartetTree.mem_alternatives.1 (hlab d d.2).1).1
    · exact (QuartetTree.mem_alternatives.1 (hlab d d.2).2).1
  have hlabinj : ∀ (d d' : D) (j j' : Fin 3), lab d j = lab d' j' → d' = d ∧ j' = j := by
    intro d d' j j' h
    have hdd : d' = d := Subtype.ext (hS.isUnrootedTree.displays_unique d'.2 d.2
      (by rw [← hlabtaxa d' j', ← h, hlabtaxa]))
    subst hdd
    refine ⟨rfl, ?_⟩
    have h0 := hlab0 d' d'.2
    have h1 := (QuartetTree.mem_alternatives.1 (hlab d' d'.2).1).2
    have h2 := (QuartetTree.mem_alternatives.1 (hlab d' d'.2).2).2
    have h12 := hlab12 d' d'.2
    fin_cases j <;> fin_cases j' <;>
      first
      | rfl
      | exact absurd (h.symm.trans h0) h1
      | exact absurd (h.symm.trans h0) h2
      | exact absurd (h.trans h0) h1
      | exact absurd (h.trans h0) h2
      | exact absurd h h12
      | exact absurd h.symm h12
  have hΨ : ∀ v (d : D) (j : Fin 3),
      Ψ v (lab d j) = onSample (weightEst (p d) j) (clampSample (v (e d))) := by
    intro v d j
    simp only [Ψ]
    rw [sum_eq_single d (fun d' _ hd' => sum_eq_zero fun j' _ =>
      ite_eq_right_iff.2 fun h => absurd (hlabinj d d' j j' h).1 hd') (by simp)]
    rw [sum_eq_single j
      (fun j' _ hj' => ite_eq_right_iff.2 fun h => absurd (hlabinj d d j j' h).2 hj') (by simp)]
    exact ite_eq_left_iff.2 fun h => absurd rfl h
  have hΨm : Measurable Ψ := by
    refine Measurable.of_eval fun q => Finset.measurable_sum _ fun d _ =>
      Finset.measurable_sum _ fun j _ => ?_
    by_cases h : q = lab d j
    · simp only [h, ↓reduceIte]
      exact (measurable_onSample_weightEst _ j).comp
        (measurable_clampSample.comp (measurable_pi_apply (e d)))
    · simp only [h, ↓reduceIte]
      exact measurable_const
  have hΨb : ∀ v q, |Ψ v q| ≤ 1 := by
    intro v q
    by_cases h : ∃ (d : D) (j : Fin 3), q = lab d j
    · obtain ⟨d, j, rfl⟩ := h
      rw [hΨ]
      exact abs_onSample_weightEst_le (hp d d.2) j (clampSample_mem _)
    · push Not at h
      simp [Ψ, h]
  let Ω' := ℕ → Fin (Fintype.card D) → ℝ × Fin 3 × Fin 3
  let P : Measure Ω' :=
    Measure.infinitePi fun _ => Measure.pi ν
  have hPi : ∀ i, P.map (fun ω => ω i) = Measure.pi ν := fun i => Measure.infinitePi_map_eval _ i
  refine ⟨ℕ → Fin (Fintype.card D) → ℝ × Fin 3 × Fin 3, MeasurableSpace.pi, P,
    fun i ω => Ψ (ω i), inferInstance, ⟨fun i => hΨm.comp (measurable_pi_apply i), ?_, ?_,
      fun i ω q => hΨb _ q⟩, ⟨hlab0, hlab, hlab12, hμ, hμ1, hp, ?_⟩⟩
  · exact iIndepFun_infinitePi (P := fun _ => Measure.pi ν) (X := fun _ => Ψ) (fun _ => hΨm)
  · intro i
    refine ⟨(hΨm.comp (measurable_pi_apply i)).aemeasurable,
      (hΨm.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change P.map (Ψ ∘ fun ω => ω i) = P.map (Ψ ∘ fun ω => ω 0)
    rw [← Measure.map_map hΨm (measurable_pi_apply i),
      ← Measure.map_map hΨm (measurable_pi_apply 0), hPi, hPi]
  · -- the law of the weights of the quartet trees of `s` is that of the support model of `s`
    intro s hs
    let d : D := ⟨s, hs⟩
    have hF : Measurable fun x (j : Fin 3) => onSample (weightEst (p s) j) x :=
      Measurable.of_eval fun j => measurable_onSample_weightEst _ j
    have hfun : (fun (ω : Ω') (j : Fin 3) => Ψ (ω 0) (lab s j)) =
        (fun x (j : Fin 3) => onSample (weightEst (p s) j) x) ∘ clampSample ∘
          (fun v : Fin (Fintype.card D) → ℝ × Fin 3 × Fin 3 => v (e d)) ∘
            (fun ω : Ω' => ω 0) := by
      funext ω j
      exact hΨ (ω 0) d j
    rw [hfun, ← Measure.map_map hF (measurable_clampSample.comp
        ((measurable_pi_apply (e d)).comp (measurable_pi_apply 0))),
      ← Measure.map_map measurable_clampSample
        ((measurable_pi_apply (e d)).comp (measurable_pi_apply 0)),
      ← Measure.map_map (measurable_pi_apply (e d)) (measurable_pi_apply 0), hPi,
      (measurePreserving_eval ν (e d)).map_eq]
    have hνd : ν (e d) = supportModel (μ s) (θ s) (p s) := by
      simp only [ν, Equiv.symm_apply_apply, d]
    rw [hνd, Measure.map_congr (ae_clampSample_eq (hμ1 s hs) (hθ s hs) (hp s hs)), Measure.map_id']

end Wastral
