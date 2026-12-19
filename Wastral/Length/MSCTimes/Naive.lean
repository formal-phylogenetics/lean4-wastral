module

public import Wastral.Length.MSCTimes.Marginal
public import Wastral.Length.MSCTimes.Induce
public import Wastral.Length.MSCTimes.Quartet
public import Wastral.Length.Remark1

/-!
# The naive model on `n` taxa and its length weights on each quartet

Zhang, Mirarab 2022, Material and Methods, "Weighting by length", "Naive Model", on a species tree
`S*` on any finite set `X` of taxa: the input gene tree is `G = λ G*`, all the CU branches of the
true gene tree multiplied by `λ` (`mscNaiveGeneTree`).

The length weight (4) of a quartet tree `e(q)` in a gene tree `T` on `X`, built by joins at
heights growing towards the root, is the length weight of `q` in the timed tree that `T` induces
on the quartet `e 0, …, e 3` (`weightLength_restrictQuartet`): the paths within the cherries of
`e(q)` have the lengths of the paths within the cherries of `q`, and `T` displays `e(q)` exactly
when the induced tree displays `q`. Through the marginalization of the coalescent
(`marginal_quartet`), the expected length weight of `e(q)` under the coalescent on `S*` is that of
`q` under the coalescent on the quartet species tree induced by `S*`
(`integral_mscNaiveWeight`), and the expected gap of Proposition 2 makes every quartet tree
displayed by `S*` heavier, in expectation, than its alternatives (`integral_mscNaiveWeight_lt`).

The length weight of a quartet tree is computed from the shape of the timed tree and the heights
of its clusters (`lengthWeightOf`), and so is a measurable function of the sources
(`measurable_mscNaiveWeight`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

open TimedTree

/-! ### Length weights from the shape and the heights -/

section Weights

variable {X : Type*} [DecidableEq X]

/-- `δ_G(s)` is `0` or `1`. -/
theorem GeneTreeData.delta_mem_unit (G : GeneTreeData X) (s : QuartetTree X) :
    0 ≤ G.delta s ∧ G.delta s ≤ 1 := by
  unfold GeneTreeData.delta
  split_ifs <;> norm_num

/-- On a gene tree with nonnegative lengths, the length weights (4) lie in `[0, 1]`. -/
theorem GeneTreeData.weightLength_mem_unit (G : GeneTreeData X)
    (h : ∀ C ∈ G.edges, 0 ≤ G.len C) (s : QuartetTree X) :
    0 ≤ G.weightLength s ∧ G.weightLength s ≤ 1 := by
  have hc : 0 ≤ G.cherryLength s :=
    Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun C hC => h C (Finset.mem_filter.1 hC).1
  have he : Real.exp (-G.cherryLength s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨h0, h1⟩ := G.delta_mem_unit s
  unfold GeneTreeData.weightLength
  exact ⟨by positivity, by nlinarith [Real.exp_pos (-G.cherryLength s)]⟩

/-- The length weight (4) of the quartet tree `q` in a timed tree with all its branch lengths
multiplied by `λ`, from the shape `s` of the tree and the heights `hv` of its clusters. -/
def lengthWeightOf (lam : ℝ) (q : QuartetTree X) (s : Finset X × Finset (Finset X))
    (hv : Finset X → ℝ) : ℝ :=
  Real.exp (-∑ P ∈ q.val, ∑ C ∈ (s.2.erase s.1).filter (fun C => (C ∩ P).card = 1),
      lam * (TimedTree.parentHeightOf s hv C - hv C)) *
    @ite ℝ (q.taxa ⊆ s.1 ∧ ∃ C ∈ s.2, C ∩ q.taxa ∈ q.val) (Classical.propDecidable _) 1 0

/-- The length weight through `lengthWeightOf`. -/
theorem weightLength_scaleLength_eq (T : TimedTree X) (lam : ℝ) (q : QuartetTree X) :
    ((TimedTree.toGeneTreeData T).scaleLength lam).weightLength q =
      lengthWeightOf lam q T.shape T.height :=
  rfl

/-- `lengthWeightOf` reads the heights only on the clusters. -/
theorem lengthWeightOf_congr (lam : ℝ) (q : QuartetTree X) (s : Finset X × Finset (Finset X))
    {hv hv' : Finset X → ℝ} (h : ∀ C ∈ s.2, hv C = hv' C) :
    lengthWeightOf lam q s hv = lengthWeightOf lam q s hv' := by
  have hp : ∀ C, TimedTree.parentHeightOf s hv C = TimedTree.parentHeightOf s hv' C := by
    intro C
    unfold TimedTree.parentHeightOf
    congr 1
    exact Set.image_congr fun D hD => h D hD.1
  unfold lengthWeightOf
  congr 3
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun C hC => ?_
  rw [hp, h C (mem_of_mem_erase (mem_filter.1 hC).1)]

/-- The length weights from the profile of a timed tree. -/
theorem lengthWeightOf_profile (T : TimedTree X) (lam : ℝ) (q : QuartetTree X) :
    lengthWeightOf lam q T.profile.1 T.profile.2 = lengthWeightOf lam q T.shape T.height :=
  lengthWeightOf_congr lam q _ fun _ hC => ite_eq_left hC

variable [Fintype X]

/-- `lengthWeightOf` is measurable in the heights. -/
theorem measurable_lengthWeightOf (lam : ℝ) (q : QuartetTree X)
    (s : Finset X × Finset (Finset X)) : Measurable (lengthWeightOf lam q s) := by
  unfold lengthWeightOf
  refine Measurable.mul ?_ measurable_const
  refine Real.measurable_exp.comp (Measurable.neg ?_)
  refine Finset.measurable_sum _ fun P _ => Finset.measurable_sum _ fun C _ => ?_
  exact measurable_const.mul ((TimedTree.measurable_parentHeightOf s C).sub
    (measurable_pi_apply C))

/-- `lengthWeightOf` is measurable on the profiles. -/
theorem measurable_lengthWeightOf_profile (lam : ℝ) (q : QuartetTree X) :
    Measurable fun p : (Finset X × Finset (Finset X)) × (Finset X → ℝ) =>
      lengthWeightOf lam q p.1 p.2 :=
  measurable_from_prod_countable_right fun s => measurable_lengthWeightOf lam q s

end Weights

/-! ### Path lengths in built trees -/

section Built

variable {X : Type*} [DecidableEq X]

/-- In a built tree, the most recent common ancestor of a taxon is its leaf. -/
theorem TimedTree.Built.mrcaHeight_singleton {T : TimedTree X} (hT : T.Built) {x : X}
    (hx : x ∈ T.tree.leafSet) : T.mrcaHeight {x} = T.height {x} :=
  mrcaHeight_eq_of ⟨{x}, GeneTree.singleton_mem_clusters hx, Subset.rfl, rfl⟩ fun _ hC hxC =>
    hT.height_mono (GeneTree.singleton_mem_clusters hx) hC hxC

/-- In a built tree, the branch lengths are nonnegative. -/
theorem TimedTree.Built.len_nonneg {T : TimedTree X} (hT : T.Built) :
    ∀ C ∈ (TimedTree.toGeneTreeData T).edges, 0 ≤ (TimedTree.toGeneTreeData T).len C := by
  intro C hC
  rw [GeneTreeData.edges, mem_erase] at hC
  obtain ⟨⟨D, hD, hCD, hDeq⟩, -⟩ := T.parentHeight_spec
    (ssubset_of_subset_of_ne (GeneTree.subset_leafSet_of_mem_clusters hC.2) hC.1)
  simp only [TimedTree.toGeneTreeData, sub_nonneg]
  rw [← hDeq]
  exact hT.height_mono hC.2 hD hCD.subset

/-- In a built tree with its branch lengths multiplied by `λ`, the length of the path between two
taxa is `λ` times twice the height of their most recent common ancestor minus their heights. -/
theorem TimedTree.Built.pairLength_scaleLength {T : TimedTree X} (hT : T.Built) (lam : ℝ)
    {x y : X} (hxy : x ≠ y) (hx : x ∈ T.tree.leafSet) (hy : y ∈ T.tree.leafSet) :
    ((TimedTree.toGeneTreeData T).scaleLength lam).pairLength {x, y} =
      lam * (2 * T.mrcaHeight {x, y} - T.mrcaHeight {x} - T.mrcaHeight {y}) := by
  rw [TimedTree.Built.mrcaHeight_singleton hT hx, TimedTree.Built.mrcaHeight_singleton hT hy,
    ← hT.sum_pair hxy hx hy,
    mul_sum]
  rfl

end Built

/-! ### The length weights of a quartet -/

section Quartet

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The trace of a set of taxa on a quartet. -/
theorem inter_map_univ (e : Fin 4 ↪ X) (C : Finset X) :
    C ∩ univ.map e = (Finset.preimage C e e.injective.injOn).map e := by
  ext x
  simp only [mem_inter, mem_map, mem_univ, true_and, Finset.mem_preimage]
  constructor
  · rintro ⟨hx, i, rfl⟩
    exact ⟨i, hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩

/-- **The quartet trees displayed by the induced timed tree.** For a built tree `T` on all the
taxa, a gene tree with the topology of `T` displays `e(q)` exactly when a gene tree with the
topology of the timed tree that `T` induces on the quartet `e 0, …, e 3` displays `q`. -/
theorem displays_restrictQuartet_iff {T : TimedTree X} (hT : T.Built)
    (hl : T.tree.leafSet = univ) (e : Fin 4 ↪ X) (c : ℝ) (q : QuartetTree (Fin 4))
    (G : GeneTreeData X) (G' : GeneTreeData (Fin 4)) (hG : G.tree = T.tree)
    (hG' : G'.tree = (TimedTree.restrictQuartet T e c).tree) :
    G.Displays (q.map e.injective) ↔ G'.Displays q := by
  obtain ⟨-, hRl, hRc, -⟩ := TimedTree.Built.restrictQuartet_spec hT hl e c
  have htaxa : q.taxa = univ := Phylogenetics.QuartetTree.taxa_eq_univ (Fintype.card_fin 4) q
  simp only [GeneTreeData.Displays, GeneTreeData.leafSet, hG, hG', hl, hRl, subset_univ,
    true_and, QuartetTree.map_taxa, QuartetTree.map_val, htaxa, inter_univ]
  have hmap : univ.image e = univ.map e := (map_eq_image e univ).symm
  rw [hmap]
  constructor
  · rintro ⟨C, hC, hCq⟩
    rw [inter_map_univ, map_eq_image, mem_image] at hCq
    obtain ⟨B, hB, hBC⟩ := hCq
    have hpre : Finset.preimage C e e.injective.injOn = B := (image_injective e.injective hBC).symm
    refine ⟨B, (hRc B).2 ⟨?_, C, hC, hpre⟩, hB⟩
    exact card_pos.1 (by rw [q.card_of_mem hB]; norm_num)
  · rintro ⟨D, hD, hDq⟩
    obtain ⟨-, C, hC, rfl⟩ := (hRc D).1 hD
    exact ⟨C, hC, by rw [inter_map_univ, map_eq_image]; exact mem_image_of_mem _ hDq⟩

/-- **The length weights of a quartet depend only on the induced timed tree.** For a built tree
`T` on all the taxa, with its branch lengths multiplied by `λ`, the length weight (4) of the
quartet tree `e(q)` is the length weight of `q` in the timed tree that `T` induces on the quartet
`e 0, …, e 3` (with any origin `c` of the heights). -/
theorem weightLength_restrictQuartet {T : TimedTree X} (hT : T.Built)
    (hl : T.tree.leafSet = univ) (e : Fin 4 ↪ X) (c lam : ℝ) (q : QuartetTree (Fin 4)) :
    ((TimedTree.toGeneTreeData T).scaleLength lam).weightLength (q.map e.injective) =
      ((TimedTree.toGeneTreeData (TimedTree.restrictQuartet T e c)).scaleLength lam).weightLength
        q := by
  obtain ⟨hRb, hRl, -, hRm⟩ := TimedTree.Built.restrictQuartet_spec hT hl e c
  set R := TimedTree.restrictQuartet T e c
  -- the cherry lengths
  have hcherry : ((TimedTree.toGeneTreeData T).scaleLength lam).cherryLength (q.map e.injective) =
      ((TimedTree.toGeneTreeData R).scaleLength lam).cherryLength q := by
    unfold GeneTreeData.cherryLength
    rw [QuartetTree.map_val, sum_image fun B _ B' _ h => image_injective e.injective h]
    refine sum_congr rfl fun P hP => ?_
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (q.card_of_mem hP)
    have hexy : e x ≠ e y := fun h => hxy (e.injective h)
    rw [image_insert, image_singleton,
      TimedTree.Built.pairLength_scaleLength hT lam hexy (by simp [hl]) (by simp [hl]),
      TimedTree.Built.pairLength_scaleLength hRb lam hxy (by simp [hRl]) (by simp [hRl]),
      hRm _ (insert_nonempty _ _), hRm _ (singleton_nonempty _), hRm _ (singleton_nonempty _)]
    simp only [map_insert, map_singleton]
    ring
  -- the topologies
  have hdisp := displays_restrictQuartet_iff hT hl e c q
    ((TimedTree.toGeneTreeData T).scaleLength lam)
    ((TimedTree.toGeneTreeData R).scaleLength lam) rfl rfl
  unfold GeneTreeData.weightLength GeneTreeData.delta
  rw [hcherry]
  congr 1
  by_cases h : ((TimedTree.toGeneTreeData R).scaleLength lam).Displays q
  · rw [ite_eq_left h, ite_eq_left (hdisp.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hdisp.1 h)]

end Quartet

/-! ### The naive model on `n` taxa -/

section Naive

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The naive model** (`model:naive`) on a species tree `σ` on `X`: the input gene tree
`G = λ G*`, all the CU branches of the true gene tree multiplied by `λ`. -/
def mscNaiveGeneTree (lam : ℝ) (σ : SpeciesTree X) (ω : MSCSources X) : GeneTreeData X :=
  (TimedTree.toGeneTreeData (mscGeneTree σ ω)).scaleLength lam

/-- The length weights of the naive model are measurable functions of the sources. -/
theorem measurable_mscNaiveWeight (lam : ℝ) (σ : SpeciesTree X) (q : QuartetTree X) :
    Measurable fun ω => (mscNaiveGeneTree lam σ ω).weightLength q :=
  (goodTree_mscGeneTree σ).measurable_comp (lengthWeightOf lam q)
    (measurable_lengthWeightOf lam q)

/-- The gene trees of the naive model have every taxon at one leaf. -/
theorem mscNaiveGeneTree_nodup (lam : ℝ) (σ : SpeciesTree X) (ω : MSCSources X) :
    (mscNaiveGeneTree lam σ ω).tree.leaves.Nodup :=
  (mscGeneTree_leaves σ ω).1

/-- Under the naive model with `λ ≥ 0`, the length weights lie in `[0, 1]` almost surely. -/
theorem ae_mscNaiveWeight_mem_unit {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (q : QuartetTree X) : ∀ᵐ ω ∂(mscSourcesLaw X),
      0 ≤ (mscNaiveGeneTree lam σ ω).weightLength q ∧
        (mscNaiveGeneTree lam σ ω).weightLength q ≤ 1 := by
  filter_upwards [ae_mscGeneTree_spec σ] with ω hω
  exact GeneTreeData.weightLength_mem_unit (mscNaiveGeneTree lam σ ω)
    (fun C hC => mul_nonneg hlam (TimedTree.Built.len_nonneg hω.1 C hC)) q

/-- **The expected length weights of a quartet under the naive model** (`rem:1`). Let `S` be the
quartet species tree that `σ` induces on `e 0, …, e 3`. The expected length weight of the quartet
tree `e(q)` under the naive model on `σ` is the expected length weight of `q` under the naive
model on `S`. -/
theorem integral_mscNaiveWeight (lam : ℝ) (σ : SpeciesTree X) (e : Fin 4 ↪ X)
    (S : QuartetSpeciesTree) (hS : S.IsInducedBy σ e) (q : QuartetTree (Fin 4)) :
    ∫ ω, (mscNaiveGeneTree lam σ ω).weightLength (q.map e.injective) ∂(mscSourcesLaw X) =
      ∫ ω, (S.naiveGeneTree lam ω).weightLength q ∂sourcesLaw := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)
  have hid := (marginal_quartet σ e S hS).comp (measurable_lengthWeightOf_profile lam q)
  have hl : ∀ᵐ ω ∂(mscSourcesLaw X), (mscNaiveGeneTree lam σ ω).weightLength (q.map e.injective) =
      lengthWeightOf lam q (TimedTree.restrictQuartet (mscGeneTree σ ω) e c).profile.1
        (TimedTree.restrictQuartet (mscGeneTree σ ω) e c).profile.2 := by
    filter_upwards [ae_mscGeneTree_spec σ] with ω hω
    rw [mscNaiveGeneTree, weightLength_restrictQuartet hω.1 hω.2.1 e c lam q,
      lengthWeightOf_profile, weightLength_scaleLength_eq]
  rw [integral_congr_ae hl]
  refine hid.integral_eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [Function.comp_apply]
  rw [lengthWeightOf_profile]
  rfl

/-- **The expected gap under the naive model on `n` taxa** (`rem:1`, by Proposition 2). Let `σ` be
a binary species tree and `λ ≥ 0`. Under the naive model, every quartet tree displayed by the
unrooted species tree has a larger expected length weight than each of its alternatives. -/
theorem integral_mscNaiveWeight_lt {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) {s : QuartetTree X} (hs : Displays (unroot σ.clusters) s)
    {r : QuartetTree X} (hr : r ∈ s.alternatives) :
    ∫ ω, (mscNaiveGeneTree lam σ ω).weightLength r ∂(mscSourcesLaw X) <
      ∫ ω, (mscNaiveGeneTree lam σ ω).weightLength s ∂(mscSourcesLaw X) := by
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hs
  obtain ⟨hSv, hf⟩ := hS.isValid
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at hr
  have hint : ∀ q, Integrable (fun ω => (S.naiveGeneTree lam ω).weightLength q) sourcesLaw :=
    fun q => Integrable.of_bound (S.measurable_naiveWeight lam q).aestronglyMeasurable 1
      ((S.geneTree_isValid hSv).2.mono fun ω hω => by
        obtain ⟨h0, h1⟩ := weightLength_nonneg_le_one (S.naiveGeneTree lam ω)
          (fun C hC => mul_nonneg hlam (hω.len_nonneg C hC)) q
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1)
  have hgap : ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw <
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetABCD ∂sourcesLaw := by
    have h := naive_mean S hSv hlam
    have hpos := naiveMean_pos (L := S.L) hlam hf
    have hsub := integral_sub (hint quartetABCD) (hint quartetACBD)
    unfold QuartetSpeciesTree.naiveX lengthGap at h
    linarith
  have hsym : ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw =
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetADBC ∂sourcesLaw :=
    ((alternatives_identDistrib S hSv (lam := lam)).comp measurable_snd).integral_eq
  rw [integral_mscNaiveWeight lam σ e S hS]
  rcases hr with rfl | rfl
  · rw [integral_mscNaiveWeight lam σ e S hS]
    exact hgap
  · rw [integral_mscNaiveWeight lam σ e S hS, ← hsym]
    exact hgap

end Naive

end Wastral
