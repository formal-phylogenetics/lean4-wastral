module

public import Wastral.Length.MSCTimes.GoodForest
public import Wastral.Basic.Probability.ExponentialMixture

/-!
# Kingman's coalescent on the marked lineages

`kingmanLaw t top o`: the law of the forest left at the top `top` of a population by Kingman's
coalescent run from height `t` on a forest of lineages on the quartet `0, 1, 2, 3` whose forest
is `o` (`forestObs`). It is defined on a forest `decodeForest o` with that forest; any forest
with distinct taxa gives the same law (`kingmanLaw_forestObs`): the law depends only on the
forest, not on the order of the lineages.

* `kingmanLaw_eq_bind`: the first step. With `m ≥ 2` lineages, after an exponential time of rate
  `C(m, 2)` a uniformly chosen pair of the trees of the forest coalesces (if before the top).
* `popLaw_map_restrictForest_popRun`: **Kingman's coalescent is consistent under sampling.** In
  one population, the forest of the marked lineages left by the coalescent on all the lineages
  has the law of the coalescent run on the marked lineages alone (`msc-times:marginal`, step 1).
* `lintegral_kingmanLaw_kingmanLaw`: two populations one above the other, with no lineage entering
  in between, run the coalescent of a single population for the total length (step 2).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped ENNReal

namespace Wastral

section Decode

variable {Y : Type*} [DecidableEq Y]

/-- The roots and the clusters of the forest of the trees `ts`. -/
def treesShape (ts : List (GeneTree Y)) : Finset (Finset Y) × Finset (Finset Y) :=
  ((ts.map GeneTree.leafSet).toFinset, (ts.map GeneTree.clusters).toFinset.sup id)

theorem forestObs_fst_eq_treesShape (L : List (TimedTree Y)) :
    (forestObs L).1 = treesShape (L.map TimedTree.tree) :=
  forestObs_fst L

omit [DecidableEq Y] in
theorem validForest_iff (L : List (TimedTree Y)) :
    ValidForest L ↔ ((L.map TimedTree.tree).flatMap GeneTree.leaves).Nodup := by
  simp [ValidForest, lineageTaxa, List.flatMap_map]

open scoped Classical in
/-- Trees with distinct taxa whose forest has the roots and clusters `s`, if there are some. -/
def shapeTrees (s : Finset (Finset Y) × Finset (Finset Y)) : List (GeneTree Y) :=
  if h : ∃ ts : List (GeneTree Y), (ts.flatMap GeneTree.leaves).Nodup ∧ treesShape ts = s then
    h.choose else []

/-- A forest of lineages with the roots, the clusters and the heights of `o`. -/
def decodeForest (o : ForestObs Y) : List (TimedTree Y) :=
  (shapeTrees o.1).map fun t => ⟨t, o.2⟩

/-- In trees with distinct taxa, a set is a cluster of at most one tree. -/
theorem sum_ite_mem_clusters {ts : List (GeneTree Y)} (hts : (ts.flatMap GeneTree.leaves).Nodup)
    (D : Finset Y) (x : ℝ) :
    (ts.map fun t => if D ∈ t.clusters then x else 0).sum =
      if D ∈ (ts.map GeneTree.clusters).toFinset.sup id then x else 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.nodup_append] at hts
    rw [List.map_cons, List.sum_cons, ih hts.2.1, List.map_cons, List.toFinset_cons,
      Finset.sup_insert, id]
    by_cases h1 : D ∈ t.clusters
    · have h2 : D ∉ (ts.map GeneTree.clusters).toFinset.sup id := by
        intro h2
        obtain ⟨E, hE, hDE⟩ := Finset.mem_sup.1 h2
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hE)
        obtain ⟨y, hy⟩ := TimedTree.nonempty_of_mem_clusters h1
        exact hts.2.2 y (GeneTree.mem_leafSet.1 (GeneTree.subset_leafSet_of_mem_clusters h1 hy))
          y (List.mem_flatMap.2 ⟨t', ht', GeneTree.mem_leafSet.1
            (GeneTree.subset_leafSet_of_mem_clusters hDE hy)⟩) rfl
      simp [h1, h2]
    · simp [h1]

/-- The heights of a forest vanish on the sets that are not clusters. -/
theorem forestObs_snd_of_notMem (L : List (TimedTree Y)) {D : Finset Y}
    (hD : D ∉ (forestObs L).1.2) : (forestObs L).2 D = 0 := by
  simp only [forestObs, Finset.mem_sup, List.mem_toFinset, List.mem_map, id] at hD ⊢
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
  rw [ite_eq_right fun h => hD ⟨T.tree.clusters, ⟨T, hT, rfl⟩, h⟩]

/-- `decodeForest` recovers a forest with distinct taxa from its observation. -/
theorem decodeForest_spec {L : List (TimedTree Y)} (hL : ValidForest L) :
    ValidForest (decodeForest (forestObs L)) ∧ forestObs (decodeForest (forestObs L)) =
      forestObs L := by
  set o := forestObs L with ho
  have hex : ∃ ts : List (GeneTree Y), (ts.flatMap GeneTree.leaves).Nodup ∧
      treesShape ts = o.1 :=
    ⟨L.map TimedTree.tree, (validForest_iff L).1 hL, (forestObs_fst_eq_treesShape L).symm⟩
  have hspec := hex.choose_spec
  have hst : shapeTrees o.1 = hex.choose := by
    unfold shapeTrees
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hdec : decodeForest o = hex.choose.map fun t => (⟨t, o.2⟩ : TimedTree Y) := by
    rw [decodeForest, hst]
  have hmap : (decodeForest o).map TimedTree.tree = hex.choose := by
    rw [hdec, List.map_map]
    exact List.map_id _
  refine ⟨(validForest_iff _).2 (hmap ▸ hspec.1), ?_⟩
  refine Prod.ext ?_ ?_
  · rw [forestObs_fst_eq_treesShape, hmap, hspec.2]
  · funext D
    have : (forestObs (decodeForest o)).2 D =
        (hex.choose.map fun t => if D ∈ t.clusters then o.2 D else 0).sum := by
      rw [hdec]
      simp only [forestObs, List.map_map, Function.comp_def]
    rw [this, sum_ite_mem_clusters hspec.1]
    have h2 : (hex.choose.map GeneTree.clusters).toFinset.sup id = o.1.2 := by
      have := congrArg Prod.snd hspec.2
      simpa [treesShape] using this
    rw [h2]
    split_ifs with hD
    · rfl
    · exact (forestObs_snd_of_notMem L hD).symm

/-- In a forest with distinct taxa there are as many trees as roots. -/
theorem card_forestObs_roots {L : List (TimedTree Y)} (hL : ValidForest L) :
    (forestObs L).1.1.card = L.length := by
  simp only [forestObs]
  rw [List.toFinset_card_of_nodup hL.nodup_map_leafSet, List.length_map]

omit [DecidableEq Y] in
/-- A forest with distinct taxa on a finite set of taxa has at most as many trees as taxa. -/
theorem ValidForest.length_le [Fintype Y] {L : List (TimedTree Y)} (hL : ValidForest L) :
    L.length ≤ Fintype.card Y := by
  refine le_trans ?_ hL.length_le_card
  unfold lineageTaxa
  rw [List.length_flatMap]
  calc L.length = (L.map fun _ => 1).sum := by simp
    _ ≤ (L.map fun T => T.tree.leaves.length).sum := by
      refine List.sum_le_sum fun T _ => ?_
      exact List.length_pos_iff.2 T.tree.leaves_ne_nil

/-- The forest of decoded observations is good. -/
theorem GoodForest.decode [Fintype Y] {Ω : Type*} [MeasurableSpace Ω] [Countable Y]
    {o : Ω → ForestObs Y} (ho : Measurable o) : GoodForest fun ω => decodeForest (o ω) := by
  have hfst : Measurable fun ω => (o ω).1 := measurable_fst.comp ho
  refine ⟨fun ts => ?_, fun i C => ?_⟩
  · have : {ω | (decodeForest (o ω)).map TimedTree.tree = ts} =
        (fun ω => (o ω).1) ⁻¹' {s | shapeTrees s = ts} := by
      ext ω
      simp [decodeForest, List.map_map, Function.comp_def]
    rw [this]
    exact hfst (Set.to_countable _).measurableSet
  · have : (fun ω => ((decodeForest (o ω)).map fun T => T.height C).getD i 0) =
        fun ω => if i < (shapeTrees (o ω).1).length then (o ω).2 C else 0 := by
      funext ω
      simp only [decodeForest, List.map_map, Function.comp_def, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      split_ifs with h
      · simp [List.getElem?_eq_getElem h]
      · simp [List.getElem?_eq_none (not_lt.1 h)]
    rw [this]
    refine Measurable.ite ?_ ((measurable_pi_apply C).comp (measurable_snd.comp ho))
      measurable_const
    exact hfst (Set.to_countable {s | i < (shapeTrees s).length}).measurableSet

end Decode

section Some

variable {Y : Type*} [DecidableEq Y]

/-- Inducing on all the taxa keeps the tree and the heights of its clusters. -/
theorem TimedTree.induceAux_some (h : Finset Y → ℝ) :
    ∀ t : GeneTree Y, ∃ T', TimedTree.induceAux some h t = some T' ∧ T'.tree = t ∧
      ∀ C ∈ t.clusters, T'.height C = h C
  | .leaf x => ⟨.leaf x (h {x}), rfl, rfl, fun C hC => by
      simp only [GeneTree.clusters, Finset.mem_singleton] at hC
      subst hC
      rfl⟩
  | .node l r => by
    obtain ⟨l', hl, hlt, hlh⟩ := TimedTree.induceAux_some h l
    obtain ⟨r', hr, hrt, hrh⟩ := TimedTree.induceAux_some h r
    refine ⟨l'.join r' (h (l.leafSet ∪ r.leafSet)), ?_, by simp [hlt, hrt], fun C hC => ?_⟩
    · rw [TimedTree.induceAux_node, hl, hr]
      rfl
    · rw [TimedTree.height_join, hlt, hrt]
      simp only [GeneTree.clusters, Finset.mem_insert, Finset.mem_union] at hC
      split_ifs with h1 h2
      · rw [h1]
      · exact hlh C h2
      · rcases hC with hC | hC | hC
        · exact absurd hC h1
        · exact absurd hC h2
        · exact hrh C hC

/-- Restricting a forest to all its taxa keeps its observation. -/
theorem forestObs_restrictForest_some (L : List (TimedTree Y)) :
    forestObs (restrictForest some 0 L) = forestObs L ∧
      (restrictForest some 0 L).length = L.length := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons T L ih =>
    obtain ⟨T', hT', hT't, hT'h⟩ := TimedTree.induceAux_some (fun C => T.height C - 0) T.tree
    have hR : restrictLineage some 0 T = some T' := hT'
    have hcons : ∀ (M : List (TimedTree Y)) (U : TimedTree Y),
        forestObs (U :: M) = (forestObs [U]).union (forestObs M) := fun M U => by
      rw [← forestObs_append]
      rfl
    rw [restrictForest, List.filterMap_cons, hR]
    refine ⟨?_, by simpa [restrictForest] using ih.2⟩
    show forestObs (T' :: restrictForest some 0 L) = forestObs (T :: L)
    rw [hcons (restrictForest some 0 L) T', hcons L T, ih.1, forestObs_singleton,
      forestObs_singleton, hT't]
    congr 3
    funext C
    split_ifs with hC
    · rw [hT'h C hC, sub_zero]
    · rfl

/-- The pairs of trees of a forest with distinct taxa (`sum_forestObs_restrictForest_mergeLineages`
with every taxon marked). -/
theorem sum_forestObs_mergeLineages {L : List (TimedTree Y)} (hL : ValidForest L) (t : ℝ)
    {M : Type*} [AddCommMonoid M] (G : ForestObs Y → M) :
    ∑ q ∈ range (L.length.choose 2),
        G (forestObs (mergeLineages L (pairAt L.length q).1 (pairAt L.length q).2 t)) =
      ∑ P ∈ (forestObs L).1.1.powersetCard 2, G ((forestObs L).merge P t) := by
  have h := sum_forestObs_restrictForest_mergeLineages (g := (some : Y → Option Y))
    (fun x x' y hx hx' => by simp_all) 0 hL t G
  rw [(forestObs_restrictForest_some L).1, (forestObs_restrictForest_some L).2, Nat.sub_self,
    zero_smul, add_zero, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(forestObs_restrictForest_some _).1]

/-- The observation of a good forest is measurable. -/
theorem GoodForest.measurable_forestObs [Fintype Y] {Ω : Type*} [MeasurableSpace Ω]
    [Countable Y] {L : Ω → List (TimedTree Y)} (hL : GoodForest L) :
    Measurable fun ω => forestObs (L ω) := by
  have := hL.measurable_forestObs_restrictForest (some : Y → Option Y) 0
  simpa only [(forestObs_restrictForest_some _).1] using this

end Some

/-! ### The law of the coalescent on a forest of the quartet -/

/-- The law of the forest left at the top `top` of a population by Kingman's coalescent run from
height `t` on a forest of lineages on `0, 1, 2, 3` with observation `o`. -/
def kingmanLaw (t : ℝ) (top : WithTop ℝ) (o : ForestObs (Fin 4)) : Measure (ForestObs (Fin 4)) :=
  (popLaw 3).map fun s => forestObs (popRun top t (decodeForest o) s)

instance (t : ℝ) (top : WithTop ℝ) (o : ForestObs (Fin 4)) :
    IsProbabilityMeasure (kingmanLaw t top o) := by
  unfold kingmanLaw
  infer_instance

/-- The forest left by Kingman's coalescent on a good forest, as a function of the start and of the
sources, is measurable. -/
theorem measurable_forestObs_popRun {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {L : Ω → List (TimedTree (Fin 4))} (hL : GoodForest L) {t : Ω → ℝ} (ht : Measurable t)
    (top : WithTop ℝ) :
    Measurable fun p : Ω × PopSources N => forestObs (popRun top (t p.1) (L p.1) p.2) :=
  GoodForest.measurable_forestObs (GoodForest.popRun measurable_snd top 0 (ht.comp measurable_fst)
    ⟨fun ts => measurable_fst (hL.tree ts), fun i C => (hL.height i C).comp measurable_fst⟩)

/-- The probability of a measurable set under `kingmanLaw t top o` is measurable in `t` and
`o`. -/
theorem measurable_kingmanLaw_apply (top : WithTop ℝ) {B : Set (ForestObs (Fin 4))}
    (hB : MeasurableSet B) :
    Measurable fun p : ℝ × ForestObs (Fin 4) => kingmanLaw p.1 top p.2 B := by
  have hm := measurable_forestObs_popRun (Ω := ℝ × ForestObs (Fin 4)) (N := 3)
    (GoodForest.decode measurable_snd) measurable_fst top
  have : (fun p : ℝ × ForestObs (Fin 4) => kingmanLaw p.1 top p.2 B) =
      fun p => popLaw 3 (Prod.mk p ⁻¹'
        {q : (ℝ × ForestObs (Fin 4)) × PopSources 3 |
          forestObs (popRun top q.1.1 (decodeForest q.1.2) q.2) ∈ B}) := by
    funext p
    have hmp : Measurable fun s : PopSources 3 => forestObs (popRun top p.1 (decodeForest p.2) s) :=
      hm.comp measurable_prodMk_left
    rw [kingmanLaw, Measure.map_apply hmp hB]
    rfl
  rw [this]
  exact measurable_measure_prodMk_left (hm hB)

/-- **The law of the coalescent depends only on the forest** (exchangeability): two forests with
distinct taxa and the same observation give the same law. -/
theorem popLaw_map_forestObs_popRun_eq :
    ∀ (m : ℕ) {L₁ L₂ : List (TimedTree (Fin 4))}, L₁.length = m → ValidForest L₁ →
      ValidForest L₂ → forestObs L₁ = forestObs L₂ → ∀ (top : WithTop ℝ) (t : ℝ),
      (popLaw 3).map (fun s => forestObs (popRun top t L₁ s)) =
        (popLaw 3).map (fun s => forestObs (popRun top t L₂ s)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L₁ L₂ hm h₁ h₂ h top t
  have hlen : L₂.length = m := by
    rw [← card_forestObs_roots h₂, ← h, card_forestObs_roots h₁, hm]
  have hmeas : ∀ (t' : ℝ) (L : List (TimedTree (Fin 4))),
      Measurable fun s : PopSources 3 => forestObs (popRun top t' L s) := fun t' L =>
    GoodForest.measurable_forestObs (GoodForest.popRun measurable_id top 0 measurable_const
      (GoodForest.const L))
  by_cases hm1 : m ≤ 1
  · have e : ∀ L : List (TimedTree (Fin 4)), L.length ≤ 1 →
        (fun s : PopSources 3 => forestObs (popRun top t L s)) = fun _ => forestObs L := by
      intro L hL
      funext s
      rw [popRun_of_length_le_one top t hL]
    rw [e L₁ (by omega), e L₂ (by omega), h]
  · ext B hB
    rw [Measure.map_apply (hmeas _ _) hB, Measure.map_apply (hmeas _ _) hB]
    show popLaw 3 {s | forestObs (popRun top t L₁ s) ∈ B} =
      popLaw 3 {s | forestObs (popRun top t L₂ s) ∈ B}
    have hle : ∀ L : List (TimedTree (Fin 4)), ValidForest L → L.length ≤ 3 + 1 := fun L hL =>
      by simpa using hL.length_le
    have hΦ : ∀ (L : List (TimedTree (Fin 4))) (q : ℕ), Measurable fun p : ℝ × PopSources 3 =>
        forestObs (popRun top (t + p.1) (mergeLineages L (pairAt L.length q).1
          (pairAt L.length q).2 (t + p.1)) p.2) := by
      intro L q
      exact measurable_forestObs_popRun (Ω := ℝ) ((GoodForest.const L).merge _ _
        (measurable_const.add measurable_id) 0) (measurable_const.add measurable_id) top
    rw [popLaw_setOf_popRun top t (by omega) (hle L₁ h₁) _ (hΦ L₁) hB,
      popLaw_setOf_popRun top t (by omega) (hle L₂ h₂) _ (hΦ L₂) hB, hm, hlen]
    refine lintegral_congr fun w => ?_
    congr 1
    -- the law after the first coalescence depends only on the forest after it
    let G : ForestObs (Fin 4) → ℝ≥0∞ := fun o' =>
      if ((t + w : ℝ) : WithTop ℝ) < top then
        popLaw 3 {s | forestObs (popRun top (t + w) (decodeForest o') s) ∈ B}
      else B.indicator 1 (forestObs L₁)
    have hstep : ∀ L : List (TimedTree (Fin 4)), ValidForest L → L.length = m →
        forestObs L = forestObs L₁ → ∀ q ∈ range (m.choose 2),
        (if ((t + w : ℝ) : WithTop ℝ) < top then
          popLaw 3 {s | forestObs (popRun top (t + w) (mergeLineages L (pairAt m q).1
            (pairAt m q).2 (t + w)) s) ∈ B}
        else B.indicator 1 (forestObs L)) =
        G (forestObs (mergeLineages L (pairAt m q).1 (pairAt m q).2 (t + w))) := by
      intro L hL hLm hLo q hq
      simp only [G, hLo]
      split_ifs
      · have hp := pairAt_lt (Finset.mem_range.1 hq)
        have hp2 : (pairAt m q).2 < L.length := lt_of_lt_of_eq hp.2 hLm.symm
        have hlenM := length_mergeLineages hp.1 hp2 (t + w)
        have hvM : ValidForest (mergeLineages L (pairAt m q).1 (pairAt m q).2 (t + w)) :=
          (lineageTaxa_mergeLineages_perm hp.1 hp2 (t + w)).nodup_iff.2 hL
        have hdec := decodeForest_spec hvM
        have := congrArg (fun μ : Measure (ForestObs (Fin 4)) => μ B)
          (ih _ (by omega) hlenM hvM hdec.1 hdec.2.symm top (t + w))
        simp only [Measure.map_apply (hmeas _ _) hB] at this
        exact this
      · rfl
    rw [Finset.sum_congr rfl (hstep L₁ h₁ hm rfl), Finset.sum_congr rfl (hstep L₂ h₂ hlen h.symm)]
    have e1 := sum_forestObs_mergeLineages h₁ (t + w) G
    have e2 := sum_forestObs_mergeLineages h₂ (t + w) G
    rw [hm] at e1
    rw [hlen] at e2
    rw [e1, e2, h]

/-- The law of the coalescent on a forest with distinct taxa is `kingmanLaw` of its
observation. -/
theorem kingmanLaw_forestObs {L : List (TimedTree (Fin 4))} (hL : ValidForest L)
    (top : WithTop ℝ) (t : ℝ) :
    kingmanLaw t top (forestObs L) = (popLaw 3).map fun s => forestObs (popRun top t L s) := by
  have hdec := decodeForest_spec hL
  exact popLaw_map_forestObs_popRun_eq _ rfl hdec.1 hL hdec.2 top t

end Wastral
