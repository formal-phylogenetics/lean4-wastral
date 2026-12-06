module

public import Wastral.Length.MSCTimes.QuartetForests

/-!
# The law of the gene tree of the coalescent on a quartet species tree

The true gene tree `QuartetSpeciesTree.geneTree S ω` is the lineage leaving the root population of
`S`; its clusters and their heights (`TimedTree.profile`) have the law of the forest of the
quartet at the top `⊤` of the root population (`QuartetSpeciesTree.map_profile_geneTree`). The
sources of the three populations of `S` are independent, each with law `popLaw 3`
(`measurePreserving_quartetPopSources`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped ENNReal

namespace Wastral

/-! ### The sources of the three populations -/

/-- The pairs read with two, three and four lineages, from the choices among three and among six
pairs. -/
def pickOf3 (a : Fin 3) (b : Fin 6) : (k : Fin 3) → Fin (((k : ℕ) + 2).choose 2)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b

/-- The sources of the population `P` of a quartet species tree. -/
def quartetPopSources (ω : Sources) (P : Fin 3) : PopSources 3 :=
  fun k => (ω.1 P k, pickOf3 (ω.2.1 P) (ω.2.2 P) k)

/-- `pickOf3` is measurable. -/
theorem measurable_pickOf3 :
    Measurable fun ab : Fin 3 × Fin 6 => pickOf3 ab.1 ab.2 :=
  measurable_of_countable _

/-- The uniform choices among three and among six pairs are the choices of the pairs with two,
three and four lineages. -/
theorem measurePreserving_pickOf3 :
    MeasurePreserving (fun ab : Fin 3 × Fin 6 => pickOf3 ab.1 ab.2)
      ((uniformOn (Set.univ : Set (Fin 3))).prod (uniformOn (Set.univ : Set (Fin 6))))
      (Measure.pi fun k : Fin 3 => uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2)))) := by
  refine ⟨measurable_pickOf3, ?_⟩
  refine Measure.ext_iff_singleton.2 fun f => ?_
  let a : Fin 3 := f 1
  let b : Fin 6 := f 2
  have hpre : (fun ab : Fin 3 × Fin 6 => pickOf3 ab.1 ab.2) ⁻¹' {f} = {a} ×ˢ {b} := by
    ext ⟨a', b'⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      funext k
      fin_cases k
      · exact @Subsingleton.elim (Fin 1) _ _ _
      · rfl
      · rfl
  have hpi : ({f} : Set ((k : Fin 3) → Fin (((k : ℕ) + 2).choose 2))) =
      Set.univ.pi fun k => {f k} := by
    ext g
    simp [funext_iff]
  rw [Measure.map_apply measurable_pickOf3 (measurableSet_singleton f), hpre, Measure.prod_prod,
    hpi, Measure.pi_pi, Fin.prod_univ_three]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  norm_num [Nat.choose]

/-- **The sources of the three populations of a quartet species tree are independent**, each
with law `popLaw 3`. -/
theorem measurePreserving_quartetPopSources :
    MeasurePreserving (fun ω P => quartetPopSources ω P) sourcesLaw
      (Measure.pi fun _ : Fin 3 => popLaw 3) := by
  -- the choices of pairs, population by population
  have h1 := measurePreserving_pi_prodMk (ι := Fin 3) (fun _ => uniformOn (Set.univ : Set (Fin 3)))
    (fun _ => uniformOn (Set.univ : Set (Fin 6)))
  have h2 := (MeasurePreserving.id clocksLaw).prod h1
  have h3 := measurePreserving_pi_prodMk (ι := Fin 3)
    (fun _ => Measure.pi fun k : Fin 3 => expMeasure (coalescenceRate ((k : ℕ) + 2)))
    (fun _ => (uniformOn (Set.univ : Set (Fin 3))).prod (uniformOn (Set.univ : Set (Fin 6))))
  -- one population
  have h4 : MeasurePreserving
      (fun p : (Fin 3 → ℝ) × (Fin 3 × Fin 6) => fun k => (p.1 k, pickOf3 p.2.1 p.2.2 k))
      ((Measure.pi fun k : Fin 3 => expMeasure (coalescenceRate ((k : ℕ) + 2))).prod
        ((uniformOn (Set.univ : Set (Fin 3))).prod (uniformOn (Set.univ : Set (Fin 6)))))
      (popLaw 3) :=
    (measurePreserving_pi_prodMk _ _).comp
      ((MeasurePreserving.id _).prod measurePreserving_pickOf3)
  have h5 : MeasurePreserving
      (fun x : Fin 3 → (Fin 3 → ℝ) × (Fin 3 × Fin 6) =>
        fun P k => ((x P).1 k, pickOf3 (x P).2.1 (x P).2.2 k))
      (Measure.pi fun _ : Fin 3 =>
        (Measure.pi fun k : Fin 3 => expMeasure (coalescenceRate ((k : ℕ) + 2))).prod
          ((uniformOn (Set.univ : Set (Fin 3))).prod (uniformOn (Set.univ : Set (Fin 6)))))
      (Measure.pi fun _ : Fin 3 => popLaw 3) := by
    refine ⟨measurable_pi_iff.2 fun P => h4.measurable.comp (measurable_pi_apply P), ?_⟩
    rw [Measure.pi_map_pi fun _ => h4.measurable.aemeasurable]
    congr 1
    funext P
    exact h4.map_eq
  exact (h5.comp h3).comp h2

/-! ### The gene tree, from the sources of the populations -/

/-- With at most four lineages, the populations of a quartet species tree read the same sources as
`popRun`. -/
theorem coalescePopulation_eq_popRun (ω : Sources) (P : Fin 3) (top : WithTop ℝ) (t : ℝ)
    {L : List (TimedTree (Fin 4))} (hL : L.length ≤ 4) :
    coalescePopulation (ω.wait P) (ω.pick P) top t L = popRun top t L (quartetPopSources ω P) := by
  unfold popRun coalescePopulation
  refine coalesceIn_congr top _ _ _ fun n hn hnL => ?_
  have hn4 : n ≤ 4 := hnL.trans hL
  interval_cases n <;> exact ⟨rfl, rfl⟩

/-- Kingman's coalescent does not add lineages. -/
theorem length_coalesceIn_le {X : Type*} [DecidableEq X] (wait : ℕ → ℝ) (pick : ℕ → ℕ)
    (top : WithTop ℝ) : ∀ (steps : ℕ) (t : ℝ) (L : List (TimedTree X)),
      (coalesceIn wait pick top steps t L).length ≤ L.length
  | 0, _, _ => le_rfl
  | s + 1, t, L => by
    rw [coalesceIn]
    split_ifs with h
    · have hp : ((lineagePairs L.length).getD (pick L.length) (0, 1)).1 <
          ((lineagePairs L.length).getD (pick L.length) (0, 1)).2 ∧
          ((lineagePairs L.length).getD (pick L.length) (0, 1)).2 < L.length := pairOf_lt pick h.1
      exact (length_coalesceIn_le wait pick top s _ _).trans
        (by rw [length_mergeLineages hp.1 hp.2]; omega)
    · exact le_rfl

/-- Kingman's coalescent in one population does not add lineages. -/
theorem length_popRun_le {X : Type*} [DecidableEq X] {N : ℕ} (top : WithTop ℝ) (t : ℝ)
    (L : List (TimedTree X)) (s : PopSources N) : (popRun top t L s).length ≤ L.length :=
  length_coalesceIn_le _ _ _ _ _ _

/-- Kingman's coalescent in one population keeps the taxa of the lineages. -/
theorem lineageTaxa_popRun_perm {X : Type*} [DecidableEq X] {N : ℕ} (top : WithTop ℝ) (t : ℝ)
    (L : List (TimedTree X)) (s : PopSources N) :
    (lineageTaxa (popRun top t L s)).Perm (lineageTaxa L) :=
  lineageTaxa_coalesceIn_perm _ _ _ _ _ _

/-- In the population above the root, all the lineages coalesce into one. -/
theorem length_popRun_top {X : Type*} [DecidableEq X] {N : ℕ} (t : ℝ) {L : List (TimedTree X)}
    (hL : L ≠ []) (s : PopSources N) : (popRun ⊤ t L s).length = 1 := by
  have hpos := List.length_pos_iff.2 hL
  rw [← List.length_map (f := TimedTree.tree)]
  unfold popRun coalescePopulation
  rw [map_tree_coalesceIn, numMerges_top _ _ _ (by omega), length_runMerges _ (by simp; omega),
    List.length_map]
  omega

/-- The clusters and heights of a timed tree, from its forest. -/
def toProfile (o : ForestObs (Fin 4)) :
    (Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ) :=
  ((o.1.1.sup id, o.1.2), o.2)

/-- `toProfile` is measurable. -/
theorem measurable_toProfile : Measurable toProfile :=
  ((measurable_of_countable fun s : Finset (Finset (Fin 4)) × Finset (Finset (Fin 4)) =>
    (s.1.sup id, s.2)).comp measurable_fst).prodMk measurable_snd

/-- The clusters and heights of a timed tree, from the forest of that tree alone. -/
theorem profile_eq_toProfile (T : TimedTree (Fin 4)) : T.profile = toProfile (forestObs [T]) := by
  rw [forestObs_singleton]
  simp [toProfile, TimedTree.profile, TimedTree.shape]

namespace QuartetSpeciesTree

/-- The lineages leaving the root population of `S`, from the sources of its populations. -/
def rootLineages : QuartetSpeciesTree → (Fin 3 → PopSources 3) → List (TimedTree (Fin 4))
  | caterpillar f y₀ la lb lc ld, η =>
    popRun ⊤ (f + y₀) (popRun ((f + y₀ : ℝ) : WithTop ℝ) f
      (popRun (f : WithTop ℝ) 0 [.leaf 0 (-la), .leaf 1 (-lb)] (η 0) ++ [.leaf 2 (f - lc)])
        (η 1) ++ [.leaf 3 (f + y₀ - ld)]) (η 2)
  | balanced x₀ y₀ la lb lc ld, η =>
    popRun ⊤ x₀ (popRun (x₀ : WithTop ℝ) 0 [.leaf 0 (-la), .leaf 1 (-lb)] (η 0) ++
      popRun (x₀ : WithTop ℝ) (x₀ - y₀) [.leaf 2 (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)] (η 1))
      (η 2)

/-- The true gene tree is the lineage leaving the root population. -/
theorem geneTree_eq (S : QuartetSpeciesTree) (ω : Sources) :
    S.geneTree ω = (S.rootLineages fun P => quartetPopSources ω P).headD (.leaf 0 0) := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    simp only [geneTree, rootLineages]
    have h0 := length_popRun_le (f : WithTop ℝ) 0
      [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (quartetPopSources ω 0)
    have h1 := length_popRun_le ((f + y₀ : ℝ) : WithTop ℝ) f
      (popRun (f : WithTop ℝ) 0 [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)]
        (quartetPopSources ω 0) ++ [.leaf 2 (f - lc)]) (quartetPopSources ω 1)
    rw [coalescePopulation_eq_popRun ω 0 _ _ (by simp)]
    rw [coalescePopulation_eq_popRun ω 1 _ _ (by simp at h0 ⊢; omega)]
    rw [coalescePopulation_eq_popRun ω 2 _ _ (by simp at h0 h1 ⊢; omega)]
  | balanced x₀ y₀ la lb lc ld =>
    simp only [geneTree, rootLineages]
    have h0 := length_popRun_le (x₀ : WithTop ℝ) 0
      [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (quartetPopSources ω 0)
    have h1 := length_popRun_le (x₀ : WithTop ℝ) (x₀ - y₀)
      [TimedTree.leaf (2 : Fin 4) (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)] (quartetPopSources ω 1)
    rw [coalescePopulation_eq_popRun ω 0 _ _ (by simp),
      coalescePopulation_eq_popRun ω 1 _ _ (by simp)]
    rw [coalescePopulation_eq_popRun ω 2 _ _ (by simp at h0 h1 ⊢; omega)]

end QuartetSpeciesTree

section Law

/-- The law of a constant forest. -/
theorem pi_map_forestObs_const (L : List (TimedTree (Fin 4))) :
    (Measure.pi fun _ : Fin 3 => popLaw 3).map (fun _ => forestObs L) =
      Measure.dirac (forestObs L) := by
  rw [Measure.map_const, measure_univ, one_smul]

/-- The union with a given forest is measurable. -/
theorem measurable_union_const (x : ForestObs (Fin 4)) :
    Measurable fun o : ForestObs (Fin 4) => o.union x :=
  measurable_forestObs_union.comp (measurable_id.prodMk measurable_const)

/-- One population run on given lineages, read from the sources, is good. -/
theorem goodForest_popRun_const (P : Fin 3) (top : WithTop ℝ) (t : ℝ)
    (L : List (TimedTree (Fin 4))) :
    GoodForest fun η : Fin 3 → PopSources 3 => popRun top t L (η P) :=
  GoodForest.popRun (measurable_pi_apply P) top 0 measurable_const (GoodForest.const L)

/-- The forest of two leaves after a population. -/
theorem pi_map_forestObs_popRun_pair (P : Fin 3) {i j : Fin 4} (hij : i ≠ j) (hi hj : ℝ)
    (t : ℝ) (top : WithTop ℝ) :
    (Measure.pi fun _ : Fin 3 => popLaw 3).map
        (fun η => forestObs (popRun top t [.leaf i hi, .leaf j hj] (η P))) =
      nodeLaw (Measure.dirac (leafObs i hi)) (Measure.dirac (leafObs j hj)) t top := by
  rw [pi_map_forestObs_popRun P (GoodForest.const _) (fun _ _ => rfl) (fun _ => by
      simp [ValidForest, lineageTaxa, TimedTree.leaf, GeneTree.leaves, hij])
      (fun _ => by simp) top t,
    pi_map_forestObs_const, Measure.dirac_bind (measurable_kingmanLaw _ _), nodeLaw_dirac_dirac]
  congr 1
  rw [leafObs, leafObs, ← forestObs_append]
  rfl

/-- The forest of a population fed by the forest of a population below and by one more leaf. -/
theorem pi_map_forestObs_popRun_append_leaf (P : Fin 3) {Lin : (Fin 3 → PopSources 3) →
    List (TimedTree (Fin 4))} (hLin : GoodForest Lin)
    (hLW : ∀ η d, Lin (Function.update η P d) = Lin η) {i : Fin 4} (h : ℝ)
    (hvalid : ∀ η, ValidForest (Lin η ++ [.leaf i h])) (hlen : ∀ η, (Lin η).length ≤ 3)
    (t : ℝ) (top : WithTop ℝ) :
    (Measure.pi fun _ : Fin 3 => popLaw 3).map
        (fun η => forestObs (popRun top t (Lin η ++ [.leaf i h]) (η P))) =
      nodeLaw ((Measure.pi fun _ : Fin 3 => popLaw 3).map fun η => forestObs (Lin η))
        (Measure.dirac (leafObs i h)) t top := by
  rw [pi_map_forestObs_popRun P (hLin.append (GoodForest.const _))
      (fun η d => by rw [hLW]) hvalid (fun η => by simp; have := hlen η; omega) top t,
    nodeLaw_dirac_right]
  congr 1
  rw [Measure.map_map (measurable_union_const _) hLin.measurable_forestObs]
  congr 1
  funext η
  rw [Function.comp_apply, forestObs_append]
  rfl

/-- A forest whose taxa are a permutation of a list without repetition has distinct taxa. -/
theorem validForest_of_perm {L : List (TimedTree (Fin 4))} {l : List (Fin 4)}
    (h : (lineageTaxa L).Perm l) (hl : l.Nodup) : ValidForest L := h.nodup_iff.2 hl

namespace QuartetSpeciesTree

/-- **The forest leaving the root population of a quartet species tree** has the law
`forestLaw S univ ⊤`. -/
theorem pi_map_forestObs_rootLineages (S : QuartetSpeciesTree) :
    (Measure.pi fun _ : Fin 3 => popLaw 3).map (fun η => forestObs (S.rootLineages η)) =
      S.forestLaw univ ⊤ := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    have hpq : ∀ η : Fin 3 → PopSources 3, (lineageTaxa (popRun (f : WithTop ℝ) 0
        [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0))).Perm [0, 1] := fun η =>
      (lineageTaxa_popRun_perm _ _ _ _).trans (by simp [lineageTaxa, TimedTree.leaf,
        GeneTree.leaves])
    have hqr : ∀ η : Fin 3 → PopSources 3, (lineageTaxa (popRun ((f + y₀ : ℝ) : WithTop ℝ) f
        (popRun (f : WithTop ℝ) 0 [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0) ++
          [.leaf 2 (f - lc)]) (η 1))).Perm [0, 1, 2] := fun η => by
      refine (lineageTaxa_popRun_perm _ _ _ _).trans ?_
      rw [lineageTaxa, List.flatMap_append, ← lineageTaxa]
      exact (hpq η).append_right _
    have hlpq : ∀ η : Fin 3 → PopSources 3, (popRun (f : WithTop ℝ) 0
        [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0)).length ≤ 2 := fun η => by
      simpa using length_popRun_le (f : WithTop ℝ) 0
        [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0)
    have hgpq := goodForest_popRun_const 0 (f : WithTop ℝ) 0
      [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)]
    have hgqr := GoodForest.popRun (Ω := Fin 3 → PopSources 3) (measurable_pi_apply 1)
      ((f + y₀ : ℝ) : WithTop ℝ) 0 (t := fun _ => f) measurable_const
      (hgpq.append (GoodForest.const [TimedTree.leaf (2 : Fin 4) (f - lc)]))
    simp only [rootLineages]
    rw [pi_map_forestObs_popRun_append_leaf 2 hgqr (fun η d => by
        simp only [Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
          Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)])
      _ (fun η => by
        refine validForest_of_perm (l := [0, 1, 2, 3]) ?_ (by decide)
        rw [lineageTaxa, List.flatMap_append, ← lineageTaxa]
        exact (hqr η).append_right _)
      (fun η => (length_popRun_le _ _ _ _).trans (by simp; have := hlpq η; omega)),
      pi_map_forestObs_popRun_append_leaf 1 hgpq (fun η d => by
        simp only [Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)])
      _ (fun η => by
        refine validForest_of_perm (l := [0, 1, 2]) ?_ (by decide)
        rw [lineageTaxa, List.flatMap_append, ← lineageTaxa]
        exact (hpq η).append_right _)
      (fun η => (hlpq η).trans (by norm_num)),
      pi_map_forestObs_popRun_pair 0 (by decide)]
    simp (config := {decide := true}) only [forestLaw, ite_true, ite_false]
  | balanced x₀ y₀ la lb lc ld =>
    have hpr : ∀ η : Fin 3 → PopSources 3, (lineageTaxa (popRun (x₀ : WithTop ℝ) 0
        [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0))).Perm [0, 1] := fun η =>
      (lineageTaxa_popRun_perm _ _ _ _).trans (by simp [lineageTaxa, TimedTree.leaf,
        GeneTree.leaves])
    have hqr : ∀ η : Fin 3 → PopSources 3, (lineageTaxa (popRun (x₀ : WithTop ℝ) (x₀ - y₀)
        [TimedTree.leaf (2 : Fin 4) (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)] (η 1))).Perm
        [2, 3] := fun η =>
      (lineageTaxa_popRun_perm _ _ _ _).trans (by simp [lineageTaxa, TimedTree.leaf,
        GeneTree.leaves])
    have hgpr := goodForest_popRun_const 0 (x₀ : WithTop ℝ) 0
      [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)]
    have hgqr := goodForest_popRun_const 1 (x₀ : WithTop ℝ) (x₀ - y₀)
      [TimedTree.leaf (2 : Fin 4) (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)]
    simp only [rootLineages]
    rw [pi_map_forestObs_popRun 2 (hgpr.append hgqr) (fun η d => by
        simp only [Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
          Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)])
      (fun η => by
        refine validForest_of_perm (l := [0, 1, 2, 3]) ?_ (by decide)
        rw [lineageTaxa, List.flatMap_append, ← lineageTaxa, ← lineageTaxa]
        exact (hpr η).append (hqr η))
      (fun η => by
        rw [List.length_append]
        have := length_popRun_le (x₀ : WithTop ℝ) 0
          [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0)
        have := length_popRun_le (x₀ : WithTop ℝ) (x₀ - y₀)
          [TimedTree.leaf (2 : Fin 4) (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)] (η 1)
        simp at *; omega) ⊤ x₀]
    have hu : ((Measure.pi fun _ : Fin 3 => popLaw 3).map fun η =>
        forestObs (popRun (x₀ : WithTop ℝ) 0
        [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0) ++
        popRun (x₀ : WithTop ℝ) (x₀ - y₀)
          [TimedTree.leaf (2 : Fin 4) (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)] (η 1))) =
        (((Measure.pi fun _ : Fin 3 => popLaw 3).map fun η => forestObs (popRun (x₀ : WithTop ℝ) 0
          [TimedTree.leaf (0 : Fin 4) (-la), .leaf 1 (-lb)] (η 0))).prod
          ((Measure.pi fun _ : Fin 3 => popLaw 3).map fun η =>
            forestObs (popRun (x₀ : WithTop ℝ) (x₀ - y₀)
            [TimedTree.leaf (2 : Fin 4) (x₀ - y₀ - lc), .leaf 3 (x₀ - y₀ - ld)] (η 1)))).map
          fun p => p.1.union p.2 := by
      simp_rw [forestObs_append]
      exact pi_map_union hgpr.measurable_forestObs hgqr.measurable_forestObs
        (S := {0}) (T := {1}) (by decide)
        (fun x y h => by rw [h 0 (Finset.mem_singleton_self 0)])
        (fun x y h => by rw [h 1 (Finset.mem_singleton_self 1)])
    rw [hu, pi_map_forestObs_popRun_pair 0 (by decide), pi_map_forestObs_popRun_pair 1 (by decide)]
    simp (config := {decide := true}) only [forestLaw, ite_true, ite_false]
    rfl

/-- **The law of the true gene tree of the coalescent on a quartet species tree**: its clusters
and their heights have the law of the forest of the quartet above the root. -/
theorem map_profile_geneTree (S : QuartetSpeciesTree) :
    sourcesLaw.map (fun ω => (S.geneTree ω).profile) = (S.forestLaw univ ⊤).map toProfile := by
  have hroot : ∀ η, ∃ T, S.rootLineages η = [T] := by
    intro η
    have hne : ∀ {top : WithTop ℝ} {t : ℝ} {L : List (TimedTree (Fin 4))} (s : PopSources 3),
        L ≠ [] → popRun top t L s ≠ [] := by
      intro top t L s hL e
      have h := (lineageTaxa_popRun_perm top t L s).length_eq
      rw [e] at h
      obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil L hL
      have hpos : 0 < (lineageTaxa L).length := List.length_pos_iff.2 fun h =>
        T.tree.leaves_ne_nil (List.flatMap_eq_nil_iff.1 h T hT)
      have h0 : (lineageTaxa ([] : List (TimedTree (Fin 4)))).length = 0 := rfl
      omega
    have h1 : (S.rootLineages η).length = 1 := by
      cases S <;> simp only [rootLineages] <;> refine length_popRun_top _ ?_ _ <;>
        exact List.append_ne_nil_of_left_ne_nil (hne _ (by simp)) _
    match e : S.rootLineages η, h1 with
    | [T], _ => exact ⟨T, rfl⟩
  have hfun : (fun ω => (S.geneTree ω).profile) =
      (fun η => toProfile (forestObs (S.rootLineages η))) ∘ fun ω P => quartetPopSources ω P := by
    funext ω
    simp only [Function.comp_apply, geneTree_eq]
    obtain ⟨T, hT⟩ := hroot fun P => quartetPopSources ω P
    rw [hT]
    exact profile_eq_toProfile T
  have hgood : GoodForest fun η : Fin 3 → PopSources 3 => S.rootLineages η := by
    cases S <;> simp only [rootLineages]
    · exact GoodForest.popRun (Ω := Fin 3 → PopSources 3) (measurable_pi_apply 2) ⊤ 0
        measurable_const ((GoodForest.popRun (Ω := Fin 3 → PopSources 3) (measurable_pi_apply 1)
          _ 0 measurable_const ((goodForest_popRun_const 0 _ _ _).append
            (GoodForest.const _))).append (GoodForest.const _))
    · exact GoodForest.popRun (Ω := Fin 3 → PopSources 3) (measurable_pi_apply 2) ⊤ 0
        measurable_const ((goodForest_popRun_const 0 _ _ _).append
          (goodForest_popRun_const 1 _ _ _))
  have hg : Measurable fun η : Fin 3 → PopSources 3 => toProfile (forestObs (S.rootLineages η)) :=
    measurable_toProfile.comp hgood.measurable_forestObs
  rw [hfun, ← Measure.map_map hg measurePreserving_quartetPopSources.measurable,
    measurePreserving_quartetPopSources.map_eq, ← pi_map_forestObs_rootLineages,
    Measure.map_map measurable_toProfile hgood.measurable_forestObs]
  rfl

end QuartetSpeciesTree

end Law

end Wastral
