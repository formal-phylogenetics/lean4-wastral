module

public import Wastral.Length.MSCTimes.Naive
public import Wastral.Length.MSCTimes.Paths

/-!
# The variable-rate model on `n` taxa and its length weights on each quartet

Zhang, Mirarab 2022, Material and Methods, "Weighting by length", "Variable Rate Model", on a
species tree `S*` on any finite set `X` of taxa: for each gene, the branches of `S*` are cut into
segments, and the substitution-unit (SU) length of each segment `I` is its CU length times a
random multiplier `Λ^I`, the multipliers being jointly drawn from any law with `E[Λ^I] = λ`; each
branch of `G*` is cut at the same heights as the species tree, and each piece is multiplied by
the multiplier of the segment it runs along. As on four taxa (`Wastral.Length.Model`), a rate
field `ρ : MSCRateField X` gives the multiplier `ρ D h` on the branch of `S*` above its cluster
`D` at height `h`; the paper's segments are the piecewise constant fields `mscSegmentRate`.

* `mscBranchAt σ C h`: the branch of `σ` in which the lineage of the gene node with cluster `C`
  lies at height `h`, the branch above the highest node of `σ` at or below `h` whose cluster
  contains `C`.
* `mscSuLength σ ρ T C`: the SU length of the edge of `T` above its node with cluster `C`, the
  integral of the rate along the lineage of that node; `mscSuGeneTree σ ρ T`: the input gene tree
  with these lengths; `mscVariableGeneTree σ ρ p`: the input gene tree for the coalescent sources
  `p.1` and the rate field `ρ p.2`.

The rates along a path of the gene tree are those of the species branches it passes through. On a
quartet `e 0, …, e 3`, the induced rate field on the induced quartet species tree `S`
(`inducedRate σ e c r`, with heights measured from `c`) gives each branch of `S`, at each height,
the rate of the branch of `σ` that the lineages of its taxa pass through there. The length
weight (4) of `e(q)` in the input gene tree on `X` is the length weight of `q` in the four-taxon
input gene tree of the induced timed tree with the induced rate field
(`weightLength_mscSuGeneTree_restrictQuartet`), when the true gene tree fits `σ` and the rates are
locally integrable: both are computed from the integrals of the rate along the lineages of the
taxa, up to their most recent common ancestors (`TimedTree.Built.pairLength_eq`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics

namespace Wastral

open TimedTree

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The model -/

/-- A rate field on a species tree on `X`: `ρ D h` is the multiplier (SU per CU) on the branch
above the species node with cluster `D`, at the height `h` (CU). -/
abbrev MSCRateField (X : Type*) : Type _ := Finset X → ℝ → ℝ

/-- The branch of the species tree `σ` in which the lineage of the gene node with cluster `C` lies
at height `h`: the branch above the highest node of `σ` at or below `h` whose cluster contains `C`
(these nodes form a chain, so this is the union of their clusters). -/
def mscBranchAt (σ : SpeciesTree X) (C : Finset X) (h : ℝ) : Finset X :=
  (σ.clusters.filter fun D => C ⊆ D ∧ speciesHeight σ D ≤ h).sup id

/-- The SU length of the edge of the gene tree `T` above its node with cluster `C`: the integral
of the rate along the lineage of that node, from its height to the height of its parent. -/
def mscSuLength (σ : SpeciesTree X) (ρ : MSCRateField X) (T : TimedTree X) (C : Finset X) : ℝ :=
  ∫ h in T.height C..T.parentHeight C, ρ (mscBranchAt σ C h) h

/-- **The variable-rate model** (`model:variable`) on `n` taxa: the input gene tree `G`, with the
topology of the true gene tree `T = G*` and the SU lengths given by the rate field `ρ`. -/
def mscSuGeneTree (σ : SpeciesTree X) (ρ : MSCRateField X) (T : TimedTree X) :
    GeneTreeData X where
  tree := T.tree
  len := mscSuLength σ ρ T
  supp _ := 0

/-- The input gene tree of the variable-rate model for the coalescent sources `p.1` and the rate
field `ρ p.2`, drawn independently. -/
def mscVariableGeneTree {Ω' : Type*} (σ : SpeciesTree X) (ρ : Ω' → MSCRateField X)
    (p : MSCSources X × Ω') : GeneTreeData X :=
  mscSuGeneTree σ (ρ p.2) (mscGeneTree σ p.1)

/-- The paper's segments on `n` taxa: the branch above the species node with cluster `D` is cut at
the heights `cuts D`, and the segment field gives the multiplier `Λ D n` on its `n`-th segment. -/
def mscSegmentRate (cuts : Finset X → Finset ℝ) (Λ : Finset X → ℕ → ℝ) : MSCRateField X :=
  fun D h => Λ D ((cuts D).filter (· ≤ h)).card

/-- The rate field that `r` induces on the quartet species tree of `e 0, …, e 3` with heights
measured from `c`: on the branch of the quartet species tree above `D`, at height `h`, the rate of
the branch of `σ` in which the lineages of `e(D)` lie at the height `h + c`. -/
def inducedRate (σ : SpeciesTree X) (e : Fin 4 ↪ X) (c : ℝ) (r : MSCRateField X) : RateField :=
  fun D h => r (mscBranchAt σ (D.map e) (h + c)) (h + c)

/-! ### The branch of a lineage -/

omit [Fintype X] in
/-- The union of a nonempty finite chain of sets is one of them. -/
theorem sup_mem_of_nested {F : Finset (Finset X)} (hF : F.Nonempty)
    (hn : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) : F.sup id ∈ F := by
  rw [← sup'_eq_sup hF]
  refine sup'_mem (F : Set (Finset X)) (fun A hA B hB => ?_) F hF id fun A hA => hA
  rcases hn A hA B hB with h | h
  · rw [show A ⊔ B = B from sup_eq_right.2 h]
    exact hB
  · rw [show A ⊔ B = A from sup_eq_left.2 h]
    exact hA

/-- The branch of a lineage: when some node of `σ` at or below `h` contains `A`, the branch of
`A` at `h` is the highest such node. -/
theorem mscBranchAt_spec (σ : SpeciesTree X) {A : Finset X} (hA : A.Nonempty) {h : ℝ}
    {B : Finset X} (hB : B ∈ σ.clusters) (hAB : A ⊆ B) (hBh : speciesHeight σ B ≤ h) :
    mscBranchAt σ A h ∈ σ.clusters ∧ A ⊆ mscBranchAt σ A h ∧
      speciesHeight σ (mscBranchAt σ A h) ≤ h ∧
      ∀ B' ∈ σ.clusters, A ⊆ B' → speciesHeight σ B' ≤ h → B' ⊆ mscBranchAt σ A h := by
  have hmem : mscBranchAt σ A h ∈ σ.clusters.filter fun D => A ⊆ D ∧ speciesHeight σ D ≤ h := by
    refine sup_mem_of_nested ⟨B, mem_filter.2 ⟨hB, hAB, hBh⟩⟩ fun D hD D' hD' => ?_
    rw [mem_filter] at hD hD'
    obtain ⟨a, ha⟩ := hA
    rcases σ.laminar D hD.1 D' hD'.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hD'.2.1 ha) (disjoint_left.1 h (hD.2.1 ha))
  rw [mem_filter] at hmem
  exact ⟨hmem.1, hmem.2.1, hmem.2.2, fun B' hB' hAB' hB'h =>
    le_sup (f := id) (mem_filter.2 ⟨hB', hAB', hB'h⟩)⟩

/-- The lineage of a set `A'` containing `A` runs along the branch of `A` once some node of `σ` at
or below the height contains `A'`. -/
theorem mscBranchAt_eq_of_subset (σ : SpeciesTree X) {A A' : Finset X} (hA : A.Nonempty)
    (hAA' : A ⊆ A') {h : ℝ} {B : Finset X} (hB : B ∈ σ.clusters) (hA'B : A' ⊆ B)
    (hBh : speciesHeight σ B ≤ h) : mscBranchAt σ A' h = mscBranchAt σ A h := by
  obtain ⟨hM, hAM, hMh, hMmax⟩ := mscBranchAt_spec σ hA hB (hAA'.trans hA'B) hBh
  obtain ⟨hM', hAM', hM'h, hM'max⟩ := mscBranchAt_spec σ (hA.mono hAA') hB hA'B hBh
  have hA'M : A' ⊆ mscBranchAt σ A h := hA'B.trans (hMmax B hB (hAA'.trans hA'B) hBh)
  exact Subset.antisymm (hMmax _ hM' (hAA'.trans hAM') hM'h) (hM'max _ hM hA'M hMh)

/-- The height of the most recent common ancestor of a set is that of its smallest cluster. -/
theorem speciesHeight_lca (σ : SpeciesTree X) (S : Finset X) :
    speciesHeight σ (lca σ.clusters S) = speciesHeight σ S := by
  unfold speciesHeight
  congr 1
  refine sum_congr (filter_congr fun B hB => ?_) fun _ _ => rfl
  rw [lca_subset_iff hB]

/-- A gene tree fitting `σ`: each node no lower than the most recent common ancestor in `σ` of its
taxa. Its most recent common ancestors fit `σ` too. -/
theorem speciesHeight_le_mrcaHeight (σ : SpeciesTree X) {T : TimedTree X}
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) {S : Finset X}
    (hS : S ⊆ T.tree.leafSet) : speciesHeight σ S ≤ T.mrcaHeight S := by
  obtain ⟨⟨C, hC, hSC, hCeq⟩, -⟩ := T.mrcaHeight_spec hS
  rw [← hCeq]
  exact (speciesHeight_mono σ hSC).trans (hfit C hC)

/-- On a gene tree fitting `σ`, the lineage of a node runs, above the node, along the branch of
any of its taxa. -/
theorem mscBranchAt_eq_singleton (σ : SpeciesTree X) {T : TimedTree X}
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) {C : Finset X}
    (hC : C ∈ T.tree.clusters) {x : X} (hx : x ∈ C) {h : ℝ} (hh : T.height C ≤ h) :
    mscBranchAt σ C h = mscBranchAt σ {x} h := by
  have hCne : C.Nonempty := ⟨x, hx⟩
  refine mscBranchAt_eq_of_subset σ (singleton_nonempty x) (singleton_subset_iff.2 hx)
    (σ.isHierarchy.lca_mem hCne) (subset_lca _ _) ?_
  rw [speciesHeight_lca σ C]
  exact (hfit C hC).trans hh

/-- The clusters of a quartet species tree are nested or disjoint. -/
theorem QuartetSpeciesTree.laminar (S : QuartetSpeciesTree) :
    ∀ D ∈ S.clusters, ∀ D' ∈ S.clusters, D ⊆ D' ∨ D' ⊆ D ∨ Disjoint D D' := by
  cases S with
  | caterpillar =>
    show ∀ D ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} : Finset (Finset (Fin 4))),
      ∀ D' ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} : Finset (Finset (Fin 4))),
        D ⊆ D' ∨ D' ⊆ D ∨ Disjoint D D'
    decide
  | balanced =>
    show ∀ D ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} : Finset (Finset (Fin 4))),
      ∀ D' ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} : Finset (Finset (Fin 4))),
        D ⊆ D' ∨ D' ⊆ D ∨ Disjoint D D'
    decide

/-- On the induced quartet species tree, the lineage of a gene node containing the taxon `x` runs,
in the branch of the quartet species tree at height `h`, along the branch of `σ` of `e x` at the
height `h + c`, once some node of the quartet species tree at or below `h` contains the gene
node. -/
theorem mscBranchAt_branchAt (σ : SpeciesTree X) {e : Fin 4 ↪ X} {S : QuartetSpeciesTree}
    (hS : S.IsInducedBy σ e) {C : Finset (Fin 4)} {x : Fin 4} (hx : x ∈ C) {h : ℝ}
    (hK : ∃ D ∈ S.clusters, C ⊆ D ∧ S.nodeHeight D ≤ h) :
    mscBranchAt σ ((S.branchAt C h).map e)
        (h + speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) =
      mscBranchAt σ {e x} (h + speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) := by
  obtain ⟨D, hD, hCD, hDh⟩ := hK
  have hmem : S.branchAt C h ∈ S.clusters.filter fun D => C ⊆ D ∧ S.nodeHeight D ≤ h := by
    refine sup_mem_of_nested ⟨D, mem_filter.2 ⟨hD, hCD, hDh⟩⟩ fun D₁ hD₁ D₂ hD₂ => ?_
    rw [mem_filter] at hD₁ hD₂
    rcases S.laminar D₁ hD₁.1 D₂ hD₂.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hD₂.2.1 hx) (disjoint_left.1 h (hD₁.2.1 hx))
  rw [mem_filter] at hmem
  obtain ⟨hDs, hCDs, hDsh⟩ := hmem
  have hne : ((S.branchAt C h).map e).Nonempty := ⟨e x, mem_map_of_mem e (hCDs hx)⟩
  refine mscBranchAt_eq_of_subset σ (singleton_nonempty _)
    (singleton_subset_iff.2 (mem_map_of_mem e (hCDs hx))) (σ.isHierarchy.lca_mem hne)
    (subset_lca _ _) ?_
  rw [speciesHeight_lca σ _]
  have := hS.nodeHeight _ hDs
  linarith

/-! ### The length weights of a quartet -/

/-- The integral of the rate `r` along the lineage of the taxon `x`, from `0` to `a`. -/
def lineageRateIntegral (σ : SpeciesTree X) (r : MSCRateField X) (x : X) (a : ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..a, r (mscBranchAt σ {x} h) h

omit [Fintype X] in
/-- In a built tree, the most recent common ancestor of the taxa of a cluster is its node. -/
theorem TimedTree.Built.mrcaHeight_of_mem {T : TimedTree X} (hT : T.Built) {C : Finset X}
    (hC : C ∈ T.tree.clusters) : T.mrcaHeight C = T.height C :=
  mrcaHeight_eq_of ⟨C, hC, Subset.rfl, rfl⟩ fun _ hD hCD => hT.height_mono hC hD hCD

/-- On a built gene tree fitting `σ`, the SU length of an edge is the increment of the integral of
the rate along the lineage of any taxon below it. -/
theorem mscSuLength_eq (σ : SpeciesTree X) {T : TimedTree X} (hT : T.Built)
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) (r : MSCRateField X)
    {x : X} (hloc : ∀ a b, IntervalIntegrable (fun h => r (mscBranchAt σ {x} h) h) volume a b)
    {C : Finset X} (hC : C ∈ T.tree.clusters) (hCr : C ≠ T.tree.leafSet) (hx : x ∈ C) :
    mscSuLength σ r T C = lineageRateIntegral σ r x (T.parentHeight C) -
      lineageRateIntegral σ r x (T.height C) := by
  have hle : T.height C ≤ T.parentHeight C := by
    have := TimedTree.Built.len_nonneg hT C (mem_erase.2 ⟨hCr, hC⟩)
    simp only [TimedTree.toGeneTreeData, sub_nonneg] at this
    exact this
  unfold mscSuLength lineageRateIntegral
  rw [intervalIntegral.integral_interval_sub_left (hloc _ _) (hloc _ _)]
  refine intervalIntegral.integral_congr fun h hh => ?_
  rw [Set.uIcc_of_le hle] at hh
  rw [mscBranchAt_eq_singleton σ hfit hC hx hh.1]

/-- On the timed tree induced on a quartet by a built gene tree fitting `σ`, the nodes of the
induced quartet species tree below a gene node, at or below its height, are not empty. -/
theorem exists_node_le_height (σ : SpeciesTree X) {T : TimedTree X} (hT : T.Built)
    (hl : T.tree.leafSet = univ)
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) {e : Fin 4 ↪ X}
    {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e) {C : Finset (Fin 4)}
    (hC : C ∈ (TimedTree.restrictQuartet T e
      (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).tree.clusters) :
    ∃ D ∈ S.clusters, C ⊆ D ∧ S.nodeHeight D ≤
      (TimedTree.restrictQuartet T e
        (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).height C := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)
  obtain ⟨hRb, -, -, hRm⟩ := TimedTree.Built.restrictQuartet_spec hT hl e c
  have hCne : C.Nonempty := Phylogenetics.GeneTree.nonempty_of_mem_clusters hC
  have hne : (C.map e).Nonempty := hCne.map
  set B := lca σ.clusters (C.map e)
  have hB : B ∈ σ.clusters := σ.isHierarchy.lca_mem hne
  have hCB : C.map e ⊆ B := subset_lca _ _
  have hCD : C ⊆ Finset.preimage B e e.injective.injOn :=
    Finset.map_subset_iff_subset_preimage.1 hCB
  have hD : Finset.preimage B e e.injective.injOn ∈ S.clusters :=
    (hS.mem_clusters _).2 ⟨hCne.mono hCD, B, hB, inter_map_univ e B⟩
  refine ⟨_, hD, hCD, ?_⟩
  rw [hS.nodeHeight _ hD, ← TimedTree.Built.mrcaHeight_of_mem hRb hC, hRm C hCne]
  have h1 : speciesHeight σ ((Finset.preimage B e e.injective.injOn).map e) ≤ speciesHeight σ B :=
    speciesHeight_mono σ (by rw [← inter_map_univ]; exact inter_subset_left)
  have h2 := speciesHeight_lca σ (C.map e)
  have h3 := speciesHeight_le_mrcaHeight σ hfit (S := C.map e) (by rw [hl]; exact subset_univ _)
  linarith

/-- On the timed tree induced on a quartet by a built gene tree fitting `σ`, with the induced rate
field on the induced quartet species tree, the SU length of an edge is the increment of the
integral of the rate along the lineage, in `σ`, of any taxon below it. -/
theorem suLength_restrictQuartet_eq (σ : SpeciesTree X) {T : TimedTree X} (hT : T.Built)
    (hl : T.tree.leafSet = univ)
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) {e : Fin 4 ↪ X}
    {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e) (r : MSCRateField X) {x : Fin 4}
    (hloc : ∀ a b, IntervalIntegrable (fun h => r (mscBranchAt σ {e x} h) h) volume a b)
    {C : Finset (Fin 4)}
    (hC : C ∈ (TimedTree.restrictQuartet T e
      (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).tree.clusters)
    (hCr : C ≠ (TimedTree.restrictQuartet T e
      (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).tree.leafSet) (hx : x ∈ C) :
    S.suLength (inducedRate σ e (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) r)
        (TimedTree.restrictQuartet T e (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))) C =
      lineageRateIntegral σ r (e x) ((TimedTree.restrictQuartet T e
          (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).parentHeight C +
        speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) -
      lineageRateIntegral σ r (e x) ((TimedTree.restrictQuartet T e
          (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).height C +
        speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)
  set R := TimedTree.restrictQuartet T e c
  obtain ⟨hRb, -, -, -⟩ := TimedTree.Built.restrictQuartet_spec hT hl e c
  obtain ⟨D, hD, hCD, hDh⟩ := exists_node_le_height σ hT hl hfit hS hC
  have hle : R.height C ≤ R.parentHeight C := by
    have := TimedTree.Built.len_nonneg hRb C (mem_erase.2 ⟨hCr, hC⟩)
    simp only [TimedTree.toGeneTreeData, sub_nonneg] at this
    exact this
  unfold QuartetSpeciesTree.suLength lineageRateIntegral
  rw [intervalIntegral.integral_interval_sub_left (hloc _ _) (hloc _ _),
    ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun h hh => ?_
  rw [Set.uIcc_of_le hle] at hh
  simp only [inducedRate]
  rw [mscBranchAt_branchAt σ hS hx ⟨D, hD, hCD, hDh.trans hh.1⟩]

/-- **The length weights of a quartet under the variable-rate model depend only on the induced
timed tree and on the rates along its paths.** Let `T` be a built gene tree on all the taxa
fitting `σ`, `S` the quartet species tree that `σ` induces on `e 0, …, e 3`, and `r` a rate field
whose rates along the lineages are locally integrable. The length weight (4) of `e(q)` in the
input gene tree of `T` with the rates `r` is the length weight of `q` in the input gene tree, on
`S`, of the timed tree that `T` induces on the quartet with the induced rate field. -/
theorem weightLength_mscSuGeneTree_restrictQuartet (σ : SpeciesTree X) {T : TimedTree X}
    (hT : T.Built) (hl : T.tree.leafSet = univ)
    (hfit : ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C) {e : Fin 4 ↪ X}
    {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e) (r : MSCRateField X)
    (hloc : ∀ x a b, IntervalIntegrable (fun h => r (mscBranchAt σ {x} h) h) volume a b)
    (q : QuartetTree (Fin 4)) :
    (mscSuGeneTree σ r T).weightLength (q.map e.injective) =
      (S.suGeneTree (inducedRate σ e (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) r)
        (TimedTree.restrictQuartet T e
          (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)))).weightLength q := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)
  obtain ⟨hRb, hRl, -, hRm⟩ := TimedTree.Built.restrictQuartet_spec hT hl e c
  set R := TimedTree.restrictQuartet T e c
  have hcherry : (mscSuGeneTree σ r T).cherryLength (q.map e.injective) =
      (S.suGeneTree (inducedRate σ e c r) R).cherryLength q := by
    unfold GeneTreeData.cherryLength
    rw [QuartetTree.map_val, sum_image fun B _ B' _ h => image_injective e.injective h]
    refine sum_congr rfl fun P hP => ?_
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (q.card_of_mem hP)
    have hexy : e x ≠ e y := fun h => hxy (e.injective h)
    rw [image_insert, image_singleton,
      TimedTree.Built.pairLength_eq hT hexy (by simp [hl]) (by simp [hl]) (mscSuGeneTree σ r T) rfl
        (lineageRateIntegral σ r (e x)) (lineageRateIntegral σ r (e y))
        (fun C hC hCr hxC _ => mscSuLength_eq σ hT hfit r (hloc _) hC hCr hxC)
        (fun C hC hCr hyC _ => mscSuLength_eq σ hT hfit r (hloc _) hC hCr hyC),
      TimedTree.Built.pairLength_eq hRb hxy (by simp [hRl]) (by simp [hRl])
        (S.suGeneTree (inducedRate σ e c r) R) rfl (fun a => lineageRateIntegral σ r (e x) (a + c))
        (fun a => lineageRateIntegral σ r (e y) (a + c))
        (fun C hC hCr hxC _ => suLength_restrictQuartet_eq σ hT hl hfit hS r (hloc _) hC hCr hxC)
        (fun C hC hCr hyC _ => suLength_restrictQuartet_eq σ hT hl hfit hS r (hloc _) hC hCr hyC),
      ← TimedTree.Built.mrcaHeight_singleton hRb (by simp [hRl] : x ∈ R.tree.leafSet),
      ← TimedTree.Built.mrcaHeight_singleton hRb (by simp [hRl] : y ∈ R.tree.leafSet),
      hRm _ (insert_nonempty _ _), hRm _ (singleton_nonempty _), hRm _ (singleton_nonempty _),
      ← TimedTree.Built.mrcaHeight_singleton hT (by simp [hl] : e x ∈ T.tree.leafSet),
      ← TimedTree.Built.mrcaHeight_singleton hT (by simp [hl] : e y ∈ T.tree.leafSet)]
    simp only [map_insert, map_singleton, sub_add_cancel]
  have hdisp := displays_restrictQuartet_iff hT hl e c q (mscSuGeneTree σ r T)
    (S.suGeneTree (inducedRate σ e c r) R) rfl rfl
  unfold GeneTreeData.weightLength GeneTreeData.delta
  rw [hcherry]
  congr 1
  by_cases h : (S.suGeneTree (inducedRate σ e c r) R).Displays q
  · rw [ite_eq_left h, ite_eq_left (hdisp.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hdisp.1 h)]

end Wastral
