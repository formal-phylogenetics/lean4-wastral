module

public import Wastral.Defs
public import Wastral.Support.Consistency
public import Wastral.Length.Theorem2

/-! # The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `Wastral.Defs`, a module that imports
only Mathlib, in the namespace `WastralChallenge`. The library states the paper's results with its
own definitions, in the namespace `Wastral`, and with the gene trees of `Phylogenetics`. This module
proves that each definition of the Challenge equals, or is equivalent to, the one of the library,
so that the Solution can apply the library's theorems to the Challenge's statements.

* **Weighting by support.** The model, `δ_G` and the bounds have the same text in both, and agree
  by `rfl`. The Challenge's random quantities are functions on the sample space
  `ℝ × Fin 3 × Fin 3`, the library's are functions of `(α, t, e)` read on it by `Wastral.onSample`.
  The weight `w_G(j)` is the support of `j` in the Challenge and of the estimated topology `e` in
  the library, the same where `e = j`. `IsBiasBounded` is a structure in each, with the same
  fields.
* **Trees.** `RootedTree.toGeneTree` sends the Challenge's rooted binary tree to the
  `Phylogenetics.GeneTree` with the same shape; it preserves the leaves, the leaf set and the
  clusters. With branch lengths `len`, `RootedTree.toGeneTreeData` is the library's gene tree
  with these lengths (and supports `0`): the Challenge's `δ` and length weights of `ab|cd`, `ac|bd`,
  `ad|bc` are the library's `GeneTreeData.delta` and `GeneTreeData.weightLength` of
  `quartetABCD`, `quartetACBD`, `quartetADBC`.
* **Timed trees and the coalescent.** `TimedTree.toLib` keeps the heights; it commutes with
  `leaf`, `join`, `mergeLineages`, `coalesceIn` and `coalescePopulation`, and preserves the
  parent heights, so the gene tree of a species tree is the library's gene tree of
  `QuartetSpeciesTree.toLib`, which keeps the branch lengths. The sources and their law are the
  same.
* **Weighting by length.** The Challenge's input gene tree under the naive model, with lengths
  `λ` times the branch lengths, is the library's `naiveGeneTree`; under the variable-rate model,
  with the lengths `suLength`, it is `variableGeneTree`. So `naiveX`, `variableX`,
  `probLengthWrong` and `probDeltaWrong` agree, and `IsRateLaw` is a structure in each, with the
  same fields. The constants of Propositions 2 and 3 and the two-point law are copies.
* **Four taxa.** On `Fin 4` every binary tree displays one of the three quartet trees, so the
  species tree `01|23` is an optimum of a score when the weight of `01|23` is the largest, and that
  weight is strictly the largest when `01|23` is the unique optimum.
-/

@[expose] public noncomputable section

namespace WastralChallenge

open Finset MeasureTheory ProbabilityTheory

/-! ### Weighting by support -/

/-- The law of the true quartet topology is the library's. -/
theorem mscProb_eq (θ : ℝ) : mscProb θ = Wastral.mscProb θ := rfl

/-- The probability of the estimated topology is the library's. -/
theorem estProb_eq (p : Fin 3 → ℝ) (α : ℝ) (t e : Fin 3) :
    estProb p α t e = Wastral.estProb p α t e := rfl

/-- A bias vector with bias at most `β` is one in the library's sense. -/
theorem isBiasBounded_iff (p : Fin 3 → ℝ) (β : ℝ) :
    IsBiasBounded p β ↔ Wastral.IsBiasBounded p β :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The worst-case bias vector is the library's. -/
theorem worstP_eq (β : ℝ) : worstP β = Wastral.worstP β := rfl

/-- The MSC+Error+Support model is the library's. -/
theorem supportModel_eq (μ : Measure ℝ) (θ : ℝ) (p : Fin 3 → ℝ) :
    supportModel μ θ p = Wastral.supportModel μ θ p := rfl

/-- `δ_G(j)` on the sample space is the library's, read on the sample space. -/
theorem deltaEst_eq (j : Fin 3) : deltaEst j = Wastral.onSample (Wastral.deltaEst j) := rfl

/-- `w_G(j)` on the sample space is the library's, read on the sample space. -/
theorem weightEst_eq (p : Fin 3 → ℝ) (j : Fin 3) :
    weightEst p j = Wastral.onSample (Wastral.weightEst p j) := by
  funext x
  simp only [weightEst, Wastral.onSample, Wastral.weightEst]
  split_ifs with h
  · rw [h]
    rfl
  · rfl

/-- `δ_G(ab|cd) - δ_G(j)` on the sample space is the library's difference. -/
theorem deltaEst_sub_eq (i j : Fin 3) :
    (fun x => deltaEst i x - deltaEst j x) =
      Wastral.onSample (Wastral.deltaEst i - Wastral.deltaEst j) :=
  rfl

/-- `w_G(ab|cd) - w_G(j)` on the sample space is the library's difference. -/
theorem weightEst_sub_eq (p : Fin 3 → ℝ) (i j : Fin 3) :
    (fun x => weightEst p i x - weightEst p j x) =
      Wastral.onSample (Wastral.weightEst p i - Wastral.weightEst p j) := by
  funext x
  rw [weightEst_eq, weightEst_eq]
  rfl

/-- The bound of Proposition 1 for unweighted ASTRAL is the library's. -/
theorem boundUnweighted_eq (θ α β : ℝ) :
    boundUnweighted θ α β = Wastral.boundUnweighted θ α β := rfl

/-- The bound of Proposition 1 for wASTRAL-s is the library's. -/
theorem boundWeighted_eq (θ α σ β : ℝ) :
    boundWeighted θ α σ β = Wastral.boundWeighted θ α σ β := rfl

/-- The cube `[0, 1]⁴` of the parameters is the library's. -/
theorem unitCube4_eq : unitCube4 = Wastral.unitCube4 := by
  ext x
  simp only [unitCube4, Wastral.unitCube4, Set.mem_ofPred_eq, Set.mem_prod]

/-- `D'` is the library's. -/
theorem Dprime_eq (ι : Type*) : Dprime ι = Wastral.Dprime ι := by
  simp only [Dprime, Wastral.Dprime, unitCube4_eq]
  rfl

/-- `D` is the library's. -/
theorem D_eq (ι : Type*) : D ι = Wastral.D ι := by
  simp only [D, Wastral.D, unitCube4_eq]
  rfl

/-! ### Trees -/

namespace RootedTree

variable {X : Type*}

/-- The tree as a gene tree of `Phylogenetics`, with the same shape and labels. -/
def toGeneTree : RootedTree X → Phylogenetics.GeneTree X
  | leaf x => .leaf x
  | node l r => .node l.toGeneTree r.toGeneTree

/-- The gene tree has the same leaves, from left to right. -/
theorem toGeneTree_leaves : ∀ t : RootedTree X, t.toGeneTree.leaves = t.leaves
  | leaf _ => rfl
  | node l r => by
    simp only [toGeneTree, Phylogenetics.GeneTree.leaves, leaves, toGeneTree_leaves l,
      toGeneTree_leaves r]

variable [DecidableEq X]

/-- The gene tree has the same leaf set. -/
theorem toGeneTree_leafSet (t : RootedTree X) : t.toGeneTree.leafSet = t.leafSet := by
  simp only [Phylogenetics.GeneTree.leafSet, leafSet, toGeneTree_leaves]

/-- The gene tree has the same clusters. -/
theorem toGeneTree_clusters : ∀ t : RootedTree X, t.toGeneTree.clusters = t.clusters
  | leaf _ => rfl
  | node l r => by
    simp only [toGeneTree, Phylogenetics.GeneTree.clusters, clusters, toGeneTree_leafSet,
      toGeneTree_clusters l, toGeneTree_clusters r]

/-- The tree with the branch lengths `len`, as a gene tree of the library (supports `0`). -/
def toGeneTreeData (t : RootedTree X) (len : Finset X → ℝ) : Wastral.GeneTreeData X :=
  ⟨t.toGeneTree, len, fun _ => 0⟩

/-- The branches are the edges of the library's gene tree. -/
theorem edges_eq (t : RootedTree X) (len : Finset X → ℝ) :
    t.edges = (t.toGeneTreeData len).edges := by
  simp only [edges, Wastral.GeneTreeData.edges, toGeneTreeData, toGeneTree_clusters,
    toGeneTree_leafSet]

/-- `l(x, y)` is the library's path length within the pair. -/
theorem pairLength_eq (t : RootedTree X) (len : Finset X → ℝ) (P : Finset X) :
    t.pairLength len P = (t.toGeneTreeData len).pairLength P := by
  simp only [pairLength, Wastral.GeneTreeData.pairLength, edges_eq t len]
  rfl

/-- The four taxa of the quartet tree with cherries `P`, `Q`. -/
theorem taxa_eq_union {s : Phylogenetics.QuartetTree X} {P Q : Finset X} (hs : s.val = {P, Q}) :
    s.taxa = P ∪ Q := by
  simp [Phylogenetics.QuartetTree.taxa, hs]

/-- The tree displays the quartet tree with cherries `P`, `Q` exactly when a gene tree of the
library with the same shape displays it. -/
theorem displays_iff {t : RootedTree X} {G : Wastral.GeneTreeData X} (hG : G.tree = t.toGeneTree)
    {s : Phylogenetics.QuartetTree X} {P Q : Finset X} (hs : s.val = {P, Q}) :
    t.Displays P Q ↔ G.Displays s := by
  simp only [Displays, Wastral.GeneTreeData.Displays, Wastral.GeneTreeData.leafSet, hG,
    toGeneTree_leafSet, toGeneTree_clusters, taxa_eq_union hs, hs, mem_insert, mem_singleton]

/-- `δ_G(PQ)` is the library's `δ_G` of the quartet tree with cherries `P`, `Q`. -/
theorem delta_eq {t : RootedTree X} {G : Wastral.GeneTreeData X} (hG : G.tree = t.toGeneTree)
    {s : Phylogenetics.QuartetTree X} {P Q : Finset X} (hs : s.val = {P, Q}) :
    t.delta P Q = G.delta s := by
  unfold delta Wastral.GeneTreeData.delta
  by_cases h : t.Displays P Q
  · rw [ite_eq_left h, ite_eq_left ((displays_iff hG hs).1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (displays_iff hG hs).2 h)]

/-- The weight by branch length (equation (4)) is the library's `weightLength`. -/
theorem lengthWeight_eq (t : RootedTree X) (len : Finset X → ℝ)
    {s : Phylogenetics.QuartetTree X} {P Q : Finset X} (hs : s.val = {P, Q}) (hPQ : P ≠ Q) :
    t.lengthWeight len P Q = (t.toGeneTreeData len).weightLength s := by
  unfold lengthWeight Wastral.GeneTreeData.weightLength Wastral.GeneTreeData.cherryLength
  rw [hs, sum_pair hPQ, pairLength_eq, pairLength_eq,
    delta_eq (G := t.toGeneTreeData len) rfl hs]

end RootedTree

section FourTaxa

open Wastral

/-- The tree displays `ab|cd` when the library's gene tree displays `quartetABCD`. -/
theorem RootedTree.displays_abcd {t : RootedTree (Fin 4)} {G : GeneTreeData (Fin 4)}
    (hG : G.tree = t.toGeneTree) : t.Displays {0, 1} {2, 3} ↔ G.Displays quartetABCD :=
  RootedTree.displays_iff hG rfl

/-- The tree displays `ac|bd` when the library's gene tree displays `quartetACBD`. -/
theorem RootedTree.displays_acbd {t : RootedTree (Fin 4)} {G : GeneTreeData (Fin 4)}
    (hG : G.tree = t.toGeneTree) : t.Displays {0, 2} {1, 3} ↔ G.Displays quartetACBD :=
  RootedTree.displays_iff hG rfl

/-- The tree displays `ad|bc` when the library's gene tree displays `quartetADBC`. -/
theorem RootedTree.displays_adbc {t : RootedTree (Fin 4)} {G : GeneTreeData (Fin 4)}
    (hG : G.tree = t.toGeneTree) : t.Displays {0, 3} {1, 2} ↔ G.Displays quartetADBC :=
  RootedTree.displays_iff hG rfl

/-- `δ_G(ab|cd)` is the library's. -/
theorem RootedTree.delta_abcd (t : RootedTree (Fin 4)) (len : Finset (Fin 4) → ℝ) :
    t.delta {0, 1} {2, 3} = (t.toGeneTreeData len).delta quartetABCD :=
  RootedTree.delta_eq (G := t.toGeneTreeData len) rfl rfl

/-- `δ_G(ac|bd)` is the library's. -/
theorem RootedTree.delta_acbd (t : RootedTree (Fin 4)) (len : Finset (Fin 4) → ℝ) :
    t.delta {0, 2} {1, 3} = (t.toGeneTreeData len).delta quartetACBD :=
  RootedTree.delta_eq (G := t.toGeneTreeData len) rfl rfl

/-- `w_G(ab|cd)` by branch length is the library's. -/
theorem RootedTree.lengthWeight_abcd (t : RootedTree (Fin 4)) (len : Finset (Fin 4) → ℝ) :
    t.lengthWeight len {0, 1} {2, 3} = (t.toGeneTreeData len).weightLength quartetABCD :=
  RootedTree.lengthWeight_eq t len rfl (by decide)

/-- `w_G(ac|bd)` by branch length is the library's. -/
theorem RootedTree.lengthWeight_acbd (t : RootedTree (Fin 4)) (len : Finset (Fin 4) → ℝ) :
    t.lengthWeight len {0, 2} {1, 3} = (t.toGeneTreeData len).weightLength quartetACBD :=
  RootedTree.lengthWeight_eq t len rfl (by decide)

end FourTaxa

/-! ### Timed trees and the coalescent -/

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- The timed tree of the library with the same tree and the same heights. -/
def toLib (T : TimedTree X) : Phylogenetics.TimedTree X := ⟨T.tree.toGeneTree, T.height⟩

omit [DecidableEq X] in
/-- A single lineage is the library's. -/
theorem toLib_leaf (x : X) (h : ℝ) : (leaf x h).toLib = Phylogenetics.TimedTree.leaf x h := rfl

/-- Two lineages coalescing give the library's coalescence of the two. -/
theorem toLib_join (u v : TimedTree X) (t : ℝ) :
    (u.join v t).toLib = u.toLib.join v.toLib t := by
  simp only [toLib, join, Phylogenetics.TimedTree.join, RootedTree.toGeneTree,
    RootedTree.toGeneTree_leafSet, RootedTree.toGeneTree_clusters]

/-- The height of the parent of a node is the library's. -/
theorem parentHeight_eq (T : TimedTree X) (C : Finset X) :
    T.parentHeight C = T.toLib.parentHeight C := by
  simp only [parentHeight, Phylogenetics.TimedTree.parentHeight, toLib,
    RootedTree.toGeneTree_clusters]

/-- The length of a branch is the library's, the parent height minus the height. -/
theorem branchLength_eq (T : TimedTree X) (C : Finset X) :
    T.branchLength C = (Wastral.TimedTree.toGeneTreeData T.toLib).len C := by
  simp only [branchLength, Wastral.TimedTree.toGeneTreeData, parentHeight_eq]
  rfl

end TimedTree

section Population

variable {X : Type*} [DecidableEq X]

/-- The pairs of positions of lineages are the library's. -/
theorem lineagePairs_eq (n : ℕ) : lineagePairs n = Phylogenetics.lineagePairs n := rfl

/-- Merging two lineages commutes with `TimedTree.toLib`. -/
theorem map_toLib_mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) :
    (mergeLineages ls i j t).map TimedTree.toLib =
      Phylogenetics.mergeLineages (ls.map TimedTree.toLib) i j t := by
  unfold mergeLineages Phylogenetics.mergeLineages
  rw [List.getElem?_map, List.getElem?_map]
  rcases hi : ls[i]? with _ | u <;> rcases hj : ls[j]? with _ | v <;>
    simp [List.eraseIdx_map, TimedTree.toLib_join]

/-- Kingman's coalescent in one population commutes with `TimedTree.toLib`. -/
theorem map_toLib_coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (steps : ℕ)
    (t : ℝ) (ls : List (TimedTree X)) :
    (coalesceIn wait pick top steps t ls).map TimedTree.toLib =
      Phylogenetics.coalesceIn wait pick top steps t (ls.map TimedTree.toLib) := by
  induction steps generalizing t ls with
  | zero => rfl
  | succ n ih =>
    simp only [coalesceIn, Phylogenetics.coalesceIn, Phylogenetics.pairAt, List.length_map,
      lineagePairs_eq]
    split_ifs
    · rw [ih, map_toLib_mergeLineages]
    · rfl

/-- Kingman's coalescent up to the top of a population commutes with `TimedTree.toLib`. -/
theorem map_toLib_coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (TimedTree X)) :
    (coalescePopulation wait pick top t ls).map TimedTree.toLib =
      Phylogenetics.coalescePopulation wait pick top t (ls.map TimedTree.toLib) := by
  simp only [coalescePopulation, Phylogenetics.coalescePopulation, map_toLib_coalesceIn,
    List.length_map]

end Population

/-! ### The sources, the species trees and the gene tree -/

/-- The coalescence rates are the library's. -/
theorem coalescenceRate_eq (n : ℕ) : coalescenceRate n = Phylogenetics.coalescenceRate n := rfl

/-- The law of the sources is the library's. -/
theorem sourcesLaw_eq : sourcesLaw = Wastral.sourcesLaw := rfl

/-- The waiting times read from the sources are the library's. -/
theorem Sources.wait_eq (ω : Sources) (P : Fin 3) (n : ℕ) :
    ω.wait P n = Wastral.Sources.wait ω P n :=
  rfl

/-- The choices of pairs read from the sources are the library's. -/
theorem Sources.pick_eq (ω : Sources) (P : Fin 3) (n : ℕ) :
    ω.pick P n = Wastral.Sources.pick ω P n :=
  rfl

namespace QuartetSpeciesTree

/-- The species tree of the library with the same shape and branch lengths. -/
def toLib : QuartetSpeciesTree → Wastral.QuartetSpeciesTree
  | caterpillar f y₀ la lb lc ld => .caterpillar f y₀ la lb lc ld
  | balanced x₀ y₀ la lb lc ld => .balanced x₀ y₀ la lb lc ld

/-- The internal branch `f` is the library's. -/
theorem f_eq (S : QuartetSpeciesTree) : S.f = S.toLib.f := by cases S <;> rfl

/-- The total length `L` of the other branches is the library's. -/
theorem L_eq (S : QuartetSpeciesTree) : S.L = S.toLib.L := by cases S <;> rfl

/-- A valid species tree is valid in the library's sense. -/
theorem isValid_iff (S : QuartetSpeciesTree) : S.IsValid ↔ S.toLib.IsValid := by
  cases S <;> rfl

/-- The clusters of the species tree are the library's. -/
theorem clusters_eq (S : QuartetSpeciesTree) : S.clusters = S.toLib.clusters := by
  cases S <;> rfl

/-- The heights of the species nodes are the library's. -/
theorem nodeHeight_eq (S : QuartetSpeciesTree) (D : Finset (Fin 4)) :
    S.nodeHeight D = S.toLib.nodeHeight D := by
  cases S <;> rfl

/-- The branch of the species tree in which a lineage lies is the library's. -/
theorem branchAt_eq (S : QuartetSpeciesTree) (C : Finset (Fin 4)) (h : ℝ) :
    S.branchAt C h = S.toLib.branchAt C h := by
  simp only [branchAt, Wastral.QuartetSpeciesTree.branchAt, clusters_eq, nodeHeight_eq]

/-- The gene tree of a species tree is the library's gene tree of the same species tree. -/
theorem geneTree_toLib (S : QuartetSpeciesTree) (ω : Sources) :
    (S.geneTree ω).toLib = S.toLib.geneTree ω := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    simp only [geneTree, Wastral.QuartetSpeciesTree.geneTree, toLib]
    rw [← TimedTree.toLib_leaf (X := Fin 4) 0 0, ← List.headD_map (f := TimedTree.toLib),
      map_toLib_coalescePopulation, List.map_append, map_toLib_coalescePopulation,
      List.map_append, map_toLib_coalescePopulation]
    rfl
  | balanced x₀ y₀ la lb lc ld =>
    simp only [geneTree, Wastral.QuartetSpeciesTree.geneTree, toLib]
    rw [← TimedTree.toLib_leaf (X := Fin 4) 0 0, ← List.headD_map (f := TimedTree.toLib),
      map_toLib_coalescePopulation, List.map_append, map_toLib_coalescePopulation,
      map_toLib_coalescePopulation]
    rfl

/-- The substitution-unit length of a branch of the gene tree is the library's. -/
theorem suLength_eq (S : QuartetSpeciesTree) (ρ : Finset (Fin 4) → ℝ → ℝ)
    (T : TimedTree (Fin 4)) : S.suLength ρ T = S.toLib.suLength ρ T.toLib := by
  funext C
  simp only [suLength, Wastral.QuartetSpeciesTree.suLength, branchAt_eq,
    TimedTree.parentHeight_eq]
  rfl

end QuartetSpeciesTree

/-! ### Weighting by length -/

/-- The tree of a timed tree with its branch lengths multiplied by `λ` is the library's scaled gene
tree. -/
theorem TimedTree.toGeneTreeData_scale {X : Type*} [DecidableEq X] (T : TimedTree X) (lam : ℝ) :
    T.tree.toGeneTreeData (fun C => lam * T.branchLength C) =
      (Wastral.TimedTree.toGeneTreeData T.toLib).scaleLength lam := by
  simp only [RootedTree.toGeneTreeData, Wastral.GeneTreeData.scaleLength,
    Wastral.TimedTree.toGeneTreeData, TimedTree.branchLength, TimedTree.parentHeight_eq]
  rfl

namespace QuartetSpeciesTree

/-- The input gene tree of the naive model is the library's `naiveGeneTree`. -/
theorem naiveGeneTree_eq (S : QuartetSpeciesTree) (lam : ℝ) (ω : Sources) :
    (S.geneTree ω).tree.toGeneTreeData (fun C => lam * (S.geneTree ω).branchLength C) =
      S.toLib.naiveGeneTree lam ω := by
  rw [TimedTree.toGeneTreeData_scale, geneTree_toLib]
  rfl

/-- The tree of a timed tree with the lengths of a rate field is the library's `suGeneTree`. -/
theorem suGeneTree_eq (S : QuartetSpeciesTree) (ρ : Finset (Fin 4) → ℝ → ℝ)
    (T : TimedTree (Fin 4)) :
    T.tree.toGeneTreeData (S.suLength ρ T) = S.toLib.suGeneTree ρ T.toLib := by
  rw [suLength_eq]
  rfl

/-- The input gene tree of the variable-rate model is the library's `variableGeneTree`. -/
theorem variableGeneTree_eq {Ω' : Type*} (S : QuartetSpeciesTree)
    (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ) (p : Sources × Ω') :
    (S.geneTree p.1).tree.toGeneTreeData (S.suLength (ρ p.2) (S.geneTree p.1)) =
      S.toLib.variableGeneTree ρ p := by
  rw [suGeneTree_eq, geneTree_toLib]
  rfl

/-- `X_G` under the naive model is the library's. -/
theorem naiveX_eq (lam : ℝ) (S : QuartetSpeciesTree) : S.naiveX lam = S.toLib.naiveX lam := by
  funext ω
  simp only [naiveX, Wastral.QuartetSpeciesTree.naiveX, Wastral.lengthGap,
    RootedTree.lengthWeight_abcd, RootedTree.lengthWeight_acbd, naiveGeneTree_eq]

/-- `X_G` under the variable-rate model is the library's. -/
theorem variableX_eq {Ω' : Type*} (S : QuartetSpeciesTree) (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ) :
    S.variableX ρ = S.toLib.variableX ρ := by
  funext p
  simp only [variableX, Wastral.QuartetSpeciesTree.variableX, Wastral.lengthGap,
    RootedTree.lengthWeight_abcd, RootedTree.lengthWeight_acbd, variableGeneTree_eq]

end QuartetSpeciesTree

/-- `E[X] / sqrt(Var[X])` is the library's. -/
theorem standardizedMean_eq {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    standardizedMean X μ = Wastral.standardizedMean X μ := rfl

/-- `probLengthWrong` is the library's, for the trees with their branch lengths. -/
theorem probLengthWrong_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → RootedTree (Fin 4)) (len : Ω → Finset (Fin 4) → ℝ) (k : ℕ) :
    probLengthWrong μ G len k =
      Wastral.probLengthWrong μ (fun ω => (G ω).toGeneTreeData (len ω)) k := by
  simp only [probLengthWrong, Wastral.probLengthWrong, RootedTree.lengthWeight_abcd,
    RootedTree.lengthWeight_acbd]

/-- `probDeltaWrong` is the library's, for the trees with any branch lengths. -/
theorem probDeltaWrong_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → RootedTree (Fin 4)) (len : Ω → Finset (Fin 4) → ℝ) (k : ℕ) :
    probDeltaWrong μ G k =
      Wastral.probDeltaWrong μ (fun ω => (G ω).toGeneTreeData (len ω)) k := by
  unfold probDeltaWrong Wastral.probDeltaWrong
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_congr rfl fun i _ => RootedTree.delta_abcd (G (g i)) (len (g i)),
    Finset.sum_congr rfl fun i _ => RootedTree.delta_acbd (G (g i)) (len (g i))]

/-- A law of rate fields with mean `λ` and variance at most `ε²` is one in the library's sense. -/
theorem isRateLaw_iff {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ) (lam ε : ℝ) :
    IsRateLaw ν ρ lam ε ↔ Wastral.IsRateLaw ν ρ lam ε :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- The constant of Proposition 2 is the library's. -/
theorem prop2Const_eq (lam : ℝ) : prop2Const lam = Wastral.prop2Const lam := rfl

/-- The printed constant of Proposition 2 is the library's. -/
theorem prop2PrintedConst_eq (lam : ℝ) : prop2PrintedConst lam = Wastral.prop2PrintedConst lam :=
  rfl

/-- The constant `C` of Proposition 3 is the library's. -/
theorem prop3C_eq (lam L : ℝ) : prop3C lam L = Wastral.prop3C lam L := rfl

/-- The constant `g` of Proposition 3 is the library's. -/
theorem prop3G_eq (lam : ℝ) : prop3G lam = Wastral.prop3G lam := rfl

/-- The printed bound `ε²` of Proposition 3 is the library's. -/
theorem printedEpsSq_eq (lam L : ℝ) : printedEpsSq lam L = Wastral.printedEpsSq lam L := rfl

/-- The bound `ε` of the proof of Proposition 3 is the library's. -/
theorem proofEps_eq (lam L : ℝ) : proofEps lam L = Wastral.proofEps lam L := rfl

/-- The constant of Proposition 3 is the library's. -/
theorem prop3Const_eq (lam : ℝ) : prop3Const lam = Wastral.prop3Const lam := rfl

/-- The law of the two-point multiplier is the library's. -/
theorem twoPointMultiplier_eq (lam ε : ℝ) :
    twoPointMultiplier lam ε = Wastral.twoPointMultiplier lam ε := rfl

/-- The library's single multiplier shared by all the segments is the constant rate field. -/
theorem globalRate_eq : Wastral.globalRate = fun m _ _ => m := by
  funext m D h
  simp [Wastral.globalRate, Wastral.segmentRate]

/-! ### Four taxa -/

section FourTaxa

open Wastral Phylogenetics

/-- On `Fin 4` every quartet tree is one of the three of `quartet4`. -/
theorem exists_eq_quartet4 (s : Phylogenetics.QuartetTree (Fin 4)) : ∃ j, s = quartet4 j := by
  by_cases h : s = quartet4 0
  · exact ⟨0, h⟩
  · have hs : s ∈ (quartet4 0).alternatives := Phylogenetics.QuartetTree.mem_alternatives.2
      ⟨by rw [Wastral.QuartetTree.taxa_eq_univ (Fintype.card_fin 4),
        Wastral.QuartetTree.taxa_eq_univ (Fintype.card_fin 4)], h⟩
    rw [alternatives_quartet4, mem_insert, mem_singleton] at hs
    rcases hs with h1 | h2
    exacts [⟨1, h1⟩, ⟨2, h2⟩]

/-- On `Fin 4` the quartet support of a binary tree is the weight of one of the three quartet
trees. -/
theorem exists_quartetSupport_eq {T : Finset (Finset (Fin 4))} (hT : IsBinaryTree T)
    (c : Phylogenetics.QuartetTree (Fin 4) → ℝ) : ∃ j, quartetSupport c T = c (quartet4 j) := by
  obtain ⟨s, -, hs⟩ := hT.exists_displays (q := univ) (by simp)
  obtain ⟨j, rfl⟩ := exists_eq_quartet4 s
  exact ⟨j, quartetSupport_eq_of_card_four (Fintype.card_fin 4) hT.isUnrootedTree hs c⟩

/-- The quartet support of the species tree `01|23` is the weight of `01|23`. -/
theorem quartetSupport_speciesTree4 (c : Phylogenetics.QuartetTree (Fin 4) → ℝ) :
    quartetSupport c speciesTree4 = c (quartet4 0) :=
  quartetSupport_eq_of_card_four (Fintype.card_fin 4) isBinaryTree_speciesTree4.isUnrootedTree
    displays_speciesTree4 c

/-- The species tree `01|23` is an optimum of the score when the weight of `01|23` is the
largest. -/
theorem isWQCOptimal_speciesTree4 {c : Phylogenetics.QuartetTree (Fin 4) → ℝ}
    (h : ∀ j, c (quartet4 j) ≤ c (quartet4 0)) : IsWQCOptimal c speciesTree4 := by
  refine ⟨isBinaryTree_speciesTree4, fun T hT => ?_⟩
  obtain ⟨j, hj⟩ := exists_quartetSupport_eq hT c
  rw [hj, quartetSupport_speciesTree4]
  exact h j

/-- When the species tree `01|23` is the unique optimum of the score, the weight of `01|23` is
strictly the largest. -/
theorem lt_of_isUniqueOptimum_speciesTree4 {c : Phylogenetics.QuartetTree (Fin 4) → ℝ}
    (h : IsUniqueOptimum c speciesTree4) {j : Fin 3} (hj : j ≠ 0) :
    c (quartet4 j) < c (quartet4 0) := by
  obtain ⟨T, hT, hTj⟩ := exists_isBinaryTree_displays_alternative isBinaryTree_speciesTree4
    displays_speciesTree4 (quartet4_mem_alternatives hj)
  have hne : T ≠ speciesTree4 := by
    rintro rfl
    exact hj (quartet4_injective (displays_speciesTree4_iff.1 hTj))
  have hlt := h.2 T hT hne
  rwa [quartetSupport_eq_of_card_four (Fintype.card_fin 4) hT.isUnrootedTree hTj,
    quartetSupport_speciesTree4] at hlt

/-- The total weight of `quartet4 j` over the first `k` genes of a sample of the support model. -/
theorem sampleScore_quartet4 {Ω : Type*} (f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ)
    (g : ℕ → Ω → ℝ × Fin 3 × Fin 3) (k : ℕ) (ω : Ω) (j : Fin 3) :
    sampleScore (fun i ω => quartetWeights4 f (g i ω)) k ω (quartet4 j) =
      ∑ i ∈ range k, onSample (f j) (g i ω) := by
  simp only [sampleScore, quartetWeights4_quartet4]

end FourTaxa

end WastralChallenge
