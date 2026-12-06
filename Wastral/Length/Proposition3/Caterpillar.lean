module

public import Wastral.Length.Proposition3.Explicit

/-!
# The rates above `q` in the caterpillar

In the caterpillar `(((a, b) p, c) q, d) r`, above the node `q` every lineage of `a`, `b` or `c`
lies in the branch `q–r` or in the root branch, and above `r` every lineage lies in the root
branch. So the SU length of a piece of a lineage above `q` (above `r` for a lineage of `d`) does
not depend on the lineage (`catPrim_upper`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics
open scoped Classical

namespace Wastral

namespace QuartetSpeciesTree

variable {f y₀ la lb lc ld : ℝ}

/-- Above `q`, a lineage of `a`, `b` or `c` lies in the branch `q–r` or in the root branch;
above `r` every lineage lies in the root branch. -/
theorem branchAt_caterpillar_upper {C : Finset (Fin 4)} (hC : C.Nonempty) {h : ℝ} (hf : f ≤ h)
    (h3 : 3 ∈ C → f + y₀ ≤ h) :
    (caterpillar f y₀ la lb lc ld).branchAt C h =
      if f + y₀ ≤ h then univ else {0, 1, 2} := by
  unfold branchAt
  have hU : (caterpillar f y₀ la lb lc ld).nodeHeight univ = f + y₀ := by unfold nodeHeight; rfl
  have h012 : (caterpillar f y₀ la lb lc ld).nodeHeight {0, 1, 2} = f := by
    unfold nodeHeight; rfl
  split_ifs with hs
  · have hmem : (univ : Finset (Fin 4)) ∈ (caterpillar f y₀ la lb lc ld).clusters.filter
        fun D => C ⊆ D ∧ (caterpillar f y₀ la lb lc ld).nodeHeight D ≤ h := by
      refine Finset.mem_filter.2 ⟨?_, Finset.subset_univ _, ?_⟩
      · show univ ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} : Finset (Finset (Fin 4)))
        decide
      · rw [hU]; exact hs
    exact top_unique (Finset.le_sup (f := id) hmem)
  · have h3C : 3 ∉ C := fun h => hs (h3 h)
    have hsub : C ⊆ {0, 1, 2} := by
      intro x hx
      have : x ≠ 3 := fun h => h3C (h ▸ hx)
      fin_cases x <;> simp_all
    apply le_antisymm
    · refine Finset.sup_le fun D hD => ?_
      obtain ⟨hD, hCD, hDh⟩ := Finset.mem_filter.1 hD
      simp only [clusters, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · exfalso
        obtain ⟨x, hx⟩ := hC
        have := hCD hx
        simp only [Finset.mem_singleton] at this
        exact h3C (this ▸ hx)
      · decide
      · decide
      · exfalso; rw [hU] at hDh; exact hs hDh
    · refine Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨?_, hsub, ?_⟩)
      · show ({0, 1, 2} : Finset (Fin 4)) ∈
          ({{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} : Finset (Finset (Fin 4)))
        decide
      · rw [h012]; exact hf

variable (f y₀ la lb lc ld) (r : RateField)

/-- The SU length along the lineage with cluster `C`, counted from the height of `r`. -/
def catPrim (C : Finset (Fin 4)) (t : ℝ) : ℝ :=
  ∫ h in (f + y₀)..t, r ((caterpillar f y₀ la lb lc ld).branchAt C h) h

/-- `catPrim` at the heights of the leaves and below `p`, kept apart from the heights above `q`. -/
def catLow (C : Finset (Fin 4)) (t : ℝ) : ℝ := catPrim f y₀ la lb lc ld r C t

/-- The SU length above `q`, common to all lineages there, counted from the height of `r`. -/
def catK (t : ℝ) : ℝ := catPrim f y₀ la lb lc ld r {0, 1, 2} t

/-- The rates along every lineage are integrable on bounded intervals. -/
def CatIntegrable : Prop :=
  ∀ C a b, IntervalIntegrable (fun h => r ((caterpillar f y₀ la lb lc ld).branchAt C h) h)
    volume a b

variable {f y₀ la lb lc ld r}

/-- An interval integral of the rate along a lineage as a difference of `catPrim`. -/
theorem integral_eq_catPrim (hr : CatIntegrable f y₀ la lb lc ld r) (C : Finset (Fin 4))
    (a b : ℝ) :
    ∫ h in a..b, r ((caterpillar f y₀ la lb lc ld).branchAt C h) h =
      catPrim f y₀ la lb lc ld r C b - catPrim f y₀ la lb lc ld r C a := by
  unfold catPrim
  rw [intervalIntegral.integral_interval_sub_left (hr C _ _) (hr C _ _)]

/-- Above `q` (above `r` for a lineage of `d`), the SU length does not depend on the lineage. -/
theorem catPrim_upper (hy : 0 ≤ y₀)
    {C : Finset (Fin 4)} (hC : C.Nonempty) {t : ℝ} (ht : f ≤ t) (h3 : 3 ∈ C → f + y₀ ≤ t) :
    catPrim f y₀ la lb lc ld r C t = catK f y₀ la lb lc ld r t := by
  unfold catK catPrim
  refine intervalIntegral.integral_congr fun h hh => ?_
  have hh' : min (f + y₀) t ≤ h := (Set.mem_uIcc.1 hh).elim
    (fun h1 => h1.1.trans' (min_le_left _ _)) (fun h1 => h1.1.trans' (min_le_right _ _))
  have hfh : f ≤ h := (le_min (by linarith) ht).trans hh'
  rw [branchAt_caterpillar_upper hC hfh (fun h3C => (le_min le_rfl (h3 h3C)).trans hh'),
    branchAt_caterpillar_upper (by decide) hfh (fun h => absurd h (by decide))]

/-- `catPrim` at the leaf `a`, kept apart. -/
theorem catPrim_leaf_a :
    catPrim f y₀ la lb lc ld r {0} (-la) = catLow f y₀ la lb lc ld r {0} (-la) := rfl
/-- `catPrim` at the leaf `b`, kept apart. -/
theorem catPrim_leaf_b :
    catPrim f y₀ la lb lc ld r {1} (-lb) = catLow f y₀ la lb lc ld r {1} (-lb) := rfl
/-- `catPrim` at the leaf `c`, kept apart. -/
theorem catPrim_leaf_c :
    catPrim f y₀ la lb lc ld r {2} (f - lc) = catLow f y₀ la lb lc ld r {2} (f - lc) := rfl
/-- `catPrim` at the leaf `d`, kept apart. -/
theorem catPrim_leaf_d :
    catPrim f y₀ la lb lc ld r {3} (f + y₀ - ld) = catLow f y₀ la lb lc ld r {3} (f + y₀ - ld) :=
  rfl
/-- `catPrim` at a coalescence in the branch `p–q`, kept apart. -/
theorem catPrim_low (C : Finset (Fin 4)) (ω : Sources) :
    catPrim f y₀ la lb lc ld r C (ω.clock 0 0) = catLow f y₀ la lb lc ld r C (ω.clock 0 0) := rfl

end QuartetSpeciesTree

end Wastral
