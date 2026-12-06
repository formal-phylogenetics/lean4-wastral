module

public import Wastral.Length.Proposition3.Explicit
public import Wastral.Length.Proposition3.AeFacts

/-!
# The rates above the root in the balanced tree

In the balanced tree `((a, b) p, (c, d) q) r`, above the root `r` every lineage lies in the root
branch, so the SU length of a piece of a lineage above `r` does not depend on the lineage
(`balPrim_upper`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics
open scoped Classical

namespace Wastral

namespace QuartetSpeciesTree

variable {x₀ y₀ la lb lc ld : ℝ}

/-- Above the root of the balanced tree, every lineage lies in the root branch. -/
theorem branchAt_balanced_upper (C : Finset (Fin 4)) {h : ℝ} (hx : x₀ ≤ h) :
    (balanced x₀ y₀ la lb lc ld).branchAt C h = univ := by
  unfold branchAt
  have hU : (balanced x₀ y₀ la lb lc ld).nodeHeight univ = x₀ := by unfold nodeHeight; rfl
  have hmem : (univ : Finset (Fin 4)) ∈ (balanced x₀ y₀ la lb lc ld).clusters.filter
      fun D => C ⊆ D ∧ (balanced x₀ y₀ la lb lc ld).nodeHeight D ≤ h := by
    refine Finset.mem_filter.2 ⟨?_, Finset.subset_univ _, ?_⟩
    · show univ ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ} : Finset (Finset (Fin 4)))
      decide
    · rw [hU]; exact hx
  exact top_unique (Finset.le_sup (f := id) hmem)

variable (x₀ y₀ la lb lc ld) (r : RateField)

/-- The SU length along the lineage with cluster `C`, counted from the height of the root. -/
def balPrim (C : Finset (Fin 4)) (t : ℝ) : ℝ :=
  ∫ h in x₀..t, r ((balanced x₀ y₀ la lb lc ld).branchAt C h) h

/-- `balPrim` below the root, kept apart from the heights above the root. -/
def balLow (C : Finset (Fin 4)) (t : ℝ) : ℝ := balPrim x₀ y₀ la lb lc ld r C t

/-- The SU length above the root, common to all lineages there. -/
def balK (t : ℝ) : ℝ := balPrim x₀ y₀ la lb lc ld r univ t

variable {x₀ y₀ la lb lc ld r}

/-- An interval integral of the rate along a lineage as a difference of `balPrim`. -/
theorem integral_eq_balPrim (hr : RateIntegrable (balanced x₀ y₀ la lb lc ld) r)
    (C : Finset (Fin 4)) (a b : ℝ) :
    ∫ h in a..b, r ((balanced x₀ y₀ la lb lc ld).branchAt C h) h =
      balPrim x₀ y₀ la lb lc ld r C b - balPrim x₀ y₀ la lb lc ld r C a := by
  unfold balPrim
  rw [intervalIntegral.integral_interval_sub_left (hr C _ _) (hr C _ _)]

/-- Above the root the SU length does not depend on the lineage. -/
theorem balPrim_upper {C : Finset (Fin 4)} {t : ℝ} (ht : x₀ ≤ t) :
    balPrim x₀ y₀ la lb lc ld r C t = balK x₀ y₀ la lb lc ld r t := by
  unfold balK balPrim
  refine intervalIntegral.integral_congr fun h hh => ?_
  have hxh : x₀ ≤ h := (Set.mem_uIcc.1 hh).elim (fun h1 => h1.1) (fun h1 => ht.trans h1.1)
  rw [branchAt_balanced_upper C hxh, branchAt_balanced_upper univ hxh]

/-- `balPrim` at the leaf `a`, kept apart. -/
theorem balPrim_leaf_a :
    balPrim x₀ y₀ la lb lc ld r {0} (-la) = balLow x₀ y₀ la lb lc ld r {0} (-la) := rfl
/-- `balPrim` at the leaf `b`, kept apart. -/
theorem balPrim_leaf_b :
    balPrim x₀ y₀ la lb lc ld r {1} (-lb) = balLow x₀ y₀ la lb lc ld r {1} (-lb) := rfl
/-- `balPrim` at the leaf `c`, kept apart. -/
theorem balPrim_leaf_c : balPrim x₀ y₀ la lb lc ld r {2} (x₀ - y₀ - lc) =
    balLow x₀ y₀ la lb lc ld r {2} (x₀ - y₀ - lc) := rfl
/-- `balPrim` at the leaf `d`, kept apart. -/
theorem balPrim_leaf_d : balPrim x₀ y₀ la lb lc ld r {3} (x₀ - y₀ - ld) =
    balLow x₀ y₀ la lb lc ld r {3} (x₀ - y₀ - ld) := rfl
/-- `balPrim` at a coalescence below `r` in the branch `p–r`, kept apart. -/
theorem balPrim_low_p (C : Finset (Fin 4)) (ω : Sources) :
    balPrim x₀ y₀ la lb lc ld r C (ω.clock 0 0) = balLow x₀ y₀ la lb lc ld r C (ω.clock 0 0) :=
  rfl
/-- `balPrim` at a coalescence below `r` in the branch `q–r`, kept apart. -/
theorem balPrim_low_q (C : Finset (Fin 4)) (ω : Sources) :
    balPrim x₀ y₀ la lb lc ld r C (x₀ - y₀ + ω.clock 1 0) =
      balLow x₀ y₀ la lb lc ld r C (x₀ - y₀ + ω.clock 1 0) := rfl

end QuartetSpeciesTree

end Wastral
