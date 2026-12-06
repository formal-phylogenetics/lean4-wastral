module

public import Wastral.Length.Coalescent

/-!
# The random sources of the multispecies coalescent with coalescence times on `n` taxa

Zhang, Mirarab 2022, Supplementary Material, equation (10), on a species tree on any finite set
`X` of taxa (Remarks 1 and 2 for wASTRAL-bl on more than four taxa).

The multispecies coalescent with coalescence times is built population by population
(`Wastral.Length.MSCTimes.GeneTree`), as on four taxa (`Wastral.Length.Coalescent`): in each
population, while `n ≥ 2` lineages are present, the waiting time to the next coalescence is
exponential with rate `C(n, 2)` and the two lineages that coalesce are a uniformly chosen pair,
independent of the waiting time. The waiting times and the pairs are read from independent random
sources, one fresh source for each population and each number of lineages in it.

* `MSCSources X`: for each set `A` of taxa (a population when `A` is a cluster of the species tree;
  the other sets are not used) and each number `k + 2` of lineages (`k : Fin (card X)`), a waiting
  time and the index of the coalescing pair among the `C(k + 2, 2)` pairs.
* `mscSourcesLaw X`: their law, the product of exponential laws of rates `C(k + 2, 2)` and of
  uniform laws on the pairs.
* `mscSourcesLaw_clock`, `mscSourcesLaw_pair`, `iIndepFun_mscClocks`, `iIndepFun_mscPairs`,
  `indepFun_mscClocks_mscPairs`: equation (10), as properties of the sources.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Wastral

/-- Among `k + 2` lineages there is at least one pair. -/
instance (k : ℕ) : NeZero ((k + 2).choose 2) := ⟨(Nat.choose_pos (by omega)).ne'⟩

variable (X : Type*) [Fintype X]

/-- The independent random sources of the coalescent of one gene on a species tree on `X`: for
each set `A` of taxa and each number `k + 2` of lineages (`k : Fin (card X)`), a waiting time and
the index of the coalescing pair among the `C(k + 2, 2)` pairs of `k + 2` lineages. -/
abbrev MSCSources : Type _ :=
  (Finset X → Fin (Fintype.card X) → ℝ) ×
    (Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2))

/-- The law of the waiting times: independent, the one of population `A` with `k + 2` lineages
exponential with rate `C(k + 2, 2)`. -/
def mscClocksLaw : Measure (Finset X → Fin (Fintype.card X) → ℝ) :=
  Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
    expMeasure (coalescenceRate ((k : ℕ) + 2))

/-- The law of the choices of pairs: independent and uniform. -/
def mscPairsLaw :
    Measure (Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2)) :=
  Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
    uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2)))

/-- The law of the sources: the waiting times and, independently, the choices of pairs. -/
def mscSourcesLaw : Measure (MSCSources X) := (mscClocksLaw X).prod (mscPairsLaw X)

instance : IsProbabilityMeasure (mscClocksLaw X) := by
  unfold mscClocksLaw
  infer_instance

instance : IsProbabilityMeasure (mscPairsLaw X) := by
  unfold mscPairsLaw
  infer_instance

instance : IsProbabilityMeasure (mscSourcesLaw X) := by
  unfold mscSourcesLaw
  infer_instance

variable {X}

namespace MSCSources

/-- The waiting time of population `A` while `k + 2` lineages are in it. -/
def clock (ω : MSCSources X) (A : Finset X) (k : Fin (Fintype.card X)) : ℝ := ω.1 A k

/-- The index of the pair that coalesces in population `A` when it holds `k + 2` lineages. -/
def pair (ω : MSCSources X) (A : Finset X) (k : Fin (Fintype.card X)) :
    Fin (((k : ℕ) + 2).choose 2) := ω.2 A k

/-- The waiting time of population `A` while `n` lineages are in it (`0` when `n < 2`). -/
def wait (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then ω.clock A ⟨n - 2, h.2⟩ else 0

/-- The index, in `lineagePairs n`, of the pair that coalesces in population `A` while `n`
lineages are in it. -/
def pick (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then (ω.pair A ⟨n - 2, h.2⟩ : ℕ) else 0

end MSCSources

@[fun_prop]
theorem measurable_mscClock (A : Finset X) (k : Fin (Fintype.card X)) :
    Measurable fun ω : MSCSources X => ω.clock A k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply A).comp measurable_fst)

@[fun_prop]
theorem measurable_mscPair (A : Finset X) (k : Fin (Fintype.card X)) :
    Measurable fun ω : MSCSources X => ω.pair A k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply A).comp measurable_snd)

/-- **Equation (10)** (`eq:10`), the waiting times: under `mscSourcesLaw`, the waiting time of a
population while `k + 2` lineages are in it is exponential with rate `C(k + 2, 2)`. -/
theorem mscSourcesLaw_clock (A : Finset X) (k : Fin (Fintype.card X)) :
    (mscSourcesLaw X).map (fun ω => ω.clock A k) =
      expMeasure (coalescenceRate ((k : ℕ) + 2)) := by
  have h : (fun ω : MSCSources X => ω.clock A k) =
      (fun x : Fin (Fintype.card X) → ℝ => x k) ∘
        (fun y : Finset X → Fin (Fintype.card X) → ℝ => y A) ∘ Prod.fst := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) measurable_fst, mscSourcesLaw, Measure.map_fst_prod,
    measure_univ, one_smul, mscClocksLaw, (measurePreserving_eval _ A).map_eq,
    (measurePreserving_eval _ k).map_eq]

/-- **Equation (10)** (`eq:10`), the coalescing pair: under `mscSourcesLaw`, the pair that
coalesces in a population holding `k + 2` lineages is uniform among the `C(k + 2, 2)` pairs. -/
theorem mscSourcesLaw_pair (A : Finset X) (k : Fin (Fintype.card X)) :
    (mscSourcesLaw X).map (fun ω => ω.pair A k) =
      uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))) := by
  have h : (fun ω : MSCSources X => ω.pair A k) =
      (fun x : (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2) => x k) ∘
        (fun y : Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2) => y A) ∘
          Prod.snd := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) measurable_snd, mscSourcesLaw, Measure.map_snd_prod,
    measure_univ, one_smul, mscPairsLaw, (measurePreserving_eval _ A).map_eq,
    (measurePreserving_eval _ k).map_eq]

/-- **Equation (10)** (`eq:10`), independence of the waiting times: the waiting times of all the
populations and numbers of lineages are independent. -/
theorem iIndepFun_mscClocks :
    iIndepFun (fun (Ak : Finset X × Fin (Fintype.card X)) (ω : MSCSources X) =>
      ω.clock Ak.1 Ak.2) (mscSourcesLaw X) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => by fun_prop)]
  simp only [mscSourcesLaw_clock]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.2 fun Ak => measurable_mscClock Ak.1 Ak.2)
    (MeasurableSet.univ_pi hs)]
  have hpre : ((fun ω : MSCSources X => fun Ak : Finset X × Fin (Fintype.card X) =>
      ω.clock Ak.1 Ak.2) ⁻¹' Set.univ.pi s) =
      (Set.univ.pi fun A => Set.univ.pi fun k => s (A, k)) ×ˢ Set.univ := by
    ext ω
    simp [MSCSources.clock, Prod.forall]
  rw [hpre, mscSourcesLaw, Measure.prod_prod, measure_univ, mul_one, mscClocksLaw,
    Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- **Equation (10)** (`eq:10`), independence of the choices of pairs: the coalescing pairs of all
the populations and numbers of lineages are independent. -/
theorem iIndepFun_mscPairs :
    iIndepFun (β := fun Ak : Finset X × Fin (Fintype.card X) => Fin (((Ak.2 : ℕ) + 2).choose 2))
      (fun Ak (ω : MSCSources X) => ω.pair Ak.1 Ak.2) (mscSourcesLaw X) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => by fun_prop)]
  simp only [mscSourcesLaw_pair]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.2 fun Ak => measurable_mscPair Ak.1 Ak.2)
    (MeasurableSet.univ_pi hs)]
  have hpre : ((fun ω : MSCSources X => fun Ak : Finset X × Fin (Fintype.card X) =>
      ω.pair Ak.1 Ak.2) ⁻¹' Set.univ.pi s) =
      Set.univ ×ˢ (Set.univ.pi fun A => Set.univ.pi fun k => s (A, k)) := by
    ext ω
    simp [MSCSources.pair, Prod.forall]
  rw [hpre, mscSourcesLaw, Measure.prod_prod, measure_univ, one_mul, mscPairsLaw,
    Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- **Equation (10)** (`eq:10`), independence of the waiting times and the pairs: the waiting
times are independent of the choices of the coalescing pairs. -/
theorem indepFun_mscClocks_mscPairs :
    IndepFun (fun ω : MSCSources X => ω.1) (fun ω : MSCSources X => ω.2) (mscSourcesLaw X) :=
  indepFun_prod measurable_id measurable_id

/-- The waiting times are nonnegative almost surely. -/
theorem ae_mscClock_nonneg : ∀ᵐ ω ∂(mscSourcesLaw X), ∀ A k, 0 ≤ ω.clock A k := by
  refine ae_all_iff.2 fun A => ae_all_iff.2 fun k => ?_
  have h := ae_nonneg_expMeasure (coalescenceRate ((k : ℕ) + 2))
  rw [← mscSourcesLaw_clock A k] at h
  exact ae_of_ae_map (measurable_mscClock A k).aemeasurable h

/-- The waiting times read by the construction are nonnegative almost surely. -/
theorem ae_mscWait_nonneg : ∀ᵐ ω ∂(mscSourcesLaw X), ∀ A n, 0 ≤ ω.wait A n := by
  filter_upwards [ae_mscClock_nonneg] with ω hω A n
  unfold MSCSources.wait
  split_ifs
  · exact hω _ _
  · exact le_rfl

end Wastral
