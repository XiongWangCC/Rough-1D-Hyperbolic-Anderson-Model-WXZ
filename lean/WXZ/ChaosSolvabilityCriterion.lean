import WXZ.PhysicalSecondEnergyCriterion
import WXZ.GlobalSolvability

/-! The positive-order chaos criterion of Proposition 1.4 uses extended spectral
energies, so it also detects kernels that are not square integrable. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

namespace WXZ

/-- The paper's condition (cond_w), indexed from one and allowing infinite kernel energies. -/
def PhysicalChaosCondition (H : ℝ) (T : ℝ≥0∞) : Prop :=
  ∀ (t : ℝ≥0) (x : ℝ), (t : ℝ≥0∞) < T →
    (∑' n : ℕ, ((n+1).factorial : ℝ≥0∞) * physicalSymmetricEnergy H (n+1) t x) < ∞

theorem PhysicalChaosCondition.above_threshold {H : ℝ} {T : ℝ≥0∞} (h : PhysicalChaosCondition H T)
    (hT : 0 < T) : -(1/4 : ℝ) < H := by
  by_contra! hH
  obtain ⟨s, hs, hst⟩ := exists_between hT
  have hsfin := ne_top_of_lt hst
  let t := s.toNNReal
  have ht : (t : ℝ≥0∞) < T := by simpa only [t, ENNReal.coe_toNNReal hsfin] using hst
  have hp : 0 < (t : ℝ) := ENNReal.toReal_pos hs.ne' hsfin
  have hb := (ENNReal.le_tsum (f := fun n : ℕ =>
    ((n+1).factorial : ℝ≥0∞) * physicalSymmetricEnergy H (n+1) t 0) 1).trans_lt (h t 0 ht)
  rw [physicalSymmetricEnergy_two_eq_top hH hp] at hb
  norm_num [Nat.factorial] at hb

variable {cap : ℝ} [Fact (cap ≤ 1)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- Parseval with convergence for the actual physical tensor energies, including order zero. -/
theorem physicalChaosCandidate_energy_hasSum (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (t : ℝ≥0) (x : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ) * ‖physicalSymmetricTensor hlo hhi t.2 n x‖^2)
      (‖physicalChaosCandidate W hlo hhi t x‖^2) := by
  let U : NoiseL2 W := ⟨_, physicalChaosCandidate_mem_noiseL2 W hlo hhi t x⟩
  obtain ⟨f, hf, he⟩ := exists_spectralWienerIto_expansion W hhi U
  have h := spectralWienerIto_expansion_unique W hhi hf (physicalChaosTerm_hasSum W hlo hhi t x)
  rw [h] at he
  exact he

include W in
theorem physicalChaosCondition_of_above_threshold (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (T : ℝ≥0∞) : PhysicalChaosCondition H T := by
  intro t x _
  have hs := (physicalChaosCandidate_energy_hasSum W hlo hhi t x).summable
  have ht := (summable_nat_add_iff 1).mpr hs
  convert ht.tsum_ofReal_lt_top using 2
  funext n
  have hfin := (physicalSymmetricEnergy_bounds_lt_one hlo (hhi.trans_le Fact.out)).choose_spec.2
    (n+1) (by omega) (t : ℝ) t.2 x
  simp only [physicalSymmetricTensor_norm_sq, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact congrArg (((n+1).factorial : ℝ≥0∞) * ·) (ENNReal.ofReal_toReal hfin.1.ne).symm

/-- On every positive horizon, an existing solution forces the strict lower threshold. -/
theorem IsSkorokhodSolutionOn.above_threshold {T : ℝ≥0∞} {u : SquareIntegrableField P}
    {δ : GaussianDivergence W} (hu : IsSkorokhodSolutionOn T W δ u) : -(1/4 : ℝ) < H := by
  by_contra! h
  exact no_local_solution_of_le_neg_quarter h hu.horizon_pos hu

/-- Proposition 1.4, on any positive finite or infinite horizon. -/
theorem chaosSolvabilityCriterion_of_physicalCandidate_solution (hhi : H < 1/2)
    (hglobal : ∀ hlo : -(1/4 : ℝ) < H,
      IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi))
    {T : ℝ≥0∞} (hT : 0 < T) :
    (∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn T W W.divergence u) ↔
      PhysicalChaosCondition H T := by
  constructor
  · rintro ⟨u, hu⟩
    exact physicalChaosCondition_of_above_threshold W (hu.above_threshold W) hhi T
  · intro hc
    exact ⟨_, (hglobal (hc.above_threshold hT)).restrictHorizon hT le_top⟩

variable {T : ℝ≥0∞} {u : SquareIntegrableField P} {δ : GaussianDivergence W}

/-- The values of an arbitrary solution coincide with the physical series on its horizon. -/
theorem IsSkorokhodSolutionOn.eq_physicalChaosCandidate
    (hu : IsSkorokhodSolutionOn T W δ u) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (hglobal : IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi))
    (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T) :
    u.value t x = physicalChaosCandidate W hlo hhi t x := by
  have he := hu.equalOnHorizon (hglobal.restrictHorizon hu.horizon_pos le_top)
    (t : ℝ) x t.2 (by simpa using ht)
  simpa only [physicalCandidateField_value, Real.toNNReal_coe] using he

theorem IsSkorokhodSolutionOn.physicalChaos_hasSum
    (hu : IsSkorokhodSolutionOn T W δ u) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (hglobal : IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi))
    (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T) :
    HasSum (fun n => physicalChaosTerm W hlo hhi n t x) (u.value t x) := by
  rw [hu.eq_physicalChaosCandidate W hlo hhi hglobal t x ht]
  exact physicalChaosTerm_hasSum W hlo hhi t x

/-- Every order of any convergent Wiener–Itô expansion is the symmetrized physical kernel. -/
theorem IsSkorokhodSolutionOn.physicalChaos_coefficients
    (hu : IsSkorokhodSolutionOn T W δ u) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (hglobal : IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi))
    (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T)
    {f : (n : ℕ) → symmetricSpectralPower H n}
    (hf : HasSum (fun n => spectralWienerIto W hhi n (f n)) (u.value t x)) :
    f = fun n => physicalSymmetricTensor hlo hhi t.2 n x :=
  spectralWienerIto_expansion_unique W hhi hf (hu.physicalChaos_hasSum W hlo hhi hglobal t x ht)

/-- Positive-order expansion in L² with the constant initial term removed. -/
theorem IsSkorokhodSolutionOn.physicalChaos_positive_hasSum
    (hu : IsSkorokhodSolutionOn T W δ u) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (hglobal : IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi))
    (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T) :
    HasSum (fun n : ℕ => physicalChaosTerm W hlo hhi (n+1) t x) (u.value t x - unitField P) := by
  have h := hu.physicalChaos_hasSum W hlo hhi hglobal t x ht
  have he := h.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, physicalChaosTerm_zero_order, h.tsum_eq] at he
  rw [← he, add_sub_cancel_left]
  exact ((summable_nat_add_iff 1).mpr h.summable).hasSum

/-- Parseval for the actual sections of an arbitrary solution, with the order-zero term shown. -/
theorem IsSkorokhodSolutionOn.physicalChaos_secondMoment
    (hu : IsSkorokhodSolutionOn T W δ u) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (hglobal : IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi))
    (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T) :
    (∫ ω, |u.sample t x ω|^2 ∂P) =
      1 + ∑' n : ℕ, ((n+1).factorial : ℝ) * ‖physicalSymmetricTensor hlo hhi t.2 (n+1) x‖^2 := by
  have hs := physicalChaosCandidate_energy_hasSum W hlo hhi t x
  have hsplit := hs.summable.sum_add_tsum_nat_add 1
  have hzero : physicalSymmetricEnergy H 0 t x = 1 := by
    rw [physicalSymmetricEnergy_eq]
    simp [spectralSquareEnergy, symmetrizedSpectralKernel, orderedSpectralKernel, orderedWave]
  rw [Finset.sum_range_one, hs.tsum_eq] at hsplit
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul] at hsplit
  have hn : ‖physicalSymmetricTensor hlo hhi t.2 0 x‖^2 = 1 :=
    (physicalSymmetricTensor_norm_sq hlo hhi t.2 0 x).trans
      ((congrArg ENNReal.toReal hzero).trans ENNReal.toReal_one)
  rw [hn] at hsplit
  calc
    _ = inner ℝ (u.value t x) (u.value t x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(u.memLp t x).coeFn_toLp] with ω hω
      change (u.value t x) ω = u.sample t x ω at hω
      simp [hω, pow_two]
    _ = ‖physicalChaosCandidate W hlo hhi t x‖^2 := by
      rw [real_inner_self_eq_norm_sq, hu.eq_physicalChaosCandidate W hlo hhi hglobal t x ht]
    _ = _ := hsplit.symm

/-- All assertions of Proposition 1.4 on a fixed horizon, including uniqueness
among solutions, all-order kernel identification, and the sample second moment. -/
structure PhysicalChaosCharacterization (hhi : H < 1/2) (T : ℝ≥0∞) : Prop where
  existence_iff : (∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn T W W.divergence u) ↔
    PhysicalChaosCondition H T
  unique : ∀ {u v : SquareIntegrableField P} {δ δ' : GaussianDivergence W},
    IsSkorokhodSolutionOn T W δ u → IsSkorokhodSolutionOn T W δ' v → EqualOnHorizon T u v
  description : ∀ {u : SquareIntegrableField P} {δ : GaussianDivergence W},
    IsSkorokhodSolutionOn T W δ u → ∃ hlo : -(1/4 : ℝ) < H,
      ∀ (t : ℝ≥0) (x : ℝ), (t : ℝ≥0∞) < T →
        HasSum (fun n : ℕ => physicalChaosTerm W hlo hhi (n+1) t x) (u.value t x - unitField P) ∧
        (∀ f : (n : ℕ) → symmetricSpectralPower H n,
          HasSum (fun n => spectralWienerIto W hhi n (f n)) (u.value t x) →
          f = fun n => physicalSymmetricTensor hlo hhi t.2 n x) ∧
        (∫ ω, |u.sample t x ω|^2 ∂P) =
          1 + ∑' n : ℕ, ((n+1).factorial : ℝ) * ‖physicalSymmetricTensor hlo hhi t.2 (n+1) x‖^2

/-- It suffices to supply the global mild-solution proof for the explicit candidate. -/
theorem physicalChaosCharacterization_of_physicalCandidate_solution (hhi : H < 1/2)
    (hglobal : ∀ hlo : -(1/4 : ℝ) < H,
      IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi))
    {T : ℝ≥0∞} (hT : 0 < T) : PhysicalChaosCharacterization W hhi T := by
  refine ⟨chaosSolvabilityCriterion_of_physicalCandidate_solution W hhi hglobal hT,
    fun hu hv => hu.equalOnHorizon hv, ?_⟩
  intro u δ hu
  have hlo := hu.above_threshold W
  exact ⟨hlo, fun t x ht => ⟨hu.physicalChaos_positive_hasSum W hlo hhi (hglobal hlo) t x ht,
    fun _ hf => hu.physicalChaos_coefficients W hlo hhi (hglobal hlo) t x ht hf,
    hu.physicalChaos_secondMoment W hlo hhi (hglobal hlo) t x ht⟩⟩

/-- Existence on any positive horizon is equivalent to condition (cond_w). -/
theorem chaosSolvabilityCriterion (hhi : H < 1/2) {T : ℝ≥0∞} (hT : 0 < T) :
    (∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn T W W.divergence u) ↔
      PhysicalChaosCondition H T :=
  chaosSolvabilityCriterion_of_physicalCandidate_solution W hhi
    (fun hlo => physicalCandidateField_global_solution W hlo hhi) hT

/-- Proposition 1.4 in full, for the prescribed Gaussian noise. -/
theorem physicalChaosCharacterization (hhi : H < 1/2) {T : ℝ≥0∞} (hT : 0 < T) :
    PhysicalChaosCharacterization W hhi T :=
  physicalChaosCharacterization_of_physicalCandidate_solution W hhi
    (fun hlo => physicalCandidateField_global_solution W hlo hhi) hT

end WXZ
