import WXZ.PhysicalCandidateField
import WXZ.PhysicalInitialVelocity
import WXZ.WickDirectionalDuality
import WXZ.SecondSpectralIdentification
import WXZ.Manuscript

/-! Assembly of the positive branch and the threshold theorem for the prescribed noise. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

theorem physicalCandidateField_solution_of_mild
    (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    let u := physicalCandidateField W hlo hhi
    (∀ t x : ℝ, 0 < t → ∃ v : W.divergence.operator.domain,
      RepresentsConvolution (physicalConvolution u t x) v.val ∧ u.value t x = unitField P + W.divergence.operator v) →
    IsSkorokhodSolutionOn ⊤ W W.divergence u := by
  intro u hmild
  refine ⟨by simp, physicalCandidateField_joint W hlo hhi,
    fun t x _ _ => physicalCandidateField_noise_measurable W hlo hhi t x, ?_, ?_, ?_,
    fun φ t _ _ => physicalCandidateField_test_integrable W hlo hhi φ t,
    physicalCandidateField_initial_velocity W hlo hhi,
    fun t x y _ _ => physicalCandidateField_time_integrable W hlo hhi t x y, fun t x ht _ => hmild t x ht⟩
  · intro S R _ _ _
    obtain ⟨C, _, hb⟩ := physicalCandidateField_strip_bound W hlo hhi S
    exact ⟨C, fun t ht x _ => hb t ht.2 x⟩
  · intro x
    simpa only [u, physicalCandidateField_value, Real.toNNReal_zero] using physicalChaosCandidate_initial W hlo hhi x
  · intro x
    simpa only [u, physicalCandidateField_value] using physicalChaosCandidate_initial_limit W hlo hhi x

/-- For the maximal divergence of the prescribed noise, global existence
in the positive parameter range is the remaining input to Theorem 1.1. -/
theorem optimalSolvability_of_global_existence
    (hex : -(1/4 : ℝ) < H → H < 1/2 → ∃ u : SquareIntegrableField P,
      IsSkorokhodSolutionOn ⊤ W W.divergence u) : OptimalSolvability W := by
  intro hhi
  refine ⟨W.divergence, ?_, ?_⟩
  · intro hlo
    obtain ⟨u, hu⟩ := hex hlo hhi
    exact ⟨u, hu, fun _ hv => hu.equalOnHorizon hv⟩
  · intro hlo T hT u
    exact no_local_solution_of_le_neg_quarter hlo hT

end WXZ
