import WXZ.ChaosDivergenceCriterion
import WXZ.PhysicalVectorChaos
import WXZ.PhysicalConvolutionKernels
import WXZ.PositiveSolvability

/-! Divergence of the actual vector chaos series and its connection to the physical mild equation. -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

theorem physicalVectorChaosCandidate_divergence (δ : GaussianDivergence W) (t : ℝ≥0) (x : ℝ) :
    let v := physicalVectorChaosCandidate W hlo hhi t x
    ∃ hv : v.val ∈ δ.operator.domain, δ.operator ⟨v.val,hv⟩ =
      physicalChaosCandidate W hlo hhi t x - unitField P := by
  intro v
  let u := physicalChaosCandidate W hlo hhi t x
  have h1 : unitField P ∈ NoiseL2 W := by
    refine ⟨fun _ => 1, stronglyMeasurable_const, ?_⟩
    exact (memLp_const (p := 2) (μ := P) (1 : ℝ)).coeFn_toLp
  let z : NoiseL2 W := ⟨u-unitField P, (NoiseL2 W).sub_mem (physicalChaosCandidate_mem_noiseL2 W hlo hhi t x) h1⟩
  apply (δ.graph_iff_chaosSeries W hhi v z).mpr
  have hs := (physicalChaosTerm_hasSum W hlo hhi t x).sub (hasSum_ite_eq 0 (unitField P))
  apply hs.congr_fun
  intro k
  cases k with
  | zero => simp [divergenceCoefficient, physicalChaosTerm_zero_order]
  | succ n =>
    simp [divergenceCoefficient, v, physicalVectorChaosCandidate_coefficient,
      symmetrize_physicalPartialCoefficient, physicalChaosTerm]

/-- All analytic conditions and the divergence-domain identity have been discharged.
It suffices to identify this vector series as the physical space-time convolution. -/
theorem physicalCandidateField_solution_of_convolution_rep
    (hrep : ∀ t x : ℝ, 0 < t →
      RepresentsConvolution (physicalConvolution (physicalCandidateField W hlo hhi) t x)
        (physicalVectorChaosCandidate W hlo hhi t.toNNReal x).val) :
    IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi) := by
  apply physicalCandidateField_solution_of_mild
  intro t x ht
  obtain ⟨hv, he⟩ := physicalVectorChaosCandidate_divergence W hlo hhi W.divergence t.toNNReal x
  exact ⟨⟨_,hv⟩, hrep t x ht, by rw [physicalCandidateField_value, he]; abel⟩

/-- It suffices to identify the spectral vector series with the pathwise spatial
Fourier transform of the already integrable physical convolution. -/
theorem physicalCandidateField_solution_of_convolution_fourier
    (hfourier : ∀ t x : ℝ, 0 < t → ∀ᵐ ω ∂P, ∀ᵐ ξ ∂spectralMeasure H,
      (((physicalVectorChaosCandidate W hlo hhi t.toNNReal x).val ω : Lp ℂ 2 (spectralMeasure H)) ξ) =
        fourierPositive (fun y => (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) ξ) :
    IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi) := by
  apply physicalCandidateField_solution_of_convolution_rep
  intro t x ht
  obtain ⟨hm, hr, _, hi⟩ := physicalCandidateField_convolution_rep W hlo hhi t x
  exact ⟨_,hm,hr,hi.and (hfourier t x ht)⟩

end WXZ
