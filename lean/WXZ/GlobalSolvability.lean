import WXZ.PhysicalChaosDivergence
import WXZ.PhysicalConvolutionContraction
import WXZ.ConvolutionFourierUniqueness
import WXZ.WeightedSpectralMarginal

/-! Identification of the physical convolution and the optimal solvability
threshold on the prescribed Gaussian field. -/

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}
    (W : SpatialGaussianField H P)

/-- For each space-time point the vector chaos series represents the spatial
Fourier transform of the same physical convolution, samplewise almost everywhere. -/
theorem physicalCandidateField_convolution_fourier_of_spectral_bound {cap : ℝ} [Fact (cap ≤ 1)] (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (t : ℝ≥0) (x : ℝ) : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂spectralMeasure H,
      ((physicalVectorChaosCandidate W hlo hhi t x).val ω).val ξ =
        fourierPositive (fun y => (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) ξ := by
  let V := physicalVectorChaosCandidate W hlo hhi t x
  let A (p : Ω × ℝ) := fourierPositive (fun y =>
    (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x p.1 y : ℂ)) p.2
  obtain ⟨B, hm, hn, hr, hb⟩ := exists_observable_spectral_joint_rep W V.val V.property
  have hpair (h : spectralSpace H) (n : ℕ) : ∀ᵐ ξ ∂spectralMeasure H,
      (∫ ω, wickPower W h n ω • A (ω,ξ) ∂P) = ∫ ω, wickPower W h n ω • B (ω,ξ) ∂P := by
    filter_upwards [physicalCandidateField_wick_fourier_eq_vectorMoment W hlo hhi t x h n,
      wick_marginal_ae W h n V.val B hb hr] with ξ ht hB
    refine Eq.trans ?_ (ht.trans hB.symm)
    apply integral_congr_ae
    filter_upwards [wickPowerLp_ae W h n] with ω hω
    rw [hω, Complex.real_smul]
  have he := joint_spectral_wick_unique W (measurable_physicalConvolutionFourier W hlo hhi t x) hm
    (.of_forall fun ξ => ⟨physicalConvolutionFourier_memLp W hlo hhi t x ξ,
      physicalConvolutionFourier_noiseObservable W hlo hhi t x ξ⟩) hb hn hpair
  filter_upwards [he,hr] with ω hω hv
  filter_upwards [hω, hv] with ξ hξ hvξ
  exact hvξ.symm.trans hξ.symm

theorem physicalCandidateField_convolution_fourier (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (t : ℝ≥0) (x : ℝ) : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂spectralMeasure H,
      ((physicalVectorChaosCandidate W hlo hhi t x).val ω).val ξ =
        fourierPositive (fun y => (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) ξ :=
  physicalCandidateField_convolution_fourier_of_spectral_bound W hlo hhi t x

/-- The physical chaos field solves the global Skorokhod mild equation on W. -/
theorem physicalCandidateField_global_solution_of_spectral_bound {cap : ℝ} [Fact (cap ≤ 1)] (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi) := by
  apply physicalCandidateField_solution_of_convolution_fourier
  intro t x ht
  simpa only [Real.coe_toNNReal t ht.le] using
    physicalCandidateField_convolution_fourier_of_spectral_bound W hlo hhi t.toNNReal x

theorem physicalCandidateField_global_solution (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) :
    IsSkorokhodSolutionOn ⊤ W W.divergence (physicalCandidateField W hlo hhi) :=
  physicalCandidateField_global_solution_of_spectral_bound W hlo hhi

/-- On the prescribed noise and every positive horizon, including infinity,
existence and pointwise L² uniqueness have the same sharp threshold for all H < 1. -/
theorem uniqueSolutionOn_iff_lt_one (hu : H < 1) {T : ℝ≥0∞} (hT : 0 < T) :
    (∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn T W W.divergence u ∧
      ∀ {δ : GaussianDivergence W} {v : SquareIntegrableField P},
        IsSkorokhodSolutionOn T W δ v → EqualOnHorizon T u v) ↔ -(1/4:ℝ) < H := by
  constructor
  · rintro ⟨u,hs,_⟩
    by_contra! h
    exact no_local_solution_of_le_neg_quarter h hT hs
  · intro hl
    have hs := (physicalCandidateField_global_solution_of_spectral_bound W hl hu).restrictHorizon hT le_top
    exact ⟨_,hs,fun hv => hs.equalOnHorizon hv⟩

/-- Theorem 1.1: global existence and pointwise L² uniqueness above the
threshold, and nonexistence on every positive horizon at or below it. -/
theorem optimalSolvability : OptimalSolvability W :=
  optimalSolvability_of_global_existence W
    (fun hlo hhi => ⟨_, physicalCandidateField_global_solution W hlo hhi⟩)

end WXZ
