import WXZ.PotentialPicard
import WXZ.WickExponentialExpansion
import WXZ.DivergenceTensorTest
import WXZ.SchwartzPotentialPhase

/-! Pairing the physical Wiener–Itô series against a Wick exponential. The
Fourier character separates in every coordinate, so each spectral contraction
becomes a spatial Picard coefficient. -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

private theorem spatialPhase_eq_prod {n : ℕ} (ξ y : Fin n → ℝ) :
    spatialPhase ξ y = ∏ j, angularPhase (ξ j) (y j) := by
  simp only [spatialPhase, angularPhase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

/-- An integrable one-dimensional spectrum acting on an n-dimensional Fourier
transform gives the spatial integral of the product of its characters. -/
theorem integral_prod_spatialFourier {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {F : ℝ → ℂ} (hF : Integrable F μ) {V : ℝ → ℝ}
    (hV : ∀ y, (∫ ξ, F ξ * angularPhase ξ y ∂μ) = (V y : ℂ))
    {K : (Fin n → ℝ) → ℝ} (hK : Integrable K) :
    (∫ ξ : Fin n → ℝ, (∏ j, F (ξ j)) * spatialFourier K ξ ∂Measure.pi (fun _ => μ)) =
      ((∫ y, K y * ∏ j, V (y j)) : ℝ) := by
  let E (ξ : Fin n → ℝ) := ∏ j, F (ξ j)
  let J (ξ y : Fin n → ℝ) := E ξ * (spatialPhase ξ y * (K y : ℂ))
  have hE : Integrable E (Measure.pi fun _ : Fin n => μ) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) => F) (fun _ => hF)
  have hJ : Integrable (Function.uncurry J) ((Measure.pi fun _ : Fin n => μ).prod volume) := by
    have hmul := hE.mul_prod (hK.ofReal (𝕜 := ℂ))
    have hphase : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => spatialPhase p.1 p.2) := by
      unfold spatialPhase
      fun_prop
    apply (hmul.bdd_mul (c := 1) hphase.aestronglyMeasurable
      (.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)).congr
    filter_upwards with p
    change spatialPhase p.1 p.2 * (E p.1 * (K p.2 : ℂ)) = E p.1 * (spatialPhase p.1 p.2 * _)
    ring
  calc
    _ = ∫ ξ, ∫ y, J ξ y ∂volume ∂Measure.pi (fun _ : Fin n => μ) := by
      simp only [J, E, integral_const_mul, spatialFourier]
    _ = ∫ y, ∫ ξ, J ξ y ∂Measure.pi (fun _ : Fin n => μ) ∂volume := integral_integral_swap hJ
    _ = ∫ y, ((K y * ∏ j, V (y j) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with y
      have hj (ξ : Fin n → ℝ) : J ξ y = (∏ j, (F (ξ j) * angularPhase (ξ j) (y j))) * (K y : ℂ) := by
        simp only [J, E, spatialPhase_eq_prod, Finset.prod_mul_distrib, mul_assoc]
      simp only [hj, integral_mul_const, integral_fintype_prod_eq_prod
        (fun j (z : ℝ) => F z * angularPhase z (y j)), hV, Complex.ofReal_mul, Complex.ofReal_prod]
      exact mul_comm _ _
    _ = _ := integral_complex_ofReal

/-- A pure tensor tests the ordered physical kernel even after full
symmetrization. The sole Fourier input is the one-variable character identity. -/
theorem spectralDiagonalTensor_inner_physical_of_phase {H t : ℝ}
    (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) (ht : 0 ≤ t)
    (h : spectralSpace H) (hi : Integrable h.val (spectralMeasure H))
    {V : ℝ → ℝ} (hv : ∀ y, (∫ ξ, starRingEnd ℂ (h.val ξ) * angularPhase ξ y ∂spectralMeasure H) =
      (V y : ℂ)) (n : ℕ) (x : ℝ) :
    inner ℝ (spectralDiagonalTensor n h) (physicalSymmetricTensor hlo hhi ht n x) =
      potentialPicardTerm V n t x := by
  change inner ℝ (spectralDiagonalTensor n h).val (physicalSymmetricFourierLp hlo hhi ht n x) = _
  rw [physicalSymmetricFourierLp_eq_symmetrizeKernel, diagonal_inner_symmetrizeKernel]
  let D := (spectralDiagonalTensor n h).val
  let K := physicalOrderedFourierLp hlo hhi ht n x
  have he : inner ℂ D K = (potentialPicardTerm V n t x : ℂ) := by
    rw [L2.inner_def]
    trans ∫ ξ : Fin n → ℝ, (∏ j, starRingEnd ℂ (h.val (ξ j))) *
      spatialFourier (physicalOrderedKernel n t x) ξ ∂Measure.pi (fun _ => spectralMeasure H)
    · apply integral_congr_ae
      filter_upwards [spectralPureTensor_ae (fun _ : Fin n => h),
        physicalOrderedFourierLp_ae hlo hhi ht n x] with ξ hd hk
      change inner ℂ ((spectralPureTensor _) ξ) (physicalOrderedFourierLp _ _ _ _ _ ξ) = _
      rw [hd, hk, RCLike.inner_apply, map_prod, mul_comm]
    · have hconj : Integrable (fun ξ => starRingEnd ℂ (h.val ξ)) (spectralMeasure H) :=
        hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
          (.of_forall fun ξ => (Complex.norm_conj _).le)
      exact integral_prod_spatialFourier hconj hv (physicalOrderedKernel_integrable n ht x)
  change inner ℝ D K = _
  have hre : inner ℝ D K = (inner ℂ D K).re := by
    rw [L2.inner_def, L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) D K)
  rw [hre, he, Complex.ofReal_re]


/-- The S-transform of the physical solution equals the deterministic wave
Picard series whenever the noise direction has an integrable spectrum whose
character integral is the prescribed potential. -/
theorem expectation_wickExponential_eq_potentialPicard_of_phase
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}
    (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (h : spectralSpace H) (hi : Integrable h.val (spectralMeasure H))
    {V : ℝ → ℝ} (hv : ∀ y, (∫ ξ, starRingEnd ℂ (h.val ξ) * angularPhase ξ y ∂spectralMeasure H) =
      (V y : ℂ)) (t : ℝ≥0) (x : ℝ) :
    (∫ ω, (physicalCandidateField W hlo hhi).sample t x ω * wickExponential W h ω ∂P) =
      potentialPicard V t x := by
  have hs := physicalCandidateField_wickExponential_hasSum W hlo hhi h t x
  exact (hs.congr_fun (fun n =>
    (spectralDiagonalTensor_inner_physical_of_phase hlo hhi t.2 h hi hv n x).symm)).tsum_eq.symm


/-- For every admissible real Schwartz potential, the n-th coefficient of
the Wick pairing equals its physical Picard coefficient, with no additional
factorial or Fourier constant. -/
theorem SchwartzPotentialRep.inner_diagonal_eq_potentialPicardTerm {H t : ℝ}
    (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) {V : SchwartzMap ℝ ℝ}
    {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    inner ℝ (spectralDiagonalTensor n (dualSpectralToNoise H v))
      (physicalSymmetricTensor hlo hhi ht n x) = potentialPicardTerm V n t x :=
  spectralDiagonalTensor_inner_physical_of_phase hlo hhi ht _ hv.integrable_noiseFourier
    hv.integral_noiseFourier_phase n x

/-- The manuscript’s S-transform identity (`S_trans`) at every nonnegative time and every spatial point, for the
actual stochastic solution and the admissible Schwartz potential. -/
theorem SchwartzPotentialRep.expectation_wickExponential_eq_potentialPicard
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}
    (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v)
    (t : ℝ≥0) (x : ℝ) :
    (∫ ω, (physicalCandidateField W hlo hhi).sample t x ω *
      wickExponential W (dualSpectralToNoise H v) ω ∂P) = potentialPicard V t x :=
  expectation_wickExponential_eq_potentialPicard_of_phase W hlo hhi _
    hv.integrable_noiseFourier hv.integral_noiseFourier_phase t x

end WXZ
