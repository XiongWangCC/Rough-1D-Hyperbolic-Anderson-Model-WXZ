import WXZ.WaveFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Tactic.Linarith

/-! The data and solution predicate of WXZ, Definition 2.3. Time is
represented by a real coordinate; only `0 ≤ t` with `ofReal t < T`
enters the local solution on `[0,T)`. Values outside this interval may
be extended by zero. Uniqueness compares the L² classes at each index.

The Gaussian field is prescribed. The divergence realizes the polynomial
adjoint graph on the noise-observable subspace. WXZ.GaussianTotality
constructs this operator from the field. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal FourierTransform

namespace WXZ

/-- WXZ's positive-sign Fourier transform takes its scalar normalization
from the spectral measure. -/
def spectralDensity (H ξ : ℝ) : ℝ :=
  |ξ| ^ (1 - 2 * H) / (2 * Real.pi)

def spectralMeasure (H : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ : ℝ => ENNReal.ofReal (spectralDensity H ξ)

instance (H : ℝ) : SigmaFinite (spectralMeasure H) := by
  unfold spectralMeasure
  infer_instance

theorem spectralDensity_nonneg (H ξ : ℝ) : 0 ≤ spectralDensity H ξ :=
  div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg (by norm_num) Real.pi_pos.le)

theorem continuous_spectralDensity {H : ℝ} (hH : H < 1 / 2) :
    Continuous (spectralDensity H) :=
  ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - 2 * H)).comp continuous_abs).div_const _

theorem spectralMeasure_locallyFinite {H : ℝ} (hH : H < 1 / 2) :
    IsLocallyFiniteMeasure (spectralMeasure H) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_spectralDensity hH)

/-- The density is positive off frequency zero. Consequently weighted
Fourier representatives have precisely the same null sets as Lebesgue measure
throughout the paper's rough regime, including H≤−1/4. -/
theorem spectral_ae_eq_iff {H : ℝ} (hH : H < 1 / 2) {E : Type*} {f g : ℝ → E} :
    f =ᵐ[spectralMeasure H] g ↔ f =ᵐ[volume] g := by
  refine withDensity_ae_eq ?_ ?_
  · exact (ENNReal.continuous_ofReal.comp (continuous_spectralDensity hH)).measurable.aemeasurable
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with ξ hξ
    exact (ENNReal.ofReal_pos.mpr
      (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hξ) _) (mul_pos (by norm_num) Real.pi_pos))).ne'

/-- The spectral measure grows only polynomially for every rough H. There
is no lower cutoff in H in this construction of the test space. -/
theorem spectralMeasure_temperate {H : ℝ} (hH : H < 1 / 2) :
    (spectralMeasure H).HasTemperateGrowth := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 - 2 * H + 2)
  refine ⟨⟨n, ?_⟩⟩
  have density_meas : Measurable (fun x : ℝ => ENNReal.ofReal (spectralDensity H x)) :=
    (ENNReal.continuous_ofReal.comp (continuous_spectralDensity hH)).measurable
  rw [spectralMeasure, integrable_withDensity_iff_integrable_smul₀' (μ := volume)
    (g := fun x : ℝ => (1 + ‖x‖) ^ (-(n : ℝ))) density_meas.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul]
  have majorant : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  apply majorant.mono'
  · apply Continuous.aestronglyMeasurable
    apply (continuous_spectralDensity hH).mul
    exact (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (by
      change 1 + ‖x‖ ≠ 0
      positivity))
  filter_upwards with x
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hα : 0 ≤ 1 - 2 * H := by linarith
  have hdens : spectralDensity H x ≤ (1 + ‖x‖) ^ (1 - 2 * H) := by
    calc
      spectralDensity H x ≤ |x| ^ (1 - 2 * H) :=
        div_le_self (Real.rpow_nonneg (abs_nonneg _) _) (by linarith [Real.two_le_pi])
      _ ≤ (1 + ‖x‖) ^ (1 - 2 * H) :=
        Real.rpow_le_rpow (abs_nonneg _) (by rw [Real.norm_eq_abs]; linarith) hα
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (spectralDensity_nonneg _ _)
    (Real.rpow_nonneg hpos.le _))]
  calc
    _ ≤ (1 + ‖x‖) ^ (1 - 2 * H) * (1 + ‖x‖) ^ (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hdens (Real.rpow_nonneg hpos.le _)
    _ = (1 + ‖x‖) ^ ((1 - 2 * H) + (-(n : ℝ))) := (Real.rpow_add hpos _ _).symm
    _ ≤ (1 + ‖x‖) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)

/- The angular rescaling construction adapts the Fourier convention conversion
in RoughSheSwe/UnitaryFourier.lean, copyright (c) 2026 Rough-SHE-SWE contributors
(Apache-2.0), revision 1966ec294520a4cc9446f575107b314080e66cc5. The WXZ
formula uses a reflected frequency and no amplitude prefactor.
https://github.com/XiongWangCC/Rough-SHE-SWE-public/blob/1966ec294520a4cc9446f575107b314080e66cc5/Lean/RoughSheSwe/UnitaryFourier.lean -/
private def angularFrequencyChange : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (-2 * Real.pi) (mul_ne_zero (by norm_num) Real.pi_ne_zero))⁻¹

private theorem angularFrequencyChange_apply (ξ : ℝ) :
    angularFrequencyChange ξ = ξ / (-2 * Real.pi) := by
  simp only [angularFrequencyChange, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Positive-sign, unnormalized angular Fourier transform as an actual
Schwartz function. Mathlib's Fourier transform uses cycles, with the
opposite sign, so the argument is divided by −2π. -/
def angularSchwartz (φ : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularFrequencyChange
    (𝓕 (φ.postcompCLM Complex.ofRealCLM))

theorem angularSchwartz_apply (φ : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    angularSchwartz φ ξ = fourierPositive (fun y => (φ y : ℂ)) ξ := by
  change 𝓕 (φ.postcompCLM Complex.ofRealCLM : ℝ → ℂ) (angularFrequencyChange ξ) = _
  rw [Real.fourier_real_eq_integral_exp_smul, angularFrequencyChange_apply, fourierPositive]
  apply integral_congr_ae
  filter_upwards with y
  have hphase : -2 * Real.pi * y * (ξ / (-2 * Real.pi)) = ξ * y := by
    field_simp [Real.pi_ne_zero]
  rw [hphase, smul_eq_mul]
  rfl

theorem fourierPositive_memLp_spectral {H : ℝ} (hH : H < 1 / 2) (φ : SchwartzMap ℝ ℝ) :
    MemLp (fourierPositive (fun y => (φ y : ℂ))) 2 (spectralMeasure H) := by
  let := spectralMeasure_temperate hH
  have eqFun : fourierPositive (fun y => (φ y : ℂ)) = (angularSchwartz φ : ℝ → ℂ) :=
    funext fun ξ => (angularSchwartz_apply φ ξ).symm
  rw [eqFun]
  exact (angularSchwartz φ).memLp 2 (spectralMeasure H)

/-- Real Hilbert completion in the weighted Fourier realization.
Using a real span retains the conjugate symmetry of real test functions. -/
def spectralSpace (H : ℝ) : Submodule ℝ (Lp ℂ 2 (spectralMeasure H)) :=
  (Submodule.span ℝ {f : Lp ℂ 2 (spectralMeasure H) |
    ∃ φ : SchwartzMap ℝ ℝ, ∀ᵐ ξ ∂spectralMeasure H,
      f ξ = fourierPositive (fun y => (φ y : ℂ)) ξ}).topologicalClosure

instance (H : ℝ) : CompleteSpace (spectralSpace H) := by
  unfold spectralSpace
  infer_instance

/-- Embed a real Schwartz test once its weighted Fourier square integrability
has been shown. The constructor below supplies this integrability for H < 1/2. -/
def spectralTest {H : ℝ} (φ : SchwartzMap ℝ ℝ)
    (hφ : MemLp (fourierPositive (fun y => (φ y : ℂ))) 2 (spectralMeasure H)) :
    spectralSpace H := by
  refine ⟨hφ.toLp _, ?_⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ.coeFn_toLp⟩)

/-- Every real Schwartz test gives an element of the noise Hilbert space. -/
def testVector {H : ℝ} (hH : H < 1 / 2) (φ : SchwartzMap ℝ ℝ) : spectralSpace H :=
  spectralTest φ (fourierPositive_memLp_spectral hH φ)

/-- The spectral L² representative of a test vector agrees with the literal
Fourier integral at almost every frequency. -/
theorem testVector_ae {H : ℝ} (hH : H < 1 / 2) (φ : SchwartzMap ℝ ℝ) :
    (fun ξ => (testVector hH φ).val ξ) =ᵐ[spectralMeasure H]
      fourierPositive (fun y => (φ y : ℂ)) :=
  (fourierPositive_memLp_spectral hH φ).coeFn_toLp

/-- The Hilbert-space norm in the model is the paper's weighted spectral
norm, with exactly one factor of (2π)⁻¹. -/
theorem spectralSpace_norm_sq {H : ℝ} (hH : H < 1 / 2) (f : spectralSpace H) :
    ‖f‖ ^ 2 = ∫ ξ : ℝ, spectralDensity H ξ * ‖(f.val) ξ‖ ^ 2 := by
  change ‖f.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq f.val, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have hd : Measurable (fun ξ : ℝ => ENNReal.ofReal (spectralDensity H ξ)) :=
    (ENNReal.continuous_ofReal.comp (continuous_spectralDensity hH)).measurable
  have hi := integral_withDensity_eq_integral_toReal_smul (μ := volume) hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun ξ : ℝ => ‖f.val ξ‖ ^ 2)
  simpa only [spectralMeasure, ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul] using hi

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A chosen measurable version fixes the meaning of σ(W). Linear
isometry in L² and centering give the inner-product covariance. -/
structure SpatialGaussianField (H : ℝ) (P : Measure Ω) where
  sample : spectralSpace H → Ω → ℝ
  measurable : ∀ h, Measurable (sample h)
  isometry : spectralSpace H →ₗᵢ[ℝ] Lp ℝ 2 P
  realizes : ∀ h, sample h =ᵐ[P] (isometry h)
  centered : ∀ h, ∫ ω, sample h ω ∂P = 0
  gaussian : ProbabilityTheory.IsGaussianProcess sample P

def SpatialGaussianField.noiseSigma {H : ℝ} {P : Measure Ω}
    (W : SpatialGaussianField H P) : MeasurableSpace Ω :=
  ⨆ h : spectralSpace H, MeasurableSpace.comap (W.sample h) inferInstance

theorem SpatialGaussianField.noiseSigma_le {H : ℝ} {P : Measure Ω}
    (W : SpatialGaussianField H P) : W.noiseSigma ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun h => (W.measurable h).comap_le

/-- Recover the covariance on the completed test space from the L² isometry.
The two specified representatives agree with it almost surely. -/
theorem SpatialGaussianField.secondMoment {H : ℝ} {P : Measure Ω}
    (W : SpatialGaussianField H P) (f g : spectralSpace H) :
    (∫ ω, W.sample f ω * W.sample g ω ∂P) = inner ℝ f g := by
  rw [← W.isometry.inner_map_map f g, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.realizes f, W.realizes g] with ω hf hg
  rw [hf, hg, Real.inner_apply]

/-- The covariance on real Schwartz tests is the integral of the real
inner product of their complex Fourier transforms against the WXZ measure. -/
theorem SpatialGaussianField.test_covariance {H : ℝ} (hH : H < 1 / 2) {P : Measure Ω}
    (W : SpatialGaussianField H P) (φ ψ : SchwartzMap ℝ ℝ) :
    (∫ ω, W.sample (testVector hH φ) ω * W.sample (testVector hH ψ) ω ∂P) =
      ∫ ξ, inner ℝ (fourierPositive (fun y => (φ y : ℂ)) ξ)
        (fourierPositive (fun y => (ψ y : ℂ)) ξ) ∂spectralMeasure H := by
  rw [W.secondMoment]
  change inner ℝ (testVector hH φ).val (testVector hH ψ).val = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testVector_ae hH φ, testVector_ae hH ψ] with ξ hφ hψ
  rw [hφ, hψ]

/-- Membership in the noise-generated subspace is invariant under changes
on a null set. This also allows an ambient space carrying extra randomness. -/
def NoiseObservable {E : Type*} [TopologicalSpace E] {H : ℝ} {P : Measure Ω}
    (W : SpatialGaussianField H P) (u : Ω → E) : Prop :=
  ∃ g : Ω → E, StronglyMeasurable[W.noiseSigma] g ∧ u =ᵐ[P] g

/-- The integration-by-parts test against the monomial ∏ᵢ W(hᵢ). Its
Malliavin gradient is a sum with one factor omitted at a time. Both integrals
are required to exist. Finite linearity gives the same class of tests as
finite cylindrical polynomials. -/
def PolynomialDuality {H : ℝ} {P : Measure Ω} (W : SpatialGaussianField H P)
    (v : Lp (spectralSpace H) 2 P) (z : Lp ℝ 2 P) : Prop :=
  ∀ (n : ℕ) (h : Fin n → spectralSpace H),
    let lhs := fun ω => z ω * ∏ i, W.sample (h i) ω
    let rhs := fun ω => ∑ i, (∏ j ∈ Finset.univ.erase i, W.sample (h j) ω) *
      inner ℝ (h i) (v ω)
    Integrable lhs P ∧ Integrable rhs P ∧ (∫ ω, lhs ω ∂P) = ∫ ω, rhs ω ∂P

/-- A domain-bearing operator whose entire graph is fixed by adjoint
duality with Gaussian polynomials. WXZ.GaussianTotality proves this graph
is single valued for each prescribed field. Identifying the action on
Wiener–Itô kernels is a further theorem. -/
structure GaussianDivergence {H : ℝ} {P : Measure Ω} (W : SpatialGaussianField H P) where
  operator : Lp (spectralSpace H) 2 P →ₗ.[ℝ] Lp ℝ 2 P
  graph_iff : ∀ (v : Lp (spectralSpace H) 2 P) (z : Lp ℝ 2 P),
    (∃ hv : v ∈ operator.domain, operator ⟨v, hv⟩ = z) ↔
      NoiseObservable W v ∧ NoiseObservable W z ∧ PolynomialDuality W v z

/-- The adjoint graph pins the partial operator on its entire domain.
In particular, a later proof supplying two witnesses for the prescribed
noise obtains the same divergence in both solution definitions. -/
theorem GaussianDivergence.operator_unique {H : ℝ} {P : Measure Ω} {W : SpatialGaussianField H P}
    (a b : GaussianDivergence W) : a.operator = b.operator := by
  have transfer (d e : GaussianDivergence W) (v : Lp (spectralSpace H) 2 P)
      (h : v ∈ d.operator.domain) :
      ∃ h' : v ∈ e.operator.domain, e.operator ⟨v, h'⟩ = d.operator ⟨v, h⟩ :=
    (e.graph_iff v _).mpr ((d.graph_iff v _).mp ⟨h, rfl⟩)
  apply LinearPMap.ext
  · ext v
    exact ⟨fun h => (transfer a b v h).choose, fun h => (transfer b a v h).choose⟩
  · intro v hv _
    obtain ⟨_, heq⟩ := transfer a b v hv
    exact heq.symm

/-- A single space-time representative, together with finite second
moments for its sections. -/
structure SquareIntegrableField (P : Measure Ω) where
  sample : ℝ → ℝ → Ω → ℝ
  memLp : ∀ t x, MemLp (sample t x) 2 P

def SquareIntegrableField.value {P : Measure Ω} (u : SquareIntegrableField P)
    (t x : ℝ) : Lp ℝ 2 P :=
  (u.memLp t x).toLp (u.sample t x)

def unitField (P : Measure Ω) [IsProbabilityMeasure P] : Lp ℝ 2 P :=
  (memLp_const (p := 2) (μ := P) (1 : ℝ)).toLp (fun _ : Ω => (1 : ℝ))

/-- The integral in time leaves the spatial variable y free. -/
def physicalConvolution {P : Measure Ω} (u : SquareIntegrableField P)
    (t x y : ℝ) : Lp ℝ 2 P :=
  ∫ s in Ioc 0 t, waveKernel (t - s) (x - y) • u.value s y

/-- A joint representative of the physical family agrees a.s. at
each y and has the requested spatial Fourier transform for a.e. ω.
Integrability guards the totalized Bochner/Fourier integral. -/
def RepresentsConvolution {H : ℝ} {P : Measure Ω}
    (physical : ℝ → Lp ℝ 2 P) (v : Lp (spectralSpace H) 2 P) : Prop :=
  ∃ ψ : Ω → ℝ → ℝ, Measurable (Function.uncurry ψ) ∧
    (∀ y, (fun ω => ψ ω y) =ᵐ[P] (physical y)) ∧
    ∀ᵐ ω ∂P, Integrable (ψ ω) ∧ ∀ᵐ ξ ∂spectralMeasure H,
      ((v ω : Lp ℂ 2 (spectralMeasure H)) ξ) =
        fourierPositive (fun y => (ψ ω y : ℂ)) ξ

/-- The physical family fixes its spectral representative uniquely, even
though each spatial section and each spectral transform is specified only
almost everywhere. Joint measurability permits the exchange of null sets. -/
theorem RepresentsConvolution.unique {H : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {physical : ℝ → Lp ℝ 2 P} {v w : Lp (spectralSpace H) 2 P}
    (hv : RepresentsConvolution physical v) (hw : RepresentsConvolution physical w) :
    v = w := by
  obtain ⟨f, hf, hfs, hfv⟩ := hv
  obtain ⟨g, hg, hgs, hgw⟩ := hw
  have hfg : ∀ᵐ ω ∂P, f ω =ᵐ[volume] g ω := by
    apply (Measure.ae_ae_comm (p := fun ω y => f ω y = g ω y)
      (measurableSet_eq_fun hf hg)).mpr
    exact Filter.Eventually.of_forall fun y => (hfs y).trans (hgs y).symm
  apply Lp.ext
  filter_upwards [hfg, hfv, hgw] with ω hω hfω hgω
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hfω.2, hgω.2] with ξ hξ₁ hξ₂
  rw [hξ₁, hξ₂]
  apply integral_congr_ae
  filter_upwards [hω] with y hy
  rw [hy]

/-- Conditions of Definition 2.3 relative to the supplied divergence δ.
All integrals used in the definition have a corresponding integrability
condition. Setting T=∞ gives the global time domain. -/
structure IsSkorokhodSolutionOn {H : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℝ≥0∞) (W : SpatialGaussianField H P)
    (δ : GaussianDivergence W)
    (u : SquareIntegrableField P) : Prop where
  horizon_pos : 0 < T
  joint : Measurable (fun z : (ℝ × ℝ) × Ω => u.sample z.1.1 z.1.2 z.2)
  noise_measurable : ∀ t x, 0 ≤ t → ENNReal.ofReal t < T →
    Measurable[W.noiseSigma] (u.sample t x)
  locally_bounded : ∀ S R : ℝ, 0 ≤ S → ENNReal.ofReal S < T → 0 ≤ R →
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x ∈ Icc (-R) R, ‖u.value t x‖ ≤ C
  initial : ∀ x, u.value 0 x = unitField P
  initial_limit : ∀ x, Tendsto (fun t => u.value t x) (𝓝[>] 0) (𝓝 (unitField P))
  test_integrable : ∀ (φ : SchwartzMap ℝ ℝ) (t : ℝ), 0 < t → ENNReal.ofReal t < T →
    Integrable (fun x => φ x • (u.value t x - unitField P))
  initial_velocity : ∀ φ : SchwartzMap ℝ ℝ,
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x, φ x • (u.value t x - unitField P))
      (𝓝[>] 0) (𝓝 0)
  time_integrable : ∀ t x y : ℝ, 0 < t → ENNReal.ofReal t < T →
    IntegrableOn (fun s => waveKernel (t - s) (x - y) • u.value s y) (Ioc 0 t)
  mild : ∀ t x : ℝ, 0 < t → ENNReal.ofReal t < T →
    ∃ v : δ.operator.domain, RepresentsConvolution (physicalConvolution u t x) v.val ∧
      u.value t x = unitField P + δ.operator v

/-- Restrict a solution, including its measurability, integrability, initial
traces and mild identity, to a smaller positive time interval. -/
theorem IsSkorokhodSolutionOn.restrictHorizon {H : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S T : ℝ≥0∞} {W : SpatialGaussianField H P}
    {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) (hS : 0 < S) (hle : S ≤ T) :
    IsSkorokhodSolutionOn S W δ u where
  horizon_pos := hS
  joint := hu.joint
  noise_measurable t x ht h := hu.noise_measurable t x ht (h.trans_le hle)
  locally_bounded t R ht h hR := hu.locally_bounded t R ht (h.trans_le hle) hR
  initial := hu.initial
  initial_limit := hu.initial_limit
  test_integrable φ t ht h := hu.test_integrable φ t ht (h.trans_le hle)
  initial_velocity := hu.initial_velocity
  time_integrable t x y ht h := hu.time_integrable t x y ht (h.trans_le hle)
  mild t x ht h := hu.mild t x ht (h.trans_le hle)

/-- Every solution satisfies the Gaussian polynomial testing equations for
the physical convolution. This exposes the input to chaos identification. -/
theorem IsSkorokhodSolutionOn.polynomial_test {H : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0∞} {W : SpatialGaussianField H P}
    {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) {t x : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    ∃ v : Lp (spectralSpace H) 2 P, RepresentsConvolution (physicalConvolution u t x) v ∧
      PolynomialDuality W v (u.value t x - unitField P) := by
  obtain ⟨v, hrep, heq⟩ := hu.mild t x ht hT
  refine ⟨v.val, hrep, ((δ.graph_iff v.val _).mp ?_).2.2⟩
  refine ⟨v.property, ?_⟩
  rw [heq, add_sub_cancel_left]

/-- The uniqueness relation from the last sentence of Definition 2.3. -/
def EqualOnHorizon {P : Measure Ω} (T : ℝ≥0∞) (u v : SquareIntegrableField P) : Prop :=
  ∀ t x : ℝ, 0 ≤ t → ENNReal.ofReal t < T → u.value t x = v.value t x

end WXZ
