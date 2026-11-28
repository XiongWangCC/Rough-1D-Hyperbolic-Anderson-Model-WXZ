import WXZ.SolutionTests

/-! Time integration and deterministic means in the first two Gaussian tests. -/

open MeasureTheory Set
open scoped ENNReal

namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
  {T : ℝ≥0∞} {u : SquareIntegrableField P}

/-- Time integration commutes with every fixed L² test, including Gaussian coordinates. -/
theorem IsSkorokhodSolutionOn.test_time_convolution
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x y : ℝ) (Z : Lp ℝ 2 P) :
    inner ℝ Z (physicalConvolution u t x y) =
      ∫ s in Ioc 0 t, waveKernel (t-s) (x-y) * inner ℝ Z (u.value s y) := by
  rw [physicalConvolution, ← integral_inner (𝕜 := ℝ) (hu.time_integrable t x y ht hT)]
  simp only [real_inner_smul_right]

/-- The mean of the represented physical convolution has a deterministic wave-kernel formula. -/
theorem IsSkorokhodSolutionOn.mean_time_convolution
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x y : ℝ) :
    inner ℝ (unitField P) (physicalConvolution u t x y) =
      ∫ s in Ioc 0 t, waveKernel (t-s) (x-y) := by
  rw [hu.test_time_convolution ht hT]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hm := hu.expectation_eq_one (x := y) hs.1 ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hT)
  have hv : inner ℝ (unitField P) (u.value s y) = 1 := by
    rw [L2.inner_def, ← hm]
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp,
      (u.memLp s y).coeFn_toLp] with ω h₁ h₂
    change (unitField P) ω = 1 at h₁
    change (u.value s y) ω = _ at h₂
    simp [h₁, h₂]
  exact (congrArg (waveKernel (t-s) (x-y) * ·) hv).trans (mul_one _)

/-- The solution's first Gaussian coefficient is the pairing against the
Bochner mean of the spectral convolution representative. -/
theorem IsSkorokhodSolutionOn.first_coefficient_mean
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) :
    ∃ v : Lp (spectralSpace H) 2 P, RepresentsConvolution (physicalConvolution u t x) v ∧
      ∀ h : spectralSpace H, (∫ ω, (u.value t x - unitField P) ω * W.sample h ω ∂P) =
        inner ℝ h (∫ ω, v ω ∂P) := by
  obtain ⟨v, hv, hd⟩ := hu.polynomial_test (x := x) ht hT
  exact ⟨v, hv, fun h => (hd.first h).trans (integral_inner
    ((Lp.memLp v).integrable one_le_two) h)⟩

theorem integrated_waveKernel (t a : ℝ) :
    (∫ s in Ioc 0 t, waveKernel (t-s) a) = max (t - |a|) 0 / 2 := by
  have he (s : ℝ) : waveKernel (t-s) a =
      (Iio (t - |a|)).indicator (fun _ : ℝ => (1/2 : ℝ)) s := by
    have iff_mem : a ∈ Ioo (-(t-s)) (t-s) ↔ s ∈ Iio (t-|a|) := by
      change (-(t-s) < a ∧ a < t-s) ↔ s < t-|a|
      rw [← abs_lt]
      constructor <;> intro h <;> linarith
    unfold waveKernel
    by_cases hs : s ∈ Iio (t-|a|)
    · rw [indicator_of_mem (iff_mem.mpr hs), indicator_of_mem hs]
    · rw [indicator_of_notMem (hs ∘ iff_mem.mp), indicator_of_notMem hs]
  simp_rw [he]
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iio]
  have heq : Ioo 0 t ∩ Iio (t-|a|) = Ioo 0 (t-|a|) := by
    ext s
    change (0 < s ∧ s < t) ∧ s < t-|a| ↔ 0 < s ∧ s < t-|a|
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.trans_le (sub_le_self _ (abs_nonneg _))⟩, h.2⟩
  rw [heq, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal', div_eq_mul_inv]

/-- Both quadratic-test contractions can be evaluated as ordinary Hilbert
pairings with Bochner moments of the same spectral representative. -/
theorem IsSkorokhodSolutionOn.second_coefficient_means
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) :
    ∃ v : Lp (spectralSpace H) 2 P, RepresentsConvolution (physicalConvolution u t x) v ∧
      ∀ h k : spectralSpace H,
        (∫ ω, (u.value t x - unitField P) ω *
          (W.sample h ω * W.sample k ω - inner ℝ h k) ∂P) =
        inner ℝ h (∫ ω, W.sample k ω • v ω ∂P) +
        inner ℝ k (∫ ω, W.sample h ω • v ω ∂P) := by
  obtain ⟨v, hv, hd⟩ := hu.secondWick_test (x := x) ht hT
  refine ⟨v, hv, fun h k => ?_⟩
  have hi (j : spectralSpace H) : Integrable (fun ω => W.sample j ω • v ω) P := by
    have hj := (Lp.memLp (W.isometry j)).ae_eq (W.realizes j).symm
    exact memLp_one_iff_integrable.mp (hj.smul (Lp.memLp v))
  rw [hd, ← integral_inner (𝕜 := ℝ) (hi k), ← integral_inner (𝕜 := ℝ) (hi h),
    ← integral_add ((hi k).const_inner h) ((hi h).const_inner k)]
  apply integral_congr_ae
  filter_upwards with ω
  exact congrArg₂ (· + ·) (real_inner_smul_right _ _ _).symm (real_inner_smul_right _ _ _).symm

end WXZ
