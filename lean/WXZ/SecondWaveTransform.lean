import WXZ.SecondChaos
import WXZ.WaveFourier
import WXZ.SpectralPairing

noncomputable section
open MeasureTheory
namespace WXZ
def angularPhase (a x : ℝ) : ℂ := Complex.exp ((a*x : ℝ)*Complex.I)

private theorem phase_add (a b x : ℝ) :
    angularPhase a x * angularPhase b x = angularPhase (a+b) x := by
  unfold angularPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shifted_wave_transform {r : ℝ} (hr : 0 ≤ r) (y a : ℝ) :
    (∫ z, angularPhase a z * (waveKernel r (y-z) : ℂ)) =
      angularPhase a y * ((r * Real.sinc (r*a) : ℝ) : ℂ) := by
  have hneg := fourierPositive_waveKernel hr (-a)
  rw [mul_neg, Real.sinc_neg] at hneg
  rw [← hneg]
  unfold fourierPositive
  rw [← integral_const_mul]
  rw [← integral_sub_left_eq_self (fun z => angularPhase a z * (waveKernel r (y-z) : ℂ)) volume y]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sub_sub_cancel, angularPhase, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The triangular kernel in the first chaos test has the time-integrated
shifted wave multiplier. -/
theorem triangle_transform {t : ℝ} (ht : 0 ≤ t) (y a : ℝ) :
    fourierPositive (fun z => ((max (t - |y-z|) 0 / 2 : ℝ) : ℂ)) a =
      angularPhase a y * ∫ r in 0..t, ((r * Real.sinc (r*a) : ℝ) : ℂ) := by
  let μ := volume.restrict (Set.Ioc 0 t)
  let F := fun (s z : ℝ) => angularPhase a z * (waveKernel (t-s) (y-z) : ℂ)
  have bound (s z : ℝ) : ‖F s z‖ = waveKernel (t-s) (y-z) := by
    simp only [F, angularPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_of_nonneg
    exact Set.indicator_nonneg (fun _ _ => by norm_num) _
  have meas : Measurable (Function.uncurry F) := by
    have hs : Measurable (fun p : ℝ × ℝ => t-p.1) := by fun_prop
    have hz : Measurable (fun p : ℝ × ℝ => y-p.2) := by fun_prop
    have hm : MeasurableSet {p : ℝ × ℝ | -(t-p.1) < y-p.2 ∧ y-p.2 < t-p.1} :=
      (measurableSet_lt hs.neg hz).inter (measurableSet_lt hz hs)
    have hw : Measurable (fun p : ℝ × ℝ => waveKernel (t-p.1) (y-p.2)) :=
      measurable_const.indicator hm
    exact (show Measurable (fun p : ℝ × ℝ => angularPhase a p.2) by unfold angularPhase; fun_prop).mul
      (Complex.continuous_ofReal.measurable.comp hw)
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff meas.aestronglyMeasurable).2
    constructor
    · exact .of_forall fun s => ((waveKernel_integrable (t-s)).comp_sub_left y).mono'
        (meas.of_uncurry_left.aestronglyMeasurable) (.of_forall fun z => (bound s z).le)
    · have he (s : ℝ) : (∫ z, ‖F s z‖) = (volume.real (Set.Ioo (-(t-s)) (t-s))) * (1/2) := by
        simp_rw [bound]
        rw [integral_sub_left_eq_self (waveKernel (t-s)) volume y]
        simp [waveKernel, integral_indicator measurableSet_Ioo]
      change Integrable (fun s => ∫ z, ‖F s z‖) μ
      simp_rw [he]
      apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal']
      fun_prop
  unfold fourierPositive
  calc
    _ = ∫ z, ∫ s, F s z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← integrated_waveKernel, ← integral_complex_ofReal, ← integral_const_mul]
      rfl
    _ = ∫ s, ∫ z, F s z ∂volume ∂μ := (integral_integral_swap hF).symm
    _ = ∫ s in 0..t, angularPhase a y * (((t-s) * Real.sinc ((t-s)*a) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le ht]
      apply setIntegral_congr_fun measurableSet_Ioc
      exact fun s hs => shifted_wave_transform (sub_nonneg.mpr hs.2) y a
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun r : ℝ => ((r * Real.sinc (r*a) : ℝ) : ℂ)) t]
      simp

theorem IsSkorokhodSolutionOn.first_spectral_multiplier
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
    {T : ENNReal} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (h : spectralSpace H) :
    inner ℝ (W.isometry h) (u.value t x) =
      ∫ ξ, inner ℝ (h.val ξ) (angularPhase ξ x *
        ∫ r in 0..t, ((r * Real.sinc (r*ξ) : ℝ) : ℂ)) ∂spectralMeasure H := by
  rw [hu.first_spectral_triangle ht hT]
  simp_rw [triangle_transform ht.le]

/-- Ordered physical wave factors tested at two angular frequencies at x=0,
with the inner time variable expressed as the first wave duration. -/
def physicalSecondTransform (t a b : ℝ) : ℂ :=
  ∫ s in 0..t, ∫ r in 0..s, ∫ y, angularPhase b y * (waveKernel (t-s) (0-y) : ℂ) *
    ∫ z, angularPhase a z * (waveKernel r (y-z) : ℂ)

theorem physicalSecondTransform_eq {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    physicalSecondTransform t a b = (SecondChaos.orderedKernel t a (a+b) : ℂ) := by
  unfold physicalSecondTransform SecondChaos.orderedKernel
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  dsimp only
  push_cast
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hs.1] at hr
  dsimp only
  simp_rw [shifted_wave_transform hr.1]
  have he (y : ℝ) : angularPhase b y * (waveKernel (t-s) (0-y) : ℂ) *
      (angularPhase a y * ((r * Real.sinc (r*a) : ℝ) : ℂ)) =
      (angularPhase (a+b) y * (waveKernel (t-s) (0-y) : ℂ)) *
        ((r * Real.sinc (r*a) : ℝ) : ℂ) := by rw [← phase_add]; ring
  simp_rw [he]
  rw [integral_mul_const, shifted_wave_transform (sub_nonneg.mpr hs.2)]
  simp [angularPhase]

/-- The averaged physical Fourier transform is the very coefficient whose
spectral energy diverges, retaining the normalization at both zero frequencies. -/
theorem physicalSecondTransform_symm {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    (physicalSecondTransform t a b + physicalSecondTransform t b a)/2 =
      (SecondChaos.symmetricCoefficient t a b : ℂ) := by
  rw [physicalSecondTransform_eq ht, physicalSecondTransform_eq ht]
  simp [SecondChaos.symmetricCoefficient, add_comm b a]

end WXZ
