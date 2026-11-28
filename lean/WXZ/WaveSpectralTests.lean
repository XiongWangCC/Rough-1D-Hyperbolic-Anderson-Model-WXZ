import WXZ.SecondWaveTransform

noncomputable section
open MeasureTheory
namespace WXZ

/-- Moving a spectral superposition through a translated wave kernel adds the
outer Fourier frequency to each frequency in the superposition. -/
theorem fourier_wave_superposition {μ : Measure ℝ} [SigmaFinite μ] {A : ℝ → ℂ}
    (hA : Integrable A μ) {r : ℝ} (hr : 0 ≤ r) (x b : ℝ) :
    fourierPositive (fun y => (waveKernel r (x-y) : ℂ) *
      ∫ a, A a * angularPhase a y ∂μ) b =
      ∫ a, A a * (angularPhase (a+b) x * ((r * Real.sinc (r*(a+b)) : ℝ) : ℂ)) ∂μ := by
  let F := fun (y a : ℝ) => (angularPhase b y * (waveKernel r (x-y) : ℂ)) *
    (A a * angularPhase a y)
  have hG := (waveKernel_integrable r).comp_sub_left x
  have phase : Continuous (fun p : ℝ × ℝ => angularPhase p.2 p.1) := by
    unfold angularPhase
    fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) := by
    have hb : Continuous (fun p : ℝ × ℝ => angularPhase b p.1) := by unfold angularPhase; fun_prop
    exact (hb.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable.comp_fst)).mul
      (hA.aestronglyMeasurable.comp_snd.mul phase.aestronglyMeasurable)
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (hG.norm.mul_prod hA.norm).mono' hm
    filter_upwards with p
    change ‖F p.1 p.2‖ ≤ _
    simp only [F, angularPhase, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, mul_one, Complex.norm_real, le_refl]
  unfold fourierPositive
  calc
    _ = ∫ y, ∫ a, F y a ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← mul_assoc, ← integral_const_mul]
      rfl
    _ = ∫ a, ∫ y, F y a ∂volume ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with a
      rw [← shifted_wave_transform hr, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      have he : angularPhase (a+b) y = angularPhase a y * angularPhase b y := by
        unfold angularPhase
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      unfold F
      rw [he]
      ring

/-- The paper's real Schwartz tests give absolutely integrable spectral
amplitudes even in the regime of the second-chaos obstruction. -/
theorem angularSchwartz_integrable {H : ℝ} (hH : H < 1 / 2) (φ : SchwartzMap ℝ ℝ) :
    Integrable (angularSchwartz φ) (spectralMeasure H) := by
  let := spectralMeasure_temperate hH
  exact memLp_one_iff_integrable.mp ((angularSchwartz φ).memLp 1 _)

private theorem conj_angularPhase (a y : ℝ) :
    starRingEnd ℂ (angularPhase a y) = angularPhase (-a) y := by
  simp [angularPhase, ← Complex.exp_conj]

theorem angularSchwartz_neg (φ : SchwartzMap ℝ ℝ) (a : ℝ) :
    angularSchwartz φ (-a) = starRingEnd ℂ (angularSchwartz φ a) := by
  simp only [angularSchwartz_apply, fourierPositive, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  change angularPhase (-a) z * (φ z : ℂ) = starRingEnd ℂ (angularPhase a z * (φ z : ℂ))
  rw [map_mul, conj_angularPhase, Complex.conj_ofReal]

theorem spectral_integral_neg {H : ℝ} (hH : H < 1 / 2) (f : ℝ → ℂ) :
    (∫ a, f (-a) ∂spectralMeasure H) = ∫ a, f a ∂spectralMeasure H := by
  have hm : Measurable (fun a => ENNReal.ofReal (spectralDensity H a)) := (ENNReal.continuous_ofReal.comp (continuous_spectralDensity hH)).measurable
  simp only [spectralMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_neg_eq_self (fun a => (ENNReal.ofReal (spectralDensity H a)).toReal • f a)]
  simp [spectralDensity]

/-- Hermitian spectral amplitudes give real superpositions for the WXZ
measure. This permits use of the complex Fourier formula in real Wick tests. -/
theorem hermitian_superposition_real {H : ℝ} (hH : H < 1 / 2) {A : ℝ → ℂ}
    (hs : ∀ a, A (-a) = starRingEnd ℂ (A a)) (y : ℝ) :
    let z := ∫ a, A a * angularPhase a y ∂spectralMeasure H
    (z.re : ℂ) = z := by
  dsimp only
  have he : starRingEnd ℂ (∫ a, A a * angularPhase a y ∂spectralMeasure H) =
      ∫ a, A a * angularPhase a y ∂spectralMeasure H := by
    rw [← integral_conj, ← spectral_integral_neg hH (fun a => A a * angularPhase a y)]
    apply integral_congr_ae
    filter_upwards with a
    rw [map_mul, conj_angularPhase, hs]
  apply Complex.ext
  · simp
  · simpa using (Complex.conj_eq_iff_im.mp he).symm

/-- Spectral amplitude of a first Gaussian coefficient on a real Schwartz
test, before the translation phase is inserted. -/
def firstAmplitude (φ : SchwartzMap ℝ ℝ) (s a : ℝ) : ℂ :=
  starRingEnd ℂ (angularSchwartz φ a) * ((∫ r in 0..s, r * Real.sinc (r*a) : ℝ) : ℂ)

theorem firstAmplitude_neg (φ : SchwartzMap ℝ ℝ) (s a : ℝ) :
    firstAmplitude φ s (-a) = starRingEnd ℂ (firstAmplitude φ s a) := by
  simp [firstAmplitude, angularSchwartz_neg]

private theorem firstMultiplier_bound {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    ‖∫ r in 0..s, r * Real.sinc (r*a)‖ ≤ s*s := by
  have hb : ∀ r ∈ Set.uIoc 0 s, ‖r * Real.sinc (r*a)‖ ≤ s := by
    rw [Set.uIoc_of_le hs]
    intro r hr
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le (Real.abs_sinc_le_one _)).trans hr.2
  simpa [abs_of_nonneg hs] using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem firstAmplitude_integrable {H s : ℝ} (hH : H < 1 / 2) (hs : 0 ≤ s)
    (φ : SchwartzMap ℝ ℝ) : Integrable (firstAmplitude φ s) (spectralMeasure H) := by
  have hm : Measurable (fun a : ℝ => ∫ r in 0..s, r * Real.sinc (r*a)) := by
    simp only [intervalIntegral.integral_of_le hs]
    have hc : Continuous (fun p : ℝ × ℝ => p.2 * Real.sinc (p.2*p.1)) := by fun_prop
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 s))).measurable
  apply ((angularSchwartz_integrable hH φ).norm.mul_const (s*s)).mono'
  · exact ((Complex.continuous_conj.comp (angularSchwartz φ).continuous).measurable.mul
      (Complex.continuous_ofReal.measurable.comp hm)).aestronglyMeasurable
  · filter_upwards with a
    simp only [firstAmplitude, norm_mul, Complex.norm_conj, Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact firstMultiplier_bound hs a

theorem IsSkorokhodSolutionOn.first_test_superposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} (hH : H < 1 / 2) {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
    {T : ENNReal} {u : SquareIntegrableField P} (hu : IsSkorokhodSolutionOn T W δ u)
    {s : ℝ} (hs : 0 < s) (hT : ENNReal.ofReal s < T) (y : ℝ) (φ : SchwartzMap ℝ ℝ) :
    (inner ℝ (W.isometry (testVector hH φ)) (u.value s y) : ℂ) =
      ∫ a, firstAmplitude φ s a * angularPhase a y ∂spectralMeasure H := by
  rw [hu.first_spectral_multiplier hs hT]
  have hi : Integrable (fun a => firstAmplitude φ s a * angularPhase a y) (spectralMeasure H) := by
    apply (firstAmplitude_integrable hH hs.le φ).norm.mono'
    · have hp : Continuous (fun a => angularPhase a y) := by unfold angularPhase; fun_prop
      exact ((firstAmplitude_integrable hH hs.le φ).1.mul hp.aestronglyMeasurable)
    · filter_upwards with a
      simp only [angularPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  rw [← hermitian_superposition_real hH (firstAmplitude_neg φ s) y]
  congr 1
  exact (integral_congr_ae (f := _) (g := fun a => (firstAmplitude φ s a * angularPhase a y).re) (by
    filter_upwards [testVector_ae hH φ] with a ha
    rw [ha, ← angularSchwartz_apply, intervalIntegral.integral_ofReal]
    change ((angularPhase a y * _) * starRingEnd ℂ (angularSchwartz φ a)).re = _
    unfold firstAmplitude
    congr 1
    ring)).trans (integral_re hi)

/-- For the first contraction of an actual candidate, the spatial Fourier
integral at each positive interior time is the shifted-frequency sinc integral. -/
theorem IsSkorokhodSolutionOn.fourier_first_wave_test
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} (hH : H < 1 / 2) {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
    {T : ENNReal} {u : SquareIntegrableField P} (hu : IsSkorokhodSolutionOn T W δ u)
    {s r : ℝ} (hs : 0 < s) (hT : ENNReal.ofReal s < T) (hr : 0 ≤ r)
    (x b : ℝ) (φ : SchwartzMap ℝ ℝ) :
    fourierPositive (fun y => (waveKernel r (x-y) : ℂ) *
      (inner ℝ (W.isometry (testVector hH φ)) (u.value s y) : ℂ)) b =
      ∫ a, firstAmplitude φ s a *
        (angularPhase (a+b) x * ((r * Real.sinc (r*(a+b)) : ℝ) : ℂ)) ∂spectralMeasure H := by
  simp_rw [hu.first_test_superposition hH hs hT]
  exact fourier_wave_superposition (firstAmplitude_integrable hH hs.le φ) hr x b

/-- At x=0 the time-integrated first contraction has exactly the ordered
two-frequency multiplier, while retaining the full inner Schwartz test. -/
theorem IsSkorokhodSolutionOn.time_fourier_first_wave_test
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} (hH : H < 1 / 2) {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
    {T : ENNReal} {u : SquareIntegrableField P} (hu : IsSkorokhodSolutionOn T W δ u)
    {t : ℝ} (ht : 0 < t) (hT : ENNReal.ofReal t < T) (b : ℝ) (φ : SchwartzMap ℝ ℝ) :
    (∫ s in Set.Ioc 0 t, fourierPositive (fun y => (waveKernel (t-s) (0-y) : ℂ) *
      (inner ℝ (W.isometry (testVector hH φ)) (u.value s y) : ℂ)) b) =
      ∫ a, starRingEnd ℂ (angularSchwartz φ a) *
        (SecondChaos.orderedKernel t a (a+b) : ℂ) ∂spectralMeasure H := by
  let μ := volume.restrict (Set.Ioc 0 t)
  let F := fun (s a : ℝ) => firstAmplitude φ s a * (((t-s) * Real.sinc ((t-s)*(a+b)) : ℝ) : ℂ)
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ => firstAmplitude φ p.1 p.2 * _)
    unfold firstAmplitude
    fun_prop
  have hi : Integrable (Function.uncurry F) (μ.prod (spectralMeasure H)) := by
    have htconst : Integrable (fun _ : ℝ => t*t*t) μ := integrableOn_const measure_Ioc_lt_top.ne
    apply (htconst.mul_prod (angularSchwartz_integrable hH φ).norm).mono' hc.aestronglyMeasurable
    have hsμ : ∀ᵐ p : ℝ × ℝ ∂μ.prod (spectralMeasure H), p.1 ∈ Set.Ioc 0 t :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hsμ] with p hp
    change ‖firstAmplitude φ p.1 p.2 * _‖ ≤ t*t*t * ‖angularSchwartz φ p.2‖
    simp only [firstAmplitude, norm_mul, Complex.norm_real, Complex.norm_conj]
    have hw : ‖t-p.1‖ * ‖Real.sinc ((t-p.1)*(p.2+b))‖ ≤ t := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hp.2) (Real.abs_sinc_le_one _)).trans
        (sub_le_self _ hp.1.le)
    have hm := (firstMultiplier_bound hp.1.le p.2).trans
      (mul_self_le_mul_self hp.1.le hp.2)
    calc
      _ ≤ (‖angularSchwartz φ p.2‖ * (t*t)) * t :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) hw
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  calc
    _ = ∫ s, ∫ a, F s a ∂spectralMeasure H ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      rw [hu.fourier_first_wave_test hH hs.1 ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hT)
        (sub_nonneg.mpr hs.2)]
      simp [F, angularPhase]
    _ = ∫ a, ∫ s, F s a ∂μ ∂spectralMeasure H := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with a
      unfold F firstAmplitude SecondChaos.orderedKernel
      rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le ht.le,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      push_cast
      ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
  {T : ENNReal} {u : SquareIntegrableField P}

private theorem measurable_test_field (hu : IsSkorokhodSolutionOn T W δ u) (Z : Lp ℝ 2 P) :
    Measurable (fun p : ℝ × ℝ => inner ℝ Z (u.value p.1 p.2)) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × Ω => Z q.2 * u.sample q.1.1 q.1.2 q.2) :=
    ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd).mul hu.joint
  convert (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable using 1
  ext p
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(u.memLp p.1 p.2).coeFn_toLp] with ω hω
  change (u.value p.1 p.2) ω = _ at hω
  simp [hω, mul_comm]

/-- Fourier transformation of the time convolution commutes with its time
integration for a tested solution. The local rectangle bound controls Fubini. -/
theorem IsSkorokhodSolutionOn.fourier_test_time_swap (hu : IsSkorokhodSolutionOn T W δ u)
    {t : ℝ} (ht : 0 < t) (hT : ENNReal.ofReal t < T) (Z : Lp ℝ 2 P) (b : ℝ) :
    fourierPositive (fun y => (inner ℝ Z (physicalConvolution u t 0 y) : ℂ)) b =
      ∫ s in Set.Ioc 0 t, fourierPositive (fun y => (waveKernel (t-s) (0-y) : ℂ) *
        (inner ℝ Z (u.value s y) : ℂ)) b := by
  let μ := volume.restrict (Set.Ioc 0 t)
  let F := fun (s y : ℝ) => angularPhase b y *
    ((waveKernel (t-s) (0-y) : ℂ) * (inner ℝ Z (u.value s y) : ℂ))
  have hr : Measurable (fun p : ℝ × ℝ => t-p.1) := by fun_prop
  have hy : Measurable (fun p : ℝ × ℝ => 0-p.2) := by fun_prop
  have hw : Measurable (fun p : ℝ × ℝ => waveKernel (t-p.1) (0-p.2)) :=
    measurable_const.indicator ((measurableSet_lt hr.neg hy).inter (measurableSet_lt hy hr))
  have hm : Measurable (Function.uncurry F) := by
    have hp : Continuous (fun p : ℝ × ℝ => angularPhase b p.2) := by unfold angularPhase; fun_prop
    exact hp.measurable.mul ((Complex.continuous_ofReal.measurable.comp hw).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_test_field hu Z)))
  obtain ⟨C,hC⟩ := hu.locally_bounded t t ht.le hT ht.le
  have henv : Integrable ((Set.Icc (-t) t).indicator (fun _ : ℝ => ‖Z‖ * max C 0)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrableOn_const measure_Ioc_lt_top.ne
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (h1.mul_prod henv).mono' hm.aestronglyMeasurable
    have hsμ : ∀ᵐ p : ℝ × ℝ ∂μ.prod volume, p.1 ∈ Set.Ioc 0 t :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hsμ] with p hs
    change ‖F p.1 p.2‖ ≤ 1 * _
    simp only [F, angularPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    by_cases hc : 0-p.2 ∈ Set.Ioo (-(t-p.1)) (t-p.1)
    · have hyt : p.2 ∈ Set.Icc (-t) t := by constructor <;> linarith [hc.1,hc.2,hs.1]
      rw [Set.indicator_of_mem hyt]
      have hval := hC p.1 ⟨hs.1.le,hs.2⟩ p.2 hyt
      exact (mul_le_of_le_one_left (norm_nonneg _) (by
        rw [waveKernel, Set.indicator_of_mem hc]; norm_num)).trans
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hval.trans (le_max_left _ _)) (norm_nonneg _)))
    · rw [waveKernel, Set.indicator_of_notMem hc, norm_zero, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  unfold fourierPositive
  calc
    _ = ∫ y, ∫ s, F s y ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [hu.test_time_convolution ht hT, ← integral_complex_ofReal, ← integral_const_mul]
      simp only [F, angularPhase, Complex.ofReal_mul, μ]
    _ = _ := (integral_integral_swap hi).symm

theorem IsSkorokhodSolutionOn.orderedSecondTest_schwartz (hu : IsSkorokhodSolutionOn T W δ u)
    (hH : H < 1 / 2) {t : ℝ} (ht : 0 < t) (hT : ENNReal.ofReal t < T)
    (h : spectralSpace H) (φ : SchwartzMap ℝ ℝ) :
    orderedSecondTest t 0 h (testVector hH φ) =
      ∫ b, inner ℝ (h.val b) (∫ a, starRingEnd ℂ (angularSchwartz φ a) *
        (SecondChaos.orderedKernel t a (a+b) : ℂ) ∂spectralMeasure H) ∂spectralMeasure H := by
  unfold orderedSecondTest
  simp_rw [← hu.first_convolution_iterated ht hT, hu.fourier_test_time_swap ht hT,
    hu.time_fourier_first_wave_test hH ht hT]

private theorem orderedKernel_bound {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    ‖SecondChaos.orderedKernel t a b‖ ≤ (t*(t*t))*t := by
  unfold SecondChaos.orderedKernel
  have hb : ∀ s ∈ Set.uIoc 0 t, ‖((t-s) * Real.sinc ((t-s)*b)) *
      (∫ r in 0..s, r * Real.sinc (r*a))‖ ≤ t*(t*t) := by
    rw [Set.uIoc_of_le ht]
    intro s hs
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_mul
      ((mul_le_of_le_one_right (sub_nonneg.mpr hs.2) (Real.abs_sinc_le_one _)).trans
        (sub_le_self _ hs.1.le))
      ((firstMultiplier_bound hs.1.le a).trans (mul_self_le_mul_self hs.1.le hs.2))
      (norm_nonneg _) ht
  simpa [abs_of_nonneg ht] using intervalIntegral.norm_integral_le_of_norm_le_const hb

private def orderedTestDensity (t : ℝ) (φ ψ : SchwartzMap ℝ ℝ) (a b : ℝ) : ℝ :=
  (angularSchwartz φ a * angularSchwartz ψ b).re * SecondChaos.orderedKernel t a (a+b)

private theorem orderedTestDensity_integrable {t H : ℝ} (ht : 0 ≤ t) (hH : H < 1/2)
    (φ ψ : SchwartzMap ℝ ℝ) :
    Integrable (Function.uncurry (orderedTestDensity t φ ψ)) ((spectralMeasure H).prod (spectralMeasure H)) := by
  apply (((angularSchwartz_integrable hH φ).norm.mul_prod
    (angularSchwartz_integrable hH ψ).norm).mul_const ((t*(t*t))*t)).mono'
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : ℝ × ℝ => (angularSchwartz φ p.1 * angularSchwartz ψ p.2).re * _)
    unfold SecondChaos.orderedKernel
    fun_prop
  · filter_upwards with p
    change ‖(angularSchwartz φ p.1 * angularSchwartz ψ p.2).re * _‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul _ (orderedKernel_bound ht _ _) (norm_nonneg _) (by positivity)
    simpa using Complex.abs_re_le_norm (angularSchwartz φ p.1 * angularSchwartz ψ p.2)

private theorem orderedTest_iterated (hu : IsSkorokhodSolutionOn T W δ u)
    (hH : H < 1 / 2) {t : ℝ} (ht : 0 < t) (hT : ENNReal.ofReal t < T)
    (φ ψ : SchwartzMap ℝ ℝ) :
    orderedSecondTest t 0 (testVector hH ψ) (testVector hH φ) =
      ∫ b, ∫ a, orderedTestDensity t φ ψ a b ∂spectralMeasure H ∂spectralMeasure H := by
  rw [hu.orderedSecondTest_schwartz hH ht hT]
  apply integral_congr_ae
  filter_upwards [testVector_ae hH ψ] with b hb
  rw [hb, ← angularSchwartz_apply]
  have hi : Integrable (fun a => starRingEnd ℂ (angularSchwartz φ a) *
      (SecondChaos.orderedKernel t a (a+b) : ℂ)) (spectralMeasure H) := by
    apply ((angularSchwartz_integrable hH φ).norm.mul_const ((t*(t*t))*t)).mono'
    · apply Continuous.aestronglyMeasurable
      unfold SecondChaos.orderedKernel
      fun_prop
    · filter_upwards with a
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (orderedKernel_bound ht.le _ _) (norm_nonneg _)
  rw [← integral_inner hi]
  apply integral_congr_ae
  filter_upwards with a
  change ((starRingEnd ℂ (angularSchwartz φ a) * _) * starRingEnd ℂ (angularSchwartz ψ b)).re = _
  simp [orderedTestDensity, Complex.mul_re, Complex.mul_im]
  ring

/-- Identification on real Schwartz tests. The Wick normalization gives twice
the explicit symmetric coefficient with precisely the paper's two spectral measures. -/
theorem IsSkorokhodSolutionOn.secondWick_schwartz_kernel (hu : IsSkorokhodSolutionOn T W δ u)
    (hH : H < 1/2) {t : ℝ} (ht : 0 < t) (hT : ENNReal.ofReal t < T)
    (φ ψ : SchwartzMap ℝ ℝ) :
    let h := testVector hH ψ
    let k := testVector hH φ
    (∫ ω, (u.value t 0 - unitField P) ω *
      (W.sample h ω * W.sample k ω - inner ℝ h k) ∂P) =
      ∫ p : ℝ × ℝ, (angularSchwartz φ p.1 * angularSchwartz ψ p.2).re *
        (2 * SecondChaos.symmetricCoefficient t p.1 p.2)
          ∂(spectralMeasure H).prod (spectralMeasure H) := by
  dsimp only
  rw [hu.secondWick_deterministic ht hT, orderedTest_iterated hu hH ht hT φ ψ,
    orderedTest_iterated hu hH ht hT ψ φ]
  have h₁ := orderedTestDensity_integrable ht.le hH φ ψ
  have h₂ := (orderedTestDensity_integrable ht.le hH ψ φ).swap
  refine (congrArg₂ (· + ·) (integral_prod_symm _ h₁).symm (integral_prod _ h₂).symm).trans ?_
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.uncurry, Function.comp_apply, Prod.swap, orderedTestDensity,
    SecondChaos.symmetricCoefficient]
  rw [mul_comm (angularSchwartz ψ p.2), add_comm p.2 p.1]
  ring

/-- Finite energy constraint on the explicit kernel imposed by any candidate
solution and any orthonormal family of mixed Schwartz Wick tests. -/
theorem IsSkorokhodSolutionOn.schwartz_kernel_energy_bound {ι : Type*}
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H < 1/2) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (φ ψ : ι → SchwartzMap ℝ ℝ)
    (ho : Orthonormal ℝ (fun i => wickPairVector W (testVector hH (ψ i)) (testVector hH (φ i))))
    (S : Finset ι) :
    ∑ i ∈ S, (∫ p : ℝ × ℝ, (angularSchwartz (φ i) p.1 * angularSchwartz (ψ i) p.2).re *
      (2 * SecondChaos.symmetricCoefficient t p.1 p.2) ∂(spectralMeasure H).prod (spectralMeasure H))^2
      ≤ ‖u.value t 0 - unitField P‖^2 := by
  have h := hu.secondTest_bessel ht hT 0 (fun i => testVector hH (ψ i))
    (fun i => testVector hH (φ i)) ho S
  simpa only [← hu.secondWick_deterministic ht hT, hu.secondWick_schwartz_kernel hH ht hT] using h

/-- The directions appearing in the mixed test theorem have dense real
linear span in the ambient realization of the noise Hilbert space. -/
theorem spectralSpace_eq_schwartz_test_closure {H : ℝ} (hH : H < 1/2) :
    spectralSpace H = (Submodule.span ℝ
      (Set.range (fun φ : SchwartzMap ℝ ℝ => (testVector hH φ).val))).topologicalClosure := by
  unfold spectralSpace
  congr 2
  ext f
  constructor
  · rintro ⟨φ, hφ⟩
    change (fun a => f a) =ᵐ[spectralMeasure H] fourierPositive (fun y => (φ y : ℂ)) at hφ
    exact ⟨φ, Lp.ext ((testVector_ae hH φ).trans hφ.symm)⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, testVector_ae hH φ⟩

end WXZ
