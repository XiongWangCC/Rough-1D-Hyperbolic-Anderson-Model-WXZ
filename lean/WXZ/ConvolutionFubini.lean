import WXZ.ConvolutionTests
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
  {T : ℝ≥0∞} {u : SquareIntegrableField P}

omit [IsProbabilityMeasure P] in
theorem physicalConvolution_outside {t x y : ℝ} (hy : y ∉ Icc (x-t) (x+t)) :
    physicalConvolution u t x y = 0 := by
  unfold physicalConvolution
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have h : x-y ∉ Ioo (-(t-s)) (t-s) := by
    intro h
    apply hy
    constructor <;> linarith [h.1, h.2, hs.1]
  simp only [waveKernel, indicator_of_notMem h, zero_smul]

theorem IsSkorokhodSolutionOn.convolution_envelope
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) :
    ∃ B : ℝ, ∀ y, ‖physicalConvolution u t x y‖ ≤
      (Icc (x-t) (x+t)).indicator (fun _ => B) y := by
  obtain ⟨C,hC⟩ := hu.locally_bounded t (|x|+t) ht.le hT (by positivity)
  refine ⟨max C 0 * volume.real (Ioc 0 t), fun y => ?_⟩
  by_cases hy : y ∈ Icc (x-t) (x+t)
  · rw [indicator_of_mem hy]
    apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    intro s hs
    have hc := hC s ⟨hs.1.le, hs.2⟩ y (show y ∈ Icc (-(|x|+t)) (|x|+t) by
      constructor <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x])
    rw [norm_smul]
    by_cases h : x-y ∈ Ioo (-(t-s)) (t-s)
    · simp only [waveKernel, indicator_of_mem h, norm_div, norm_one, Real.norm_ofNat]
      linarith [norm_nonneg (u.value s y), le_max_left C 0]
    · simp only [waveKernel, indicator_of_notMem h, norm_zero, zero_mul]; positivity
  · simp [physicalConvolution_outside hy, indicator_of_notMem hy]

omit [IsProbabilityMeasure P] in
private theorem abs_pair_bound (a b : Lp ℝ 2 P) :
    (∫ ω, ‖a ω * b ω‖ ∂P) ≤ ‖a‖ * ‖b‖ := by
  let A := (Lp.memLp a).norm.toLp _
  let B := (Lp.memLp b).norm.toLp _
  have hh : (∫ ω, ‖a ω * b ω‖ ∂P) = inner ℝ A B := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp] with ω ha hb
    simp only [norm_mul, Real.inner_apply, A, B, ha, hb]
  rw [hh]
  have norm_abs (f : Lp ℝ 2 P) : ‖(Lp.memLp f).norm.toLp _‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp f).aestronglyMeasurable, Lp.norm_def]
  exact (real_inner_le_norm A B).trans_eq (congrArg₂ (· * ·) (norm_abs a) (norm_abs b))

/-- Absolute integrability on the product space is obtained from the light
cone and the rectangle-local L² hypothesis, even for a random L² test. -/
theorem IsSkorokhodSolutionOn.weighted_convolution_integrable
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (Z : Lp ℝ 2 P) (ψ : Ω → ℝ → ℝ)
    (hm : Measurable (Function.uncurry ψ))
    (hr : ∀ y, (fun ω => ψ ω y) =ᵐ[P] (physicalConvolution u t x y)) :
    Integrable (fun p : Ω × ℝ => Z p.1 * ψ p.1 p.2) (P.prod volume) := by
  obtain ⟨B, hB⟩ := hu.convolution_envelope ht hT x
  have meas : Measurable (fun p : Ω × ℝ => Z p.1 * ψ p.1 p.2) :=
    ((Lp.stronglyMeasurable Z).measurable.comp measurable_fst).mul hm
  apply (integrable_prod_iff' meas.aestronglyMeasurable).2
  constructor
  · exact .of_forall fun y => (Lp.memLp Z).integrable_mul ((Lp.memLp _).ae_eq (hr y).symm)
  · have hi : Integrable ((Icc (x-t) (x+t)).indicator (fun _ : ℝ => B)) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
    apply (hi.const_mul ‖Z‖).mono' meas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have he := integral_congr_ae ((hr y).mono fun ω h => congrArg (fun r => ‖Z ω * r‖) h)
    exact he.trans_le ((abs_pair_bound Z _).trans (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)))

/-- Fourier transformation commutes with the weighted expectation of the
physical representative at every angular frequency. -/
theorem IsSkorokhodSolutionOn.fourier_weighted_convolution
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (Z : Lp ℝ 2 P) (ψ : Ω → ℝ → ℝ)
    (hm : Measurable (Function.uncurry ψ))
    (hr : ∀ y, (fun ω => ψ ω y) =ᵐ[P] (physicalConvolution u t x y)) (ξ : ℝ) :
    (∫ ω, (Z ω : ℂ) * fourierPositive (fun y => (ψ ω y : ℂ)) ξ ∂P) =
      fourierPositive (fun y => (inner ℝ Z (physicalConvolution u t x y) : ℂ)) ξ := by
  let phase := fun y : ℝ => Complex.exp ((ξ*y : ℝ) * Complex.I)
  have hp : Continuous phase := by dsimp [phase]; fun_prop
  let F := fun ω y => phase y * ((Z ω * ψ ω y : ℝ) : ℂ)
  have hi := hu.weighted_convolution_integrable ht hT x Z ψ hm hr
  have hF : Integrable (Function.uncurry F) (P.prod volume) := by
    apply hi.norm.mono' ((hp.measurable.comp measurable_snd).mul
      (Complex.measurable_ofReal.comp (((Lp.stronglyMeasurable Z).measurable.comp measurable_fst).mul hm))).aestronglyMeasurable
    filter_upwards with p
    change ‖phase p.2 * ((Z p.1 * ψ p.1 p.2 : ℝ) : ℂ)‖ ≤ ‖Z p.1 * ψ p.1 p.2‖
    rw [norm_mul, Complex.norm_real, show ‖phase p.2‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  calc
    _ = ∫ ω, ∫ y, F ω y ∂volume ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      unfold fourierPositive
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [F, phase]
      push_cast
      ring
    _ = ∫ y, ∫ ω, F ω y ∂P := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      unfold F
      rw [integral_const_mul, integral_complex_ofReal, L2.inner_def]
      congr 2
      apply integral_congr_ae
      filter_upwards [hr y] with ω h
      rw [h, Real.inner_apply]

theorem IsSkorokhodSolutionOn.mean_fourier_triangle
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (ψ : Ω → ℝ → ℝ)
    (hm : Measurable (Function.uncurry ψ))
    (hr : ∀ y, (fun ω => ψ ω y) =ᵐ[P] (physicalConvolution u t x y)) (ξ : ℝ) :
    (∫ ω, fourierPositive (fun y => (ψ ω y : ℂ)) ξ ∂P) =
      fourierPositive (fun y => ((max (t - |x-y|) 0 / 2 : ℝ) : ℂ)) ξ := by
  have hh := hu.fourier_weighted_convolution ht hT x (unitField P) ψ hm hr ξ
  simp_rw [hu.mean_time_convolution ht hT, integrated_waveKernel] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp] with ω hω
  change (unitField P) ω = 1 at hω
  rw [hω]
  simp

end WXZ
