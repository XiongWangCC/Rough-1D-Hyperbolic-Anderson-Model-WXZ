import WXZ.ConvolutionFubini
import WXZ.GaussianCore
import Mathlib.Analysis.InnerProductSpace.Orthonormal

noncomputable section
open scoped ENNReal
open MeasureTheory
namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
  {T : ℝ≥0∞} {u : SquareIntegrableField P}

private theorem norm_product_bound {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (a : Lp E 2 μ) (b : Lp F 2 μ) :
    (∫ x, ‖a x‖ * ‖b x‖ ∂μ) ≤ ‖a‖ * ‖b‖ := by
  let A := (Lp.memLp a).norm.toLp _
  let B := (Lp.memLp b).norm.toLp _
  have eqn : (∫ x, ‖a x‖ * ‖b x‖ ∂μ) = inner ℝ A B := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp] with x ha hb
    simp only [Real.inner_apply, A, B, ha, hb]
  rw [eqn]
  apply (real_inner_le_norm A B).trans_eq
  congr 1 <;> rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp _).aestronglyMeasurable, Lp.norm_def]

/-- Weak spectral Fourier identity for every vector in the completed noise space. -/
theorem IsSkorokhodSolutionOn.spectral_weighted_pair
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (Z : Lp ℝ 2 P)
    {v : Lp (spectralSpace H) 2 P} (hv : RepresentsConvolution (physicalConvolution u t x) v)
    (h : spectralSpace H) :
    inner ℝ h (∫ ω, Z ω • v ω ∂P) = ∫ ξ, inner ℝ (h.val ξ)
      (fourierPositive (fun y => (inner ℝ Z (physicalConvolution u t x y) : ℂ)) ξ)
        ∂spectralMeasure H := by
  obtain ⟨ψ, hm, hr, hf⟩ := hv
  let A := fun ω ξ => fourierPositive (fun y => (ψ ω y : ℂ)) ξ
  have hA : Measurable (Function.uncurry A) := by
    change Measurable (fun p : Ω × ℝ => ∫ y : ℝ, Complex.exp ((p.2*y : ℝ)*Complex.I) * (ψ p.1 y : ℂ))
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (f := fun q : (Ω × ℝ) × ℝ => Complex.exp ((q.1.2*q.2 : ℝ)*Complex.I) * (ψ q.1.1 q.2 : ℂ))
    apply Measurable.stronglyMeasurable
    have hm' : Measurable (fun q : (Ω × ℝ) × ℝ => ψ q.1.1 q.2) := hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    fun_prop
  let B := fun ω ξ => Z ω * inner ℝ (h.val ξ) (A ω ξ)
  have hB : Measurable (Function.uncurry B) :=
    ((Lp.stronglyMeasurable Z).measurable.comp measurable_fst).mul
      (continuous_inner.measurable.comp (((Lp.stronglyMeasurable h.val).measurable.comp measurable_snd).prodMk hA))
  have hsv (ω : Ω) : Integrable (fun ξ => ‖h.val ξ‖ * ‖(v ω).val ξ‖) (spectralMeasure H) :=
    (Lp.memLp h.val).norm.integrable_mul (Lp.memLp (v ω).val).norm
  have hb : Integrable (Function.uncurry B) (P.prod (spectralMeasure H)) := by
    apply (integrable_prod_iff hB.aestronglyMeasurable).2
    constructor
    · filter_upwards [hf] with ω hω
      apply ((L2.integrable_inner (𝕜 := ℝ) h.val (v ω).val).const_mul (Z ω)).congr
      filter_upwards [hω.2] with ξ he
      simp [B, A, he]
    · apply ((Lp.memLp Z).norm.integrable_mul (Lp.memLp v).norm).const_mul ‖h‖ |>.mono'
        hB.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      filter_upwards [hf] with ω hω
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        _ ≤ ∫ ξ, ‖Z ω‖ * (‖h.val ξ‖ * ‖(v ω).val ξ‖) ∂spectralMeasure H := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((hsv ω).const_mul _)
          filter_upwards [hω.2] with ξ he
          change ‖Z ω * inner ℝ (h.val ξ) (A ω ξ)‖ ≤ _
          rw [norm_mul, ← show (v ω).val ξ = A ω ξ from he]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ _ := by
          rw [integral_const_mul]
          calc
            _ ≤ ‖Z ω‖ * (‖h.val‖ * ‖(v ω).val‖) :=
              mul_le_mul_of_nonneg_left (norm_product_bound _ _) (norm_nonneg _)
            _ = _ := by change _ = ‖h.val‖ * (‖Z ω‖ * ‖(v ω).val‖); ring
  have hi : Integrable (fun ω => Z ω • v ω) P :=
    memLp_one_iff_integrable.mp ((Lp.memLp Z).smul (Lp.memLp v))
  rw [← integral_inner hi]
  calc
    _ = ∫ ω, ∫ ξ, B ω ξ ∂spectralMeasure H ∂P := by
      apply integral_congr_ae
      filter_upwards [hf] with ω hω
      change inner ℝ h (Z ω • v ω) = _
      refine (real_inner_smul_right h (v ω) (Z ω)).trans ?_
      change Z ω * inner ℝ h.val (v ω).val = _
      rw [L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hω.2] with ξ he
      simp [B, A, he]
    _ = _ := by
      rw [integral_integral_swap hb]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [← hu.fourier_weighted_convolution ht hT x Z ψ hm hr ξ]
      have hw : Integrable (fun ω => (Z ω : ℂ) * A ω ξ) P := by
        apply (hu.weighted_convolution_integrable ht hT x Z ψ hm hr).integral_norm_prod_left.mono'
          ((Complex.measurable_ofReal.comp (Lp.stronglyMeasurable Z).measurable).mul
            (hA.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        filter_upwards with ω
        change ‖(Z ω : ℂ) * (∫ y : ℝ, Complex.exp ((ξ*y : ℝ)*Complex.I) * (ψ ω y : ℂ))‖ ≤ _
        rw [← integral_const_mul]
        apply (norm_integral_le_integral_norm _).trans_eq
        apply integral_congr_ae
        filter_upwards with y
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      change (∫ ω, Z ω * inner ℝ (h.val ξ) (A ω ξ) ∂P) =
        inner ℝ (h.val ξ) (∫ ω, (Z ω : ℂ) * A ω ξ ∂P)
      rw [← integral_inner hw]
      apply integral_congr_ae
      filter_upwards with ω
      change _ = inner ℝ (h.val ξ) (Z ω • A ω ξ)
      exact (real_inner_smul_right _ _ _).symm

/-- The first Gaussian coefficient of every candidate, evaluated on all noise directions. -/
theorem IsSkorokhodSolutionOn.first_spectral_triangle
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (h : spectralSpace H) :
    inner ℝ (W.isometry h) (u.value t x) =
      ∫ ξ, inner ℝ (h.val ξ) (fourierPositive
        (fun y => ((max (t-|x-y|) 0 / 2 : ℝ) : ℂ)) ξ) ∂spectralMeasure H := by
  obtain ⟨v,hv,hfirst⟩ := hu.first_coefficient_mean ht hT x
  have hpair := hu.spectral_weighted_pair ht hT x (unitField P) hv h
  simp_rw [hu.mean_time_convolution ht hT, integrated_waveKernel] at hpair
  have hone := (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp
  have hmean : (∫ ω, (unitField P) ω • v ω ∂P) = ∫ ω, v ω ∂P := by
    apply integral_congr_ae
    filter_upwards [hone] with ω hh
    change (unitField P) ω = 1 at hh
    rw [hh, one_smul]
  rw [hmean] at hpair
  rw [← hpair, ← hfirst]
  have hc : inner ℝ (W.isometry h) (unitField P) = 0 := by
    rw [L2.inner_def, ← W.centered h]
    apply integral_congr_ae
    filter_upwards [W.realizes h, hone] with ω hw hh
    change (unitField P) ω = 1 at hh
    simp [hh, hw]
  rw [← sub_zero (inner ℝ (W.isometry h) (u.value t x)), ← hc, ← inner_sub_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.realizes h] with ω hw
  simp [hw]

/-- Iteration of the first test inside the physical time convolution. -/
theorem IsSkorokhodSolutionOn.first_convolution_iterated
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x y : ℝ) (k : spectralSpace H) :
    inner ℝ (W.isometry k) (physicalConvolution u t x y) =
      ∫ s in Set.Ioc 0 t, waveKernel (t-s) (x-y) *
        ∫ η, inner ℝ (k.val η) (fourierPositive
          (fun z => ((max (s-|y-z|) 0 / 2 : ℝ) : ℂ)) η) ∂spectralMeasure H := by
  rw [hu.test_time_convolution ht hT]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact congrArg (waveKernel (t-s) (x-y) * ·)
    (hu.first_spectral_triangle hs.1 ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hT) y k)


/-- Ordered deterministic contraction before interchanging time and frequency integrals. -/
def orderedSecondTest {H : ℝ} (t x : ℝ) (h k : spectralSpace H) : ℝ :=
  ∫ ξ, inner ℝ (h.val ξ) (fourierPositive (fun y =>
    ((∫ s in Set.Ioc 0 t, waveKernel (t-s) (x-y) *
      ∫ η, inner ℝ (k.val η) (fourierPositive
        (fun z => ((max (s-|y-z|) 0 / 2 : ℝ) : ℂ)) η) ∂spectralMeasure H : ℝ) : ℂ)) ξ)
      ∂spectralMeasure H

theorem IsSkorokhodSolutionOn.secondWick_deterministic
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (h k : spectralSpace H) :
    (∫ ω, (u.value t x - unitField P) ω *
      (W.sample h ω * W.sample k ω - inner ℝ h k) ∂P) =
        orderedSecondTest t x h k + orderedSecondTest t x k h := by
  obtain ⟨v,hv,hd⟩ := hu.second_coefficient_means ht hT x
  have pair (a b : spectralSpace H) :
      inner ℝ a (∫ ω, W.sample b ω • v ω ∂P) = orderedSecondTest t x a b := by
    have he : (∫ ω, W.sample b ω • v ω ∂P) = ∫ ω, (W.isometry b) ω • v ω ∂P := by
      apply integral_congr_ae
      filter_upwards [W.realizes b] with ω hω
      rw [hω]
    rw [he, hu.spectral_weighted_pair ht hT x (W.isometry b) hv a]
    simp_rw [hu.first_convolution_iterated ht hT x]
    rfl
  exact (hd h k).trans (congrArg₂ (· + ·) (pair h k) (pair k h))

def wickPairVector (W : SpatialGaussianField H P) (h k : spectralSpace H) : Lp ℝ 2 P :=
  W.monomial ![h,k] - inner ℝ h k • unitField P

theorem wickPairVector_ae (h k : spectralSpace H) :
    ⇑(wickPairVector W h k) =ᵐ[P] fun ω => W.sample h ω * W.sample k ω - inner ℝ h k := by
  filter_upwards [Lp.coeFn_sub (W.monomial ![h,k]) (inner ℝ h k • unitField P),
    W.monomial_ae ![h,k], Lp.coeFn_smul (inner ℝ h k) (unitField P),
    (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp] with ω hd hm hs hc
  change (unitField P) ω = 1 at hc
  change (wickPairVector W h k) ω = _ at hd
  rw [hd]
  simp only [Pi.sub_apply, hm, hs, Pi.smul_apply, hc, smul_eq_mul, mul_one]
  simp [Fin.prod_univ_two]

/-- Every finite set of orthonormal Wick pairs has uniformly bounded deterministic
coefficient energy. The bound is the norm of the same candidate at the fixed point. -/
theorem IsSkorokhodSolutionOn.secondTest_bessel {ι : Type*}
    (hu : IsSkorokhodSolutionOn T W δ u) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (x : ℝ) (h k : ι → spectralSpace H)
    (ho : Orthonormal ℝ (fun i => wickPairVector W (h i) (k i))) (s : Finset ι) :
    ∑ i ∈ s, (orderedSecondTest t x (h i) (k i) + orderedSecondTest t x (k i) (h i))^2 ≤
      ‖u.value t x - unitField P‖^2 := by
  have he (i : ι) : inner ℝ (wickPairVector W (h i) (k i)) (u.value t x - unitField P) =
      orderedSecondTest t x (h i) (k i) + orderedSecondTest t x (k i) (h i) := by
    rw [← hu.secondWick_deterministic ht hT, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [wickPairVector_ae (W := W) (h i) (k i)] with ω hh
    simp [hh]
  simpa only [he, Real.norm_eq_abs, sq_abs] using
    ho.sum_inner_products_le (s := s) (u.value t x - unitField P)

end WXZ
