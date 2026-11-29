import WXZ.PhysicalConvolutionKernels
import WXZ.WeightedSpectralMarginal
import WXZ.SolutionTests
import WXZ.InstantaneousWaveEnergy

/-! The spatial wave kernel times a solution at a single time cannot represent
an L² spectral vector in the rough regime of Remark 2.4. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
    {T : ℝ≥0∞} {u : SquareIntegrableField P}

private theorem solution_value_mean (hu : IsSkorokhodSolutionOn T W δ u)
    {s : ℝ} (hs : 0 ≤ s) (hT : ENNReal.ofReal s < T) (y : ℝ) :
    (∫ ω, u.value s y ω ∂P) = 1 := by
  rcases hs.eq_or_lt with rfl | hpos
  · rw [hu.initial]
    have he : (fun ω => unitField P ω) =ᵐ[P] fun _ => (1 : ℝ) :=
      (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp
    rw [integral_congr_ae he, integral_const]
    simp
  · exact (integral_congr_ae (u.memLp s y).coeFn_toLp).trans (hu.expectation_eq_one hpos hT)

/-- Any physical representative of the instantaneous wave product has the bare wave as its mean. -/
theorem IsSkorokhodSolutionOn.instantaneousWave_spectral_mean
    (hu : IsSkorokhodSolutionOn T W δ u) {s r : ℝ} (hs : 0 ≤ s) (hT : ENNReal.ofReal s < T)
    (hr : 0 < r) (x : ℝ) {V : Lp (spectralSpace H) 2 P}
    (hv : RepresentsConvolution (fun y => waveKernel r (x-y) • u.value s y) V) :
    (∫ ω, V ω ∂P).val =ᵐ[spectralMeasure H]
      (fun ξ => fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ) := by
  obtain ⟨ψ, hm, hrep, hfreq⟩ := hv
  obtain ⟨C, hC⟩ := hu.locally_bounded s (|x|+r) hs hT (by positivity)
  let g := fun y : ℝ => waveKernel r (x-y) • u.value s y
  have hψ : Integrable (Function.uncurry ψ) (P.prod volume) := by
    have hi : Integrable ((Icc (x-r) (x+r)).indicator (fun _ : ℝ => max C 0)) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
    apply Integrable.swap (f := fun p : ℝ × Ω => ψ p.2 p.1)
    apply integrable_joint_rep g _ (hm.comp measurable_swap) hrep hi
    filter_upwards with y
    by_cases hy : x-y ∈ Ioo (-r) r
    · have hxy : y ∈ Icc (x-r) (x+r) := by constructor <;> linarith [hy.1, hy.2]
      have hCy := hC s ⟨hs, le_rfl⟩ y (show y ∈ Icc (-(|x|+r)) (|x|+r) by
        constructor <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x])
      rw [indicator_of_mem hxy]
      simp only [g, waveKernel, indicator_of_mem hy, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖(1/2 : ℝ)‖ ≤ 1 by norm_num)).trans
        (hCy.trans (le_max_left C 0))
    · simp only [g, waveKernel, indicator_of_notMem hy, zero_smul, norm_zero]
      exact indicator_nonneg (fun _ _ => le_max_right C 0) _
  let A := fun p : Ω × ℝ => fourierPositive (fun y => (ψ p.1 y : ℂ)) p.2
  have hmA : Measurable A := by
    let F (q : (Ω × ℝ) × ℝ) : ℂ := angularPhase q.1.2 q.2 * (ψ q.1.1 q.2 : ℂ)
    have hsψ : Measurable (fun q : (Ω × ℝ) × ℝ => ψ q.1.1 q.2) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hF : Measurable F := by dsimp [F, angularPhase]; fun_prop
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hrA : ∀ᵐ ω ∂P, (fun ξ => A (ω,ξ)) =ᵐ[spectralMeasure H] (V ω).val :=
    hfreq.mono fun _ h => h.2.mono (fun _ hξ => hξ.symm)
  have hA : MemLp A 2 (P.prod (spectralMeasure H)) := by
    apply (memLp_two_iff_integrable_sq_norm hmA.aestronglyMeasurable).mpr
    apply (integrable_prod_iff (hmA.norm.pow_const 2).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hrA] with ω he
      have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (V ω).val)).mp (Lp.memLp (V ω).val)
      exact hi.congr (he.symm.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
    · have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).mp (Lp.memLp V)
      refine hi.congr ?_
      filter_upwards [hrA] with ω he
      change ‖(V ω).val‖^2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he] with ξ hξ
      simp [hξ]
  have h1 : (fun ω => unitField P ω) =ᵐ[P] fun _ => (1 : ℝ) :=
    (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp
  have hV : (∫ ω, unitField P ω • V ω ∂P) = ∫ ω, V ω ∂P := by
    apply integral_congr_ae
    filter_upwards [h1] with ω hω
    rw [hω, one_smul]
  have he := weighted_spectral_marginal_ae (unitField P) V A hA hrA
  rw [hV] at he
  filter_upwards [he] with ξ hξ
  rw [← hξ]
  have hF : Integrable (fun p : Ω × ℝ => angularPhase ξ p.2 * (ψ p.1 p.2 : ℂ)) (P.prod volume) := by
    have hp : Continuous (angularPhase ξ) := by unfold angularPhase; fun_prop
    apply hψ.norm.mono' ((hp.measurable.comp measurable_snd).mul (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable
    filter_upwards with p
    change ‖angularPhase ξ p.2 * (ψ p.1 p.2 : ℂ)‖ ≤ ‖ψ p.1 p.2‖
    rw [norm_mul, show ‖angularPhase ξ p.2‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_real]
  calc
    _ = ∫ ω, ∫ y, angularPhase ξ y * (ψ ω y : ℂ) ∂volume ∂P := by
      apply integral_congr_ae
      filter_upwards [h1] with ω hω
      rw [hω, one_smul]
      rfl
    _ = ∫ y, ∫ ω, angularPhase ξ y * (ψ ω y : ℂ) ∂P := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_const_mul, integral_complex_ofReal]
      have hmean : (∫ ω, ψ ω y ∂P) = waveKernel r (x-y) := by
        rw [integral_congr_ae ((hrep y).trans (Lp.coeFn_smul _ _))]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [integral_const_mul, solution_value_mean hu hs hT, mul_one]
      rw [hmean]
      rfl

/-- For all interior times, including time zero, the instantaneous product cannot be
realized in L²(Ω;ℋ) when H ≤ 0. -/
theorem IsSkorokhodSolutionOn.no_instantaneousWave_representative
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H ≤ 0) {s t : ℝ} (hs : 0 ≤ s)
    (hT : ENNReal.ofReal s < T) (hst : s < t) (x : ℝ) :
    ¬ ∃ V : Lp (spectralSpace H) 2 P,
      RepresentsConvolution (fun y => waveKernel (t-s) (x-y) • u.value s y) V := by
  rintro ⟨V, hv⟩
  have hm := (Lp.memLp (∫ ω, V ω ∂P).val).ae_eq
    (hu.instantaneousWave_spectral_mean hs hT (sub_pos.mpr hst) x hv)
  exact (not_lt_of_ge hH) ((instantaneousWave_memLp_iff (by linarith : H < 1/2)
    (sub_pos.mpr hst) x).mp hm)

end WXZ
