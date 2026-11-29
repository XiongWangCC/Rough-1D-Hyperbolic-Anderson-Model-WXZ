import WXZ.PhysicalConvolutionIdentification
import WXZ.PhysicalChaosContinuity
import WXZ.PhysicalConvolutionFourier
import WXZ.PhysicalConvolutionPairing

/-! Testing the finite wave convolution against a diagonal chaos direction
commutes with the physical Fourier recursion. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

variable {H : ℝ} {n : ℕ}
private abbrev freqMeasure (H : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => spectralMeasure H)

/-- Every scalar symmetric spectral kernel pairs real-valuedly against a diagonal kernel. -/
theorem diagonal_kernel_complex_inner (hH : H < cap) (h : spectralSpace H) (f : symmetricSpectralPower H n) :
    inner ℂ (spectralDiagonalTensor n h).val f.val = (inner ℝ (spectralDiagonalTensor n h) f : ℂ) := by
  let d := spectralDiagonalTensor n h
  let A := ((innerSL ℂ d.val).restrictScalars ℝ).comp (symmetricSpectralPower H n).subtypeL
  let B := Complex.ofRealCLM.comp (innerSL ℝ d)
  have eq : A = B := by
    apply ContinuousLinearMap.ext_on (s := Set.range (spectralDiagonalTensor (H := H) n))
    · rw [Submodule.dense_iff_topologicalClosure_eq_top, symmetricSpectralPower_dense]
    · rintro _ ⟨k, rfl⟩
      change inner ℂ (spectralPureTensor (fun _ : Fin n => h)) (spectralPureTensor (fun _ => k)) =
        (inner ℝ (spectralDiagonalTensor n h) (spectralDiagonalTensor n k) : ℂ)
      simp [spectralPureTensor_complex_inner, spectral_complex_inner hH, spectralDiagonalTensor_inner hH]
  exact DFunLike.congr_fun eq f

private theorem contraction_l1 {α : Type*} [MeasurableSpace α] {μ : Measure α} (d f : Lp ℂ 2 μ) :
    ∫ q, ‖d q‖ * ‖f q‖ ∂μ ≤ ‖d‖ * ‖f‖ := by
  let A := (Lp.memLp d).norm.toLp _
  let B := (Lp.memLp f).norm.toLp _
  have he : (∫ q, ‖d q‖ * ‖f q‖ ∂μ) = inner ℝ A B := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp d).norm.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with q hq hk
    simp only [Real.inner_apply, A, B, hq, hk]
  rw [he]
  apply (real_inner_le_norm A B).trans_eq
  congr 1 <;> rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp _).aestronglyMeasurable, Lp.norm_def]

private abbrev spatialInput (n : ℕ) (s z : ℝ) (q : Fin n → ℝ) :=
  spatialFourier (physicalSymmetricKernel n s z) q

private theorem measurable_spatialInput (n : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => spatialInput n p.1.2 p.1.1 p.2) := by
  simp_rw [spatialInput, spatialFourier_physicalSymmetricKernel]
  have hm := (measurable_symmetrizedSpectralKernel n).comp
    (show Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => (p.1.2,p.2)) by fun_prop)
  have hp : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => angularPhase (∑ i, p.2 i) p.1.1) := by
    unfold angularPhase
    fun_prop
  exact hp.mul hm

private theorem wave_norm_bound (r x : ℝ) : ‖waveKernel r x‖ ≤ 1 := by
  by_cases hh : x ∈ Ioo (-r) r
  · rw [waveKernel, indicator_of_mem hh]; norm_num
  · rw [waveKernel, indicator_of_notMem hh]; norm_num

private theorem wave_box_integral
    (t x : ℝ) (a : ℝ → ℂ) (F : ℝ → ℝ → ℂ) :
    (∫ z : ℝ, a z * ∫ s in Ioc 0 t, (waveKernel (t-s) (x-z) : ℂ) * F z s) =
      ∫ z in Icc (x-t) (x+t), a z * ∫ s in Ioc 0 t, (waveKernel (t-s) (x-z) : ℂ) * F z s := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Icc (x-t) (x+t)
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    have he : (∫ s in Ioc 0 t, (waveKernel (t-s) (x-z) : ℂ) * F z s) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      have hh : x-z ∉ Ioo (-(t-s)) (t-s) := by
        intro hh
        apply hz
        constructor <;> linarith [hh.1, hh.2, hs.1]
      simp only [waveKernel, indicator_of_notMem hh, Complex.ofReal_zero, zero_mul]
    rw [he, mul_zero]

private theorem spatialInput_integrable_tested {t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (x η : ℝ) (d : KernelL2 (Fin n) (spectralMeasure H)) :
    Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ) =>
      starRingEnd ℂ (d p.2) * (angularPhase η p.1.1 * ((waveKernel (t-p.1.2) (x-p.1.1) : ℂ) *
        spatialInput n p.1.2 p.1.1 p.2)))
      (((volume.restrict (Icc (x-t) (x+t))).prod (volume.restrict (Ioc 0 t))).prod (freqMeasure H n)) := by
  let U := Icc (x-t) (x+t)
  let J := Ioc 0 t
  let κ := (volume.restrict U).prod (volume.restrict J)
  let E := fun s z => physicalSymmetricTensor hlo hhi (s : ℝ≥0).2 n z
  have hc : Continuous (fun p : ℝ≥0 × ℝ => E p.1 p.2) := continuous_physicalSymmetricTensor hlo hhi n
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ≥0)) (b := ⟨t,ht⟩)).prod (isCompact_Icc (a := x-t) (b := x+t))).exists_bound_of_continuousOn hc.continuousOn
  let A := fun (p : ℝ × ℝ) (q : Fin n → ℝ) => starRingEnd ℂ (d q) *
    (angularPhase η p.1 * ((waveKernel (t-p.2) (x-p.1) : ℂ) * spatialInput n p.2 p.1 q))
  have hw : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => waveKernel (t-p.1.2) (x-p.1.1)) := by
    have h₁ : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => t-p.1.2) := by fun_prop
    have h₂ : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => x-p.1.1) := by fun_prop
    exact measurable_const.indicator ((measurableSet_lt h₁.neg h₂).inter (measurableSet_lt h₂ h₁))
  have hm : Measurable (Function.uncurry A) := by
    exact (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable d).measurable.comp measurable_snd)).mul
      ((show Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => angularPhase η p.1.1) by unfold angularPhase; fun_prop).mul
        ((Complex.measurable_ofReal.comp hw).mul (measurable_spatialInput n)))
  have hmem : ∀ᵐ p ∂κ, p.1 ∈ U ∧ p.2 ∈ J := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst |>.inter
      (measurableSet_Ioc.preimage measurable_snd))).mpr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact ⟨hz,hs⟩
  have bnd (p : ℝ × ℝ) (hz : p.1 ∈ U) (hs : p.2 ∈ J) :
      Integrable (A p) (freqMeasure H n) ∧ (∫ q, ‖A p q‖ ∂freqMeasure H n) ≤ ‖d‖ * B := by
    let a := E ⟨p.2,hs.1.le⟩ p.1
    have hr := physicalSymmetricTensor_ae hlo hhi hs.1.le n p.1
    have hb : ∀ᵐ q ∂freqMeasure H n, ‖A p q‖ ≤ ‖d q‖ * ‖a.val q‖ := by
      filter_upwards [hr] with q hq
      simp only [A, norm_mul, Complex.norm_conj, Complex.norm_real,
        show ‖angularPhase η p.1‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
      change _ ≤ ‖d q‖ * ‖(physicalSymmetricTensor hlo hhi hs.1.le n p.1).val q‖
      rw [hq]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_of_le_one_left (norm_nonneg _) (wave_norm_bound _ _)
    have hi := (Lp.memLp d).norm.integrable_mul (Lp.memLp a.val).norm
    have hai : Integrable (A p) (freqMeasure H n) := hi.mono' (hm.of_uncurry_left.aestronglyMeasurable) hb
    refine ⟨hai, (integral_mono_ae hai.norm hi hb).trans ((contraction_l1 d a.val).trans ?_)⟩
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact hB (⟨p.2,hs.1.le⟩,p.1) ⟨⟨by positivity, hs.2⟩, hz⟩
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨hmem.mono (fun p hp => (bnd p hp.1 hp.2).1), ?_⟩
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simp [U]⟩
  let : IsFiniteMeasure (volume.restrict J) := ⟨by simp [J]⟩
  apply (integrable_const (μ := κ) (‖d‖ * B)).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hmem] with p hp
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (bnd p hp.1 hp.2).2

private theorem spectral_snoc_ae {G K : (Fin (n+1) → ℝ) → ℂ}
    (he : G =ᵐ[freqMeasure H (n+1)] K) :
    ∀ᵐ η ∂spectralMeasure H, (fun q : Fin n → ℝ => G (Fin.snoc q η)) =ᵐ[freqMeasure H n]
      fun q => K (Fin.snoc q η) := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spectralMeasure H) (Fin.last n)).symm.quasiMeasurePreserving.tendsto_ae he)
  refine Measure.ae_ae_of_ae_prod (p := fun p : ℝ × (Fin n → ℝ) => G (Fin.snoc p.2 p.1) = K (Fin.snoc p.2 p.1)) ?_
  change ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(spectralMeasure H).prod (freqMeasure H n),
    G ((MeasurableEquiv.piFinSuccAbove _ _).symm p) = K ((MeasurableEquiv.piFinSuccAbove _ _).symm p) at h
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last'] using h

private theorem tested_output_fubini {t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (x η : ℝ) (d : KernelL2 (Fin n) (spectralMeasure H)) :
    (∫ q, starRingEnd ℂ (d q) * (∫ z : ℝ, angularPhase η z * ∫ s in Ioc 0 t,
      (waveKernel (t-s) (x-z) : ℂ) * spatialInput n s z q) ∂freqMeasure H n) =
    ∫ z : ℝ, angularPhase η z * ∫ s in Ioc 0 t, (waveKernel (t-s) (x-z) : ℂ) *
      (∫ q, starRingEnd ℂ (d q) * spatialInput n s z q ∂freqMeasure H n) := by
  let μ := freqMeasure H n
  let ν := volume.restrict (Icc (x-t) (x+t))
  let τ := volume.restrict (Ioc 0 t)
  let A := fun (p : ℝ × ℝ) (q : Fin n → ℝ) => starRingEnd ℂ (d q) * (angularPhase η p.1 *
    ((waveKernel (t-p.2) (x-p.1) : ℂ) * spatialInput n p.2 p.1 q))
  have hi : Integrable (Function.uncurry A) ((ν.prod τ).prod μ) :=
    spatialInput_integrable_tested hlo hhi ht x η d
  simp_rw [wave_box_integral t x]
  calc
    _ = ∫ q, (∫ p, A p q ∂ν.prod τ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hi.prod_left_ae] with q hq
      rw [integral_prod (fun p => A p q) hq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [← integral_const_mul, ← integral_const_mul]
    _ = ∫ p, (∫ q, A p q ∂μ) ∂ν.prod τ := (integral_integral_swap hi).symm
    _ = _ := by
      rw [integral_prod (fun p => ∫ q, A p q ∂μ) hi.integral_prod_left]
      apply integral_congr_ae
      filter_upwards with z
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      dsimp [A]
      ring

/-- The contraction of a partial physical kernel at the output frequency with a
diagonal input test, computed entirely from the preceding scalar physical kernels. -/
theorem physicalPartialCoefficient_contraction {t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (x : ℝ) (h : spectralSpace H) (n : ℕ) :
    ∀ᵐ η ∂spectralMeasure H,
      (∫ q, starRingEnd ℂ ((spectralDiagonalTensor n h).val q) *
        (physicalPartialCoefficient hlo hhi ht n x).val (Fin.snoc q η) ∂freqMeasure H n) =
      fourierPositive (fun z => ∫ s in Ioc 0 t, (waveKernel (t-s) (x-z) : ℂ) *
        (inner ℝ (spectralDiagonalTensor n h) (physicalSymmetricTensor hlo hhi s.toNNReal.2 n z) : ℂ)) η := by
  let d := (spectralDiagonalTensor n h).val
  filter_upwards [spectral_snoc_ae (physicalPartialCoefficient_fourier_recursion hlo hhi ht n x)] with η hη
  have he (s z : ℝ) (hs : 0 ≤ s) : (∫ q, starRingEnd ℂ (d q) * spatialInput n s z q ∂freqMeasure H n) =
      (inner ℝ (spectralDiagonalTensor n h) (physicalSymmetricTensor hlo hhi s.toNNReal.2 n z) : ℂ) := by
    rw [← diagonal_kernel_complex_inner hhi, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalSymmetricTensor_ae hlo hhi s.toNNReal.2 n z] with q hq
    have hq' := hq.trans (congrArg (fun t' : ℝ => spatialInput n t' z q) (Real.coe_toNNReal s hs))
    rw [hq']
    exact mul_comm _ _
  calc
    _ = ∫ q, starRingEnd ℂ (d q) * (∫ z : ℝ, angularPhase η z * ∫ s in Ioc 0 t,
        (waveKernel (t-s) (x-z) : ℂ) * spatialInput n s z q) ∂freqMeasure H n := by
      apply integral_congr_ae
      filter_upwards [hη] with q hq
      rw [hq, Fin.snoc_last, Fin.init_snoc]
    _ = _ := by
      rw [tested_output_fubini hlo hhi ht x η d, fourierPositive]
      apply integral_congr_ae
      filter_upwards with z
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact congrArg (fun v : ℂ => (waveKernel (t-s) (x-z) : ℂ) * v) (he s z hs.1.le)

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

private theorem wick_candidate_value (s z : ℝ) (h : spectralSpace H) (n : ℕ) :
    inner ℝ (wickPowerLp W h n) ((physicalCandidateField W hlo hhi).value s z) = (n.factorial : ℝ) *
      inner ℝ (spectralDiagonalTensor n h) (physicalSymmetricTensor hlo hhi s.toNNReal.2 n z) := by
  rw [physicalCandidateField_value, ← spectralWienerIto_diagonal W hhi n h]
  exact spectralWienerIto_expansion_pairing W hhi (physicalChaosTerm_hasSum W hlo hhi s.toNNReal z) n _

/-- For every Wick test on the actual noise, the Fourier transform of the
sample wave convolution has the same tested spectral representative as the
partial-kernel vector chaos candidate. -/
theorem physicalCandidateField_wick_fourier_eq_vectorMoment (t : ℝ≥0) (x : ℝ) (h : spectralSpace H) (n : ℕ) :
    ∀ᵐ η ∂spectralMeasure H,
      (∫ ω, (wickPowerLp W h n ω : ℂ) * fourierPositive (fun y =>
        (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) η ∂P) =
      (physicalVectorWickMoment W hlo hhi n t x h).val η := by
  filter_upwards [physicalVectorWickMoment_ae W hlo hhi n t x h,
    physicalPartialCoefficient_contraction hlo hhi t.2 x h n] with η hv hc
  rw [physicalCandidateField_weighted_fourier, hv, hc]
  unfold fourierPositive
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [physicalConvolution, ← integral_inner (𝕜 := ℝ) (physicalCandidateField_time_integrable W hlo hhi t x z),
    ← integral_complex_ofReal, mul_left_comm (n.factorial : ℂ)]
  apply congrArg (Complex.exp (((η*z : ℝ) : ℂ) * Complex.I) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp only [real_inner_smul_right, wick_candidate_value, Complex.ofReal_mul, Complex.ofReal_natCast]
  ac_rfl

end Stochastic
end WXZ
