import WXZ.PhysicalConvolutionKernels

/-! At every angular frequency the Fourier transform of the actual sample
convolution is in L², and one may commute it with any L² random test. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

private abbrev candidateConv (t x : ℝ) : ℝ → Lp ℝ 2 P :=
  physicalConvolution (physicalCandidateField W hlo hhi) t x

set_option maxHeartbeats 650000 in
private theorem integrable_candidateConv (t x : ℝ) : Integrable (candidateConv W hlo hhi t x) := by
  let u := physicalCandidateField W hlo hhi
  let q (p : ℝ × ℝ) : ℝ≥0 × ℝ := (p.2.toNNReal,p.1)
  have hq : Measurable q := (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have hu : StronglyMeasurable (fun p : ℝ × ℝ => u.value p.2 p.1) := by
    have hv : (fun p : ℝ × ℝ => u.value p.2 p.1) =
        (fun z : ℝ≥0 × ℝ => physicalChaosCandidate W hlo hhi z.1 z.2) ∘ q :=
      funext fun p => physicalCandidateField_value W hlo hhi p.2 p.1
    rw [hv]
    exact (stronglyMeasurable_physicalChaosCandidate hlo hhi W).comp_measurable hq
  have hs : Measurable (fun p : ℝ × ℝ => t-p.2) := measurable_const.sub measurable_snd
  have hy : Measurable (fun p : ℝ × ℝ => x-p.1) := measurable_const.sub measurable_fst
  have hw : Measurable (fun p : ℝ × ℝ => waveKernel (t-p.2) (x-p.1)) :=
    measurable_const.indicator ((measurableSet_lt hs.neg hy).inter (measurableSet_lt hy hs))
  have hm : StronglyMeasurable (candidateConv W hlo hhi t x) :=
    (hw.stronglyMeasurable.smul hu).integral_prod_right' (ν := volume.restrict (Ioc 0 t))
  obtain ⟨C,hC,hb⟩ := physicalCandidateField_strip_bound W hlo hhi t
  have hi : Integrable ((Icc (x-t) (x+t)).indicator (fun _ : ℝ => C * volume.real (Ioc 0 t))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  exact hi.mono' hm.aestronglyMeasurable (.of_forall (physicalConvolution_strip_envelope t x hC
    (fun s hs y => hb s hs.2 y)))

private abbrev complexConv (t x y : ℝ) : Lp ℂ 2 P :=
  Complex.ofRealCLM.compLp (candidateConv W hlo hhi t x y)

private theorem integrable_phase_complexConv (t x ξ : ℝ) :
    Integrable (fun y => angularPhase ξ y • complexConv W hlo hhi t x y) := by
  have hi : Integrable (complexConv W hlo hhi t x) :=
    (Complex.ofRealCLM.compLpL 2 P).integrable_comp (integrable_candidateConv W hlo hhi t x)
  have hm : Continuous (fun y : ℝ => angularPhase ξ y) := by unfold angularPhase; fun_prop
  exact hi.bdd_smul 1 hm.aestronglyMeasurable
    (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- The Fourier integral of the physical convolution as a complex L² random variable. -/
def physicalConvolutionFourierL2 (t x ξ : ℝ) : Lp ℂ 2 P :=
  ∫ y, angularPhase ξ y • complexConv W hlo hhi t x y

/-- The pathwise Fourier integral realizes the L² Fourier class at every frequency. -/
theorem physicalConvolutionFourierL2_ae (t x ξ : ℝ) :
    ⇑(physicalConvolutionFourierL2 W hlo hhi t x ξ) =ᵐ[P] fun ω => fourierPositive
      (fun y => (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) ξ := by
  obtain ⟨hm,hr,_,_⟩ := physicalCandidateField_convolution_rep W hlo hhi t x
  let u := physicalCandidateField W hlo hhi
  let ψ := sampleWaveConvolution u t x
  let g := fun p : ℝ × Ω => angularPhase ξ p.1 * (ψ p.2 p.1 : ℂ)
  have hg : Measurable g :=
    (show Measurable (fun p : ℝ × Ω => angularPhase ξ p.1) by unfold angularPhase; fun_prop).mul
      (Complex.measurable_ofReal.comp (hm.comp measurable_swap))
  apply Filter.EventuallyEq.symm
  apply ae_integral_l2_rep _ (integrable_phase_complexConv W hlo hhi t x ξ) g hg
  intro y
  filter_upwards [hr y, Lp.coeFn_smul (angularPhase ξ y) (complexConv W hlo hhi t x y),
    Complex.ofRealCLM.coeFn_compLp (candidateConv W hlo hhi t x y)] with ω h₁ h₂ h₃
  change angularPhase ξ y * (ψ ω y : ℂ) = _
  rw [h₂, Pi.smul_apply, smul_eq_mul, show complexConv W hlo hhi t x y ω = _ from h₃]
  exact congrArg (fun z : ℝ => angularPhase ξ y * (z : ℂ)) h₁

theorem physicalConvolutionFourier_memLp (t x ξ : ℝ) :
    MemLp (fun ω => fourierPositive
      (fun y => (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) ξ) 2 P :=
  (Lp.memLp _).ae_eq (physicalConvolutionFourierL2_ae W hlo hhi t x ξ)

/-- Joint measurability of the samplewise Fourier integral in the sample and frequency. -/
theorem measurable_physicalConvolutionFourier (t x : ℝ) :
    Measurable (fun p : Ω × ℝ => fourierPositive (fun y =>
      (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x p.1 y : ℂ)) p.2) := by
  let ψ := sampleWaveConvolution (physicalCandidateField W hlo hhi) t x
  have hm := (physicalCandidateField_convolution_rep W hlo hhi t x).1
  have hψ : Measurable (fun q : (Ω × ℝ) × ℝ => ψ q.1.1 q.2) :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hf : Measurable (fun q : (Ω × ℝ) × ℝ =>
      angularPhase q.1.2 q.2 * (ψ q.1.1 q.2 : ℂ)) := by
    unfold angularPhase
    fun_prop
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem integral_mem_complete_submodule {S E : Type*} [MeasurableSpace S] {ν : Measure S}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (V : Submodule ℝ E) [CompleteSpace V]
    (f : S → E) (hf : ∀ s, f s ∈ V) : (∫ s, f s ∂ν) ∈ V := by
  let g (s : S) : V := ⟨f s, hf s⟩
  have e := V.subtypeₗᵢ.integral_comp_comm (μ := ν) g
  change (∫ s, f s ∂ν) = (↑(∫ s, g s ∂ν) : E) at e
  exact e ▸ (∫ s, g s ∂ν).property

/-- At each frequency the samplewise Fourier integral has a representative
measurable with respect to the sigma-algebra generated by the Gaussian field. -/
theorem physicalConvolutionFourier_noiseObservable (t x ξ : ℝ) :
    AEStronglyMeasurable[W.noiseSigma] (fun ω => fourierPositive
      (fun y => (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) ξ) P := by
  have hn (y : ℝ) : candidateConv W hlo hhi t x y ∈ NoiseL2 W := by
    apply integral_mem_complete_submodule (NoiseL2 W)
    intro s
    apply Submodule.smul_mem
    rw [physicalCandidateField_value]
    exact physicalChaosCandidate_mem_noiseL2 W hlo hhi _ _
  have hn' (y : ℝ) : AEStronglyMeasurable[W.noiseSigma] (complexConv W hlo hhi t x y) P :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (mem_lpMeas_iff_aestronglyMeasurable.mp (hn y))).congr
        (Filter.EventuallyEq.symm (Complex.ofRealCLM.coeFn_compLp (candidateConv W hlo hhi t x y)))
  let : Fact (W.noiseSigma ≤ ‹MeasurableSpace Ω›) := ⟨W.noiseSigma_le⟩
  have hF : physicalConvolutionFourierL2 W hlo hhi t x ξ ∈ lpMeas ℂ ℝ W.noiseSigma 2 P := by
    apply integral_mem_complete_submodule (lpMeas ℂ ℝ W.noiseSigma 2 P)
    intro y
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    apply ((hn' y).fun_const_smul (angularPhase ξ y)).congr
    exact Filter.EventuallyEq.symm (Lp.coeFn_smul (angularPhase ξ y) (complexConv W hlo hhi t x y))
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp hF).congr
    (physicalConvolutionFourierL2_ae W hlo hhi t x ξ)

/-- A common finite L² bound for all angular frequencies. -/
theorem physicalConvolutionFourierL2_bounded (t x : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ‖physicalConvolutionFourierL2 W hlo hhi t x ξ‖ ≤ B := by
  refine ⟨∫ y, ‖complexConv W hlo hhi t x y‖, integral_nonneg (fun _ => norm_nonneg _), fun ξ => ?_⟩
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y => by
    change ‖angularPhase ξ y • complexConv W hlo hhi t x y‖ = _
    rw [norm_smul, show ‖angularPhase ξ y‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]))

omit [IsProbabilityMeasure P] in
private theorem complexify_inner (Z Y : Lp ℝ 2 P) :
    inner ℂ (Complex.ofRealCLM.compLp Z) (Complex.ofRealCLM.compLp Y) = (inner ℝ Z Y : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp Z, Complex.ofRealCLM.coeFn_compLp Y] with ω hz hy
  simp [hz, hy, RCLike.inner_apply]

/-- The expectation weighted by any L² random variable commutes with the
spatial Fourier transform of the candidate convolution. -/
theorem physicalCandidateField_weighted_fourier (t x : ℝ) (Z : Lp ℝ 2 P) (ξ : ℝ) :
    (∫ ω, (Z ω : ℂ) * fourierPositive (fun y =>
      (sampleWaveConvolution (physicalCandidateField W hlo hhi) t x ω y : ℂ)) ξ ∂P) =
      fourierPositive (fun y =>
        (inner ℝ Z (physicalConvolution (physicalCandidateField W hlo hhi) t x y) : ℂ)) ξ := by
  let Zc := Complex.ofRealCLM.compLp Z
  calc
    _ = inner ℂ Zc (physicalConvolutionFourierL2 W hlo hhi t x ξ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [physicalConvolutionFourierL2_ae W hlo hhi t x ξ, Complex.ofRealCLM.coeFn_compLp Z]
        with ω hF hZ
      simp [Zc, hZ, hF, RCLike.inner_apply, mul_comm]
    _ = _ := by
      unfold physicalConvolutionFourierL2 fourierPositive
      rw [← integral_inner (integrable_phase_complexConv W hlo hhi t x ξ)]
      apply integral_congr_ae
      filter_upwards with y
      rw [inner_smul_right, show inner ℂ Zc (complexConv W hlo hhi t x y) = _ from complexify_inner _ _]
      rfl

end WXZ
