import WXZ.PhysicalCandidateField
import WXZ.ConvolutionFubini

/-! The samplewise spatial convolution of the physical chaos candidate. These
identifications precede the comparison with its spectral vector coefficients. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem norm_integral_l2_bound {E : Type*} [NormedAddCommGroup E] (u : Lp E 2 P) :
    (∫ ω, ‖u ω‖ ∂P) ≤ ‖u‖ := by
  have hi := (Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have he := ofReal_integral_norm_eq_lintegral_enorm hi
  rw [← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable] at he
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _)), he]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-- A jointly measurable representative of an L² family with an integrable norm envelope is jointly L¹. -/
theorem integrable_joint_rep {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {S : Type*} [MeasurableSpace S] {ν : Measure S}
    (F : S → Lp E 2 P) (g : S × Ω → E) (hg : Measurable g)
    (rep : ∀ s, (fun ω => g (s,ω)) =ᵐ[P] F s)
    {b : S → ℝ} (hb : Integrable b ν) (bound : ∀ᵐ s ∂ν, ‖F s‖ ≤ b s) :
    Integrable g (ν.prod P) := by
  apply (integrable_prod_iff hg.aestronglyMeasurable).2
  refine ⟨.of_forall fun s => (((Lp.memLp (F s)).ae_eq (rep s).symm).integrable (by norm_num)), ?_⟩
  apply hb.mono' (hg.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
  filter_upwards [bound] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hnorm : (fun ω => ‖g (s,ω)‖) =ᵐ[P] (fun ω => ‖F s ω‖) :=
    (rep s).mono (fun _ he => congrArg norm he)
  exact (integral_congr_ae hnorm).trans_le ((norm_integral_l2_bound _).trans hs)

/-- Integrating a jointly measurable sample representative of an L¹ family
of L² random variables gives a representative of the Bochner integral. -/
theorem ae_integral_l2_rep {𝕜 : Type*} [RCLike 𝕜] {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    (F : S → Lp 𝕜 2 P) (hF : Integrable F ν) (g : S × Ω → 𝕜) (hg : Measurable g)
    (rep : ∀ s, (fun ω => g (s,ω)) =ᵐ[P] F s) :
    (fun ω => ∫ s, g (s,ω) ∂ν) =ᵐ[P] ⇑(∫ s, F s ∂ν) := by
  have hi := integrable_joint_rep F g hg rep hF.norm (.of_forall fun _ => le_rfl)
  apply hi.integral_prod_right.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num))
  intro A hA hfin
  let Z := indicatorConstLp (μ := P) 2 hA hfin.ne (1:𝕜)
  calc
    _ = ∫ s, ∫ ω in A, g (s,ω) ∂P ∂ν :=
      (integral_integral_swap (f := fun s ω => g (s,ω)) (hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm
    _ = ∫ s, inner 𝕜 Z (F s) ∂ν := by
      apply integral_congr_ae
      filter_upwards with s
      rw [show inner 𝕜 Z (F s) = _ from L2.inner_indicatorConstLp_one hA hfin.ne (F s)]
      exact integral_congr_ae (ae_restrict_of_ae (rep s))
    _ = _ := (integral_inner hF Z).trans (L2.inner_indicatorConstLp_one hA hfin.ne _)

/-- The time integral defining the convolution, evaluated directly on samples. -/
def sampleWaveConvolution (u : SquareIntegrableField P) (t x : ℝ) (ω : Ω) (y : ℝ) : ℝ :=
  ∫ s in Ioc 0 t, waveKernel (t-s) (x-y) * u.sample s y ω

private theorem wave_section_measurable (t x : ℝ) :
    Measurable (fun p : ℝ × ℝ => waveKernel (t-p.1) (x-p.2)) := by
  have h₁ : Measurable (fun p : ℝ × ℝ => t-p.1) := measurable_const.sub measurable_fst
  have h₂ : Measurable (fun p : ℝ × ℝ => x-p.2) := measurable_const.sub measurable_snd
  exact measurable_const.indicator ((measurableSet_lt h₁.neg h₂).inter (measurableSet_lt h₂ h₁))

omit [IsProbabilityMeasure P] in
theorem measurable_sampleWaveConvolution {u : SquareIntegrableField P}
    (hu : Measurable (fun p : (ℝ × ℝ) × Ω => u.sample p.1.1 p.1.2 p.2)) (t x : ℝ) :
    Measurable (Function.uncurry (sampleWaveConvolution u t x)) := by
  let f := fun p : (Ω × ℝ) × ℝ => waveKernel (t-p.2) (x-p.1.2) * u.sample p.2 p.1.2 p.1.1
  have h : Measurable f :=
    ((wave_section_measurable t x).comp ((measurable_snd).prodMk measurable_fst.snd)).mul
      (hu.comp ((measurable_snd.prodMk measurable_fst.snd).prodMk measurable_fst.fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 t))).measurable

theorem sampleWaveConvolution_ae {u : SquareIntegrableField P}
    (hu : Measurable (fun p : (ℝ × ℝ) × Ω => u.sample p.1.1 p.1.2 p.2)) (t x y : ℝ)
    (hi : IntegrableOn (fun s => waveKernel (t-s) (x-y) • u.value s y) (Ioc 0 t)) :
    (fun ω => sampleWaveConvolution u t x ω y) =ᵐ[P] physicalConvolution u t x y := by
  apply ae_integral_l2_rep _ hi (fun p : ℝ × Ω => waveKernel (t-p.1) (x-y) * u.sample p.1 y p.2)
  · exact ((wave_section_measurable t x).comp (measurable_fst.prodMk measurable_const)).mul
      (hu.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  · intro s
    filter_upwards [Lp.coeFn_smul (waveKernel (t-s) (x-y)) (u.value s y), (u.memLp s y).coeFn_toLp]
      with ω h₁ h₂
    change (u.value s y) ω = u.sample s y ω at h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

omit [IsProbabilityMeasure P] in
/-- A bound on the finite wave cone controls the time convolution. -/
theorem physicalConvolution_cone_envelope {u : SquareIntegrableField P} (t x : ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ s ∈ Ioc 0 t, ∀ y ∈ Icc (x-t) (x+t), ‖u.value s y‖ ≤ C) (y : ℝ) :
    ‖physicalConvolution u t x y‖ ≤
      (Icc (x-t) (x+t)).indicator (fun _ => C * volume.real (Ioc 0 t)) y := by
  let B := C * volume.real (Ioc 0 t)
  let b := (Icc (x-t) (x+t)).indicator (fun _ : ℝ => B)
  change _ ≤ b y
  by_cases hy : y ∈ Icc (x-t) (x+t)
  · rw [show b y = B from indicator_of_mem hy _]
    apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    intro s hs
    by_cases hin : x-y ∈ Ioo (-(t-s)) (t-s)
    · simp only [waveKernel, indicator_of_mem hin, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [hb s hs y hy, norm_nonneg (u.value s y)]
    · simpa only [waveKernel, indicator_of_notMem hin, zero_smul, norm_zero] using hc
  · simp [b, indicator_of_notMem hy, physicalConvolution_outside hy]

omit [IsProbabilityMeasure P] in
/-- The L² cone envelope of the convolution uses only the norm bound on
the time strip. -/
theorem physicalConvolution_strip_envelope {u : SquareIntegrableField P} (t x : ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ s ∈ Ioc 0 t, ∀ y, ‖u.value s y‖ ≤ C) (y : ℝ) :
    ‖physicalConvolution u t x y‖ ≤
      (Icc (x-t) (x+t)).indicator (fun _ => C * volume.real (Ioc 0 t)) y :=
  physicalConvolution_cone_envelope t x hc (fun s hs y _ => hb s hs y) y

/-- The sample convolution is spatially integrable almost surely. The finite
wave cone and the local rectangle bound also give joint probability-space × space L¹. -/
theorem integrable_sampleWaveConvolution_on_cone {u : SquareIntegrableField P}
    (hu : Measurable (fun p : (ℝ × ℝ) × Ω => u.sample p.1.1 p.1.2 p.2)) (t x : ℝ)
    (hi : ∀ y, IntegrableOn (fun s => waveKernel (t-s) (x-y) • u.value s y) (Ioc 0 t))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ s ∈ Ioc 0 t, ∀ y ∈ Icc (x-t) (x+t), ‖u.value s y‖ ≤ C) :
    Integrable (Function.uncurry (sampleWaveConvolution u t x)) (P.prod volume) := by
  let B := C * volume.real (Ioc 0 t)
  let b := (Icc (x-t) (x+t)).indicator (fun _ : ℝ => B)
  have hbInt : Integrable b := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const measure_Icc_lt_top.ne)
  have rep := sampleWaveConvolution_ae hu t x
  have hbound := physicalConvolution_cone_envelope (u := u) t x hc hb
  exact (integrable_joint_rep (physicalConvolution u t x)
    (fun p : ℝ × Ω => sampleWaveConvolution u t x p.2 p.1)
    ((measurable_sampleWaveConvolution hu t x).comp measurable_swap)
    (fun y => rep y (hi y)) hbInt (.of_forall hbound)).swap

/-- The sample convolution is spatially integrable almost surely. The finite
wave cone and the strip bound also give joint probability-space × space L¹. -/
theorem integrable_sampleWaveConvolution {u : SquareIntegrableField P}
    (hu : Measurable (fun p : (ℝ × ℝ) × Ω => u.sample p.1.1 p.1.2 p.2)) (t x : ℝ)
    (hi : ∀ y, IntegrableOn (fun s => waveKernel (t-s) (x-y) • u.value s y) (Ioc 0 t))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ s ∈ Ioc 0 t, ∀ y, ‖u.value s y‖ ≤ C) :
    Integrable (Function.uncurry (sampleWaveConvolution u t x)) (P.prod volume) :=
  integrable_sampleWaveConvolution_on_cone hu t x hi hc (fun s hs y _ => hb s hs y)

/-- The physical chaos candidate supplies the very same joint sample
representative to the spatial Fourier transform for every section y. -/
theorem physicalCandidateField_convolution_rep {H : ℝ} (W : SpatialGaussianField H P)
    (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) (t x : ℝ) :
    let u := physicalCandidateField W hlo hhi
    let ψ := sampleWaveConvolution u t x
    Measurable (Function.uncurry ψ) ∧
    (∀ y, (fun ω => ψ ω y) =ᵐ[P] physicalConvolution u t x y) ∧
    Integrable (Function.uncurry ψ) (P.prod volume) ∧ ∀ᵐ ω ∂P, Integrable (ψ ω) := by
  have hj := physicalCandidateField_joint W hlo hhi
  have hi := physicalCandidateField_time_integrable W hlo hhi t x
  obtain ⟨C,hC,hb⟩ := physicalCandidateField_strip_bound W hlo hhi t
  have he := integrable_sampleWaveConvolution hj t x hi hC (fun s hs y => hb s hs.2 y)
  exact ⟨measurable_sampleWaveConvolution hj t x, fun y => sampleWaveConvolution_ae hj t x y (hi y),
    he, he.prod_right_ae⟩

/-- For the chaos candidate the existence of a representative reduces to a
single Fourier identity for its explicitly time-integrated sample. -/
theorem physicalCandidateField_representsConvolution_iff {H : ℝ} (W : SpatialGaussianField H P)
    (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) (t x : ℝ) (v : Lp (spectralSpace H) 2 P) :
    let u := physicalCandidateField W hlo hhi
    RepresentsConvolution (physicalConvolution u t x) v ↔ ∀ᵐ ω ∂P, ∀ᵐ ξ ∂spectralMeasure H,
      (v ω).val ξ = fourierPositive (fun y => (sampleWaveConvolution u t x ω y : ℂ)) ξ := by
  let u := physicalCandidateField W hlo hhi
  let ψ := sampleWaveConvolution u t x
  obtain ⟨hmeas, hrep, _, hInt⟩ := physicalCandidateField_convolution_rep W hlo hhi t x
  constructor
  · rintro ⟨f, hf, hfs, hfv⟩
    have he : ∀ᵐ ω ∂P, f ω =ᵐ[volume] ψ ω := by
      apply (Measure.ae_ae_comm (p := fun ω y => f ω y = ψ ω y) (measurableSet_eq_fun hf hmeas)).mpr
      exact .of_forall fun y => (hfs y).trans (hrep y).symm
    filter_upwards [hfv, he] with ω hω hψ
    filter_upwards [hω.2] with ξ hξ
    rw [hξ]
    apply integral_congr_ae
    filter_upwards [hψ] with y hy
    rw [hy]
  · intro he
    exact ⟨ψ, hmeas, hrep, hInt.and he⟩

private def coneTriangle (t x y : ℝ) : ℝ := max (t - |x-y|) 0 / 2

private theorem physicalOrderedKernel_one (t x : ℝ) (y : Fin 1 → ℝ) :
    physicalOrderedKernel 1 t x y = coneTriangle t x (y 0) := by
  change (∫ s in Ioc 0 t, waveKernel (t-s) (x-y 0) * 1) = _
  simpa only [mul_one, coneTriangle] using integrated_waveKernel t (x-y 0)

private theorem coneTriangle_fourier_eq (t x ξ : ℝ) :
    spatialFourier (physicalOrderedKernel 1 t x) (fun _ => ξ) =
      fourierPositive (fun y => (coneTriangle t x y : ℂ)) ξ := by
  let f (y : ℝ) := Complex.exp ((ξ*y : ℝ) * Complex.I) * (coneTriangle t x y : ℂ)
  change (∫ y : Fin 1 → ℝ, spatialPhase (fun _ => ξ) y * (physicalOrderedKernel 1 t x y : ℂ)) = ∫ y, f y
  rw [← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' f]
  apply integral_congr_ae
  filter_upwards with y
  simp only [physicalOrderedKernel_one, spatialPhase, Fin.sum_univ_one, f]
  rfl

/-- For the constant zeroth chaos the spectral vector of the physical
convolution is deterministic. Its representative is the actual Fourier
transform of the first physical wave kernel. -/
theorem constantInput_representsConvolution {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (ht : 0 ≤ t) (x : ℝ) {u : SquareIntegrableField P} (hu : ∀ s y, u.value s y = unitField P) :
    ∃ d : spectralSpace H, ∃ v : Lp (spectralSpace H) 2 P,
      (⇑v =ᵐ[P] fun _ => d) ∧
      (⇑d.val =ᵐ[spectralMeasure H] fun ξ => spatialFourier (physicalOrderedKernel 1 t x) (fun _ => ξ)) ∧
      RepresentsConvolution (physicalConvolution u t x) v := by
  let F (ξ : ℝ) := spatialFourier (physicalOrderedKernel 1 t x) (fun _ => ξ)
  have hf : MemLp F 2 (spectralMeasure H) :=
    (physicalOrderedFourier_memLp hlo hhi ht 1 x).comp_measurePreserving
      (measurePreserving_funUnique (spectralMeasure H) (Fin 1)).symm
  let U := hf.toLp F
  have hU : ⇑U =ᵐ[spectralMeasure H] F := hf.coeFn_toLp
  have hd : U ∈ spectralSpace H := by
    apply (mem_spectralSpace_iff_hermitian hhi U).2
    filter_upwards [hU, hU.comp_tendsto (spectral_neg_preserving H).quasiMeasurePreserving.tendsto_ae]
      with ξ h₁ h₂
    exact h₂.trans ((spatialFourier_neg (physicalOrderedKernel 1 t x) (fun _ => ξ)).trans
      (congrArg (starRingEnd ℂ) h₁.symm))
  let d : spectralSpace H := ⟨U,hd⟩
  let v := (memLp_const (μ := P) (p := 2) d).toLp (fun _ => d)
  have hv : ⇑v =ᵐ[P] fun _ => d := (memLp_const (μ := P) (p := 2) d).coeFn_toLp
  refine ⟨d, v, hv, hU, (fun _ => coneTriangle t x), ?_, ?_, ?_⟩
  · unfold Function.uncurry coneTriangle
    fun_prop
  · intro y
    have e : physicalConvolution u t x y = coneTriangle t x y • unitField P := by
      simp only [physicalConvolution, hu, integral_smul_const, integrated_waveKernel, coneTriangle]
    rw [e]
    have one : ⇑(unitField P) =ᵐ[P] fun _ => (1:ℝ) := (memLp_const (μ := P) (p := 2) (1:ℝ)).coeFn_toLp
    filter_upwards [Lp.coeFn_smul (coneTriangle t x y) (unitField P), one] with ω he ho
    simp [he, ho]
  · have htri : Integrable (coneTriangle t x) := by
      have h := (volume_preserving_funUnique (Fin 1) ℝ).symm.integrable_comp_of_integrable
        (physicalOrderedKernel_integrable 1 ht x)
      convert h using 1
      funext y
      change coneTriangle t x y = physicalOrderedKernel 1 t x ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm y)
      rw [physicalOrderedKernel_one]
      rfl
    filter_upwards [hv] with ω hω
    refine ⟨htri, ?_⟩
    rw [hω]
    exact hU.trans (.of_forall fun ξ => coneTriangle_fourier_eq t x ξ)

end WXZ
