import WXZ.PhysicalConvolutionKernels
import WXZ.ChaosDivergenceCriterion
import WXZ.JointL2Sections

/-! The spatial Fourier transform of an arbitrary physical convolution in
the sense of Definition 2.3. All assertions are local to one finite wave cone. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The hypotheses used by the Fourier comparison at one point of a local
field. The spatial bound is required only inside its finite cone. -/
structure PhysicalConvolutionConditions (u : SquareIntegrableField P) (t x : ℝ) : Prop where
  joint : Measurable (fun p : (ℝ × ℝ) × Ω => u.sample p.1.1 p.1.2 p.2)
  time_integrable : ∀ y, IntegrableOn (fun s => waveKernel (t-s) (x-y) • u.value s y) (Ioc 0 t)
  cone_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc 0 t, ∀ y ∈ Icc (x-t) (x+t), ‖u.value s y‖ ≤ C

omit [IsProbabilityMeasure P] in
/-- Rectangle bounds and time integrability on a horizon supply exactly the
hypotheses needed at each positive time before that horizon. -/
theorem physicalConvolutionConditions_of_rectangles {T : ℝ≥0∞} {u : SquareIntegrableField P}
    (hj : Measurable (fun p : (ℝ × ℝ) × Ω => u.sample p.1.1 p.1.2 p.2))
    (hb : ∀ S R : ℝ, 0 ≤ S → ENNReal.ofReal S < T → 0 ≤ R →
      ∃ C : ℝ, ∀ s ∈ Icc 0 S, ∀ y ∈ Icc (-R) R, ‖u.value s y‖ ≤ C)
    (hI : ∀ t x y : ℝ, 0 < t → ENNReal.ofReal t < T →
      IntegrableOn (fun s => waveKernel (t-s) (x-y) • u.value s y) (Ioc 0 t))
    {t : ℝ} (ht : 0 < t) (hT : ENNReal.ofReal t < T) (x : ℝ) :
    PhysicalConvolutionConditions u t x := by
  obtain ⟨C, hC⟩ := hb t (|x|+t) ht.le hT (by positivity)
  refine ⟨hj, fun y => hI t x y ht hT, max C 0, le_max_right _ _, fun s hs y hy => ?_⟩
  exact (hC s ⟨hs.1.le, hs.2⟩ y (by constructor <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x])).trans
    (le_max_left _ _)

variable {u : SquareIntegrableField P} {t x : ℝ}

theorem PhysicalConvolutionConditions.sample_rep (hu : PhysicalConvolutionConditions u t x) :
    Measurable (Function.uncurry (sampleWaveConvolution u t x)) ∧
    (∀ y, (fun ω => sampleWaveConvolution u t x ω y) =ᵐ[P] physicalConvolution u t x y) ∧
    Integrable (Function.uncurry (sampleWaveConvolution u t x)) (P.prod volume) ∧
    ∀ᵐ ω ∂P, Integrable (sampleWaveConvolution u t x ω) := by
  obtain ⟨C,hC,hb⟩ := hu.cone_bound
  have hi := integrable_sampleWaveConvolution_on_cone hu.joint t x hu.time_integrable hC hb
  exact ⟨measurable_sampleWaveConvolution hu.joint t x,
    fun y => sampleWaveConvolution_ae hu.joint t x y (hu.time_integrable y), hi, hi.prod_right_ae⟩

/-- The positive angular spatial Fourier transform taken as a Bochner integral
in the complex random-variable L² space. -/
def bochnerPhysicalFourier (u : SquareIntegrableField P) (t x ξ : ℝ) : Lp ℂ 2 P :=
  ∫ y, angularPhase ξ y • Complex.ofRealCLM.compLp (physicalConvolution u t x y)

/-- A spectral vector represents an L²-valued frequency family if their
joint versions agree at almost every frequency and almost every sample. -/
def RepresentsBochnerFourier {H : ℝ} (K : ℝ → Lp ℂ 2 P) (v : Lp (spectralSpace H) 2 P) : Prop :=
  ∃ B : Ω × ℝ → ℂ, Measurable B ∧
    (∀ᵐ ξ ∂spectralMeasure H, (fun ω => B (ω,ξ)) =ᵐ[P] K ξ) ∧
    ∀ᵐ ω ∂P, (fun ξ => B (ω,ξ)) =ᵐ[spectralMeasure H] (v ω).val

/-- The compact wave cone and the joint sample representative give a genuine
spatial Bochner integral even when the ambient probability L² is nonseparable. -/
theorem PhysicalConvolutionConditions.integrable (hu : PhysicalConvolutionConditions u t x) :
    Integrable (physicalConvolution u t x) := by
  obtain ⟨C,hC,hb⟩ := hu.cone_bound
  have hi : Integrable ((Icc (x-t) (x+t)).indicator (fun _ : ℝ => C * volume.real (Ioc 0 t))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have hm := stronglyMeasurable_joint_real_l2_sections P (physicalConvolution u t x)
    (fun p : ℝ × Ω => sampleWaveConvolution u t x p.2 p.1) (hu.sample_rep.1.comp measurable_swap)
    (fun y => (hu.sample_rep.2.1 y).symm)
  exact hi.mono' hm.aestronglyMeasurable (.of_forall (physicalConvolution_cone_envelope t x hC hb))

omit [IsProbabilityMeasure P] in
private theorem integrable_physicalFourier_integrand {ξ : ℝ} (hi : Integrable (physicalConvolution u t x)) :
    Integrable (fun y => angularPhase ξ y • Complex.ofRealCLM.compLp (physicalConvolution u t x y)) := by
  have hc := (Complex.ofRealCLM.compLpL 2 P).integrable_comp hi
  have hm : Continuous (fun y : ℝ => angularPhase ξ y) := by unfold angularPhase; fun_prop
  exact hc.bdd_smul 1 hm.aestronglyMeasurable (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- At each frequency the ordinary sample Fourier integral represents the
Bochner Fourier transform, almost surely in the probability variable. -/
theorem PhysicalConvolutionConditions.fourier_ae (hu : PhysicalConvolutionConditions u t x) (ξ : ℝ) :
    (fun ω => fourierPositive (fun y => (sampleWaveConvolution u t x ω y : ℂ)) ξ) =ᵐ[P]
      bochnerPhysicalFourier u t x ξ := by
  let ψ := sampleWaveConvolution u t x
  let g (p : ℝ × Ω) := angularPhase ξ p.1 * (ψ p.2 p.1 : ℂ)
  have hg : Measurable g :=
    (show Measurable (fun p : ℝ × Ω => angularPhase ξ p.1) by unfold angularPhase; fun_prop).mul
      (Complex.measurable_ofReal.comp (hu.sample_rep.1.comp measurable_swap))
  apply ae_integral_l2_rep _ (integrable_physicalFourier_integrand hu.integrable) g hg
  intro y
  filter_upwards [hu.sample_rep.2.1 y, Lp.coeFn_smul (angularPhase ξ y) (Complex.ofRealCLM.compLp (physicalConvolution u t x y)),
    Complex.ofRealCLM.coeFn_compLp (physicalConvolution u t x y)] with ω h₁ h₂ h₃
  change angularPhase ξ y * (ψ ω y : ℂ) = _
  rw [h₂, Pi.smul_apply, smul_eq_mul, h₃]
  exact congrArg (fun z : ℝ => angularPhase ξ y * (z : ℂ)) h₁

private theorem measurable_sampleFourier (hu : PhysicalConvolutionConditions u t x) :
    Measurable (fun p : Ω × ℝ => fourierPositive (fun y => (sampleWaveConvolution u t x p.1 y : ℂ)) p.2) := by
  let ψ := sampleWaveConvolution u t x
  have hψ : Measurable (fun q : (Ω × ℝ) × ℝ => ψ q.1.1 q.2) :=
    hu.sample_rep.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hf : Measurable (fun q : (Ω × ℝ) × ℝ => angularPhase q.1.2 q.2 * (ψ q.1.1 q.2 : ℂ)) := by
    apply Measurable.mul
    · unfold angularPhase
      fun_prop
    · exact Complex.measurable_ofReal.comp hψ
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- The samplewise Fourier requirement and the L²-valued Fourier formulation
represent the same spectral vector under the preconditions of Definition 2.3. -/
theorem PhysicalConvolutionConditions.representsConvolution_iff_bochnerFourier {H : ℝ}
    (hu : PhysicalConvolutionConditions u t x)
    (v : Lp (spectralSpace H) 2 P) :
    RepresentsConvolution (physicalConvolution u t x) v ↔
      RepresentsBochnerFourier (bochnerPhysicalFourier u t x) v := by
  let ψ := sampleWaveConvolution u t x
  let A (p : Ω × ℝ) := fourierPositive (fun y => (ψ p.1 y : ℂ)) p.2
  have hA : Measurable A := measurable_sampleFourier hu
  have hr (ξ : ℝ) : (fun ω => A (ω,ξ)) =ᵐ[P] bochnerPhysicalFourier u t x ξ :=
    hu.fourier_ae ξ
  obtain ⟨hm,hy,_,hL⟩ := hu.sample_rep
  constructor
  · rintro ⟨f,hf,hfr,hfv⟩
    have hs : ∀ᵐ ω ∂P, f ω =ᵐ[volume] ψ ω := by
      apply (Measure.ae_ae_comm (p := fun ω y => f ω y = ψ ω y) (measurableSet_eq_fun hf hm)).mpr
      exact .of_forall fun y => (hfr y).trans (hy y).symm
    refine ⟨A,hA,.of_forall hr,?_⟩
    filter_upwards [hs, hfv] with ω hω hv
    filter_upwards [hv.2] with ξ hξ
    rw [hξ]
    apply integral_congr_ae
    filter_upwards [hω] with y hfy
    rw [hfy]
  · rintro ⟨B,hB,hBr,hBv⟩
    refine ⟨ψ,hm,hy,hL.and ?_⟩
    have hBA : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂spectralMeasure H, B (ω,ξ) = A (ω,ξ) := by
      apply (Measure.ae_ae_comm (p := fun ω ξ => B (ω,ξ) = A (ω,ξ)) (measurableSet_eq_fun hB hA)).mpr
      filter_upwards [hBr] with ξ hξ
      exact hξ.trans (hr ξ).symm
    filter_upwards [hBA,hBv] with ω ha hb
    exact hb.symm.trans ha

/-- For any noise-measurable field value the mild clause with the local closed
divergence is equivalent to the Bochner Fourier and Wiener–Itô series clause. -/
theorem PhysicalConvolutionConditions.mild_iff_bochner_chaos {H : ℝ} (W : SpatialGaussianField H P)
    (hH : H < 1/2) (δ : GaussianDivergence W) (hu : PhysicalConvolutionConditions u t x)
    (hn : Measurable[W.noiseSigma] (u.sample t x)) :
    (∃ v : δ.operator.domain, RepresentsConvolution (physicalConvolution u t x) v.val ∧
      u.value t x = unitField P + δ.operator v) ↔
    ∃ v : ObservableL2 W (spectralSpace H), RepresentsBochnerFourier (bochnerPhysicalFourier u t x) v.val ∧
      HasSum (fun n => spectralWienerIto W hH n (divergenceCoefficient W hH v n)) (u.value t x - unitField P) := by
  have hval : u.value t x ∈ NoiseL2 W := ⟨u.sample t x, hn.stronglyMeasurable, (u.memLp t x).coeFn_toLp⟩
  have hc : unitField P ∈ NoiseL2 W := ⟨_, stronglyMeasurable_const, (memLp_const (μ := P) (p := 2) (1:ℝ)).coeFn_toLp⟩
  let z : NoiseL2 W := ⟨u.value t x - unitField P, (NoiseL2 W).sub_mem hval hc⟩
  constructor
  · rintro ⟨⟨v,hv⟩,hrep,hsol⟩
    have he : δ.operator ⟨v,hv⟩ = z.val := by dsimp only [z]; rw [hsol, add_sub_cancel_left]
    have ho : NoiseObservable W v := ((δ.graph_iff v z.val).mp ⟨hv,he⟩).1
    let V : ObservableL2 W (spectralSpace H) := ⟨v,ho⟩
    exact ⟨V,(hu.representsConvolution_iff_bochnerFourier v).mp hrep,
      (δ.graph_iff_chaosSeries W hH V z).mp ⟨hv,he⟩⟩
  · rintro ⟨v,hrep,hs⟩
    obtain ⟨hv,he⟩ := (δ.graph_iff_chaosSeries W hH v z).mpr hs
    refine ⟨⟨v.val,hv⟩,(hu.representsConvolution_iff_bochnerFourier v.val).mpr hrep,?_⟩
    rw [he]
    change u.value t x = unitField P + (u.value t x-unitField P)
    abel

end WXZ
