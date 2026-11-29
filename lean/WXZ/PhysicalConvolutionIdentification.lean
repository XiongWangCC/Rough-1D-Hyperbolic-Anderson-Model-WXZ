import WXZ.PhysicalConvolutionKernels
import WXZ.PartialTensorPolarization

/-! The finite coefficients of the wave convolution, retaining the last output
coordinate while averaging the other coordinates. -/

noncomputable section
open MeasureTheory Set

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- Average over the stochastic coordinates at a fixed physical output coordinate. -/
def partialPhysicalKernel (n : ℕ) (t x z : ℝ) (y : Fin n → ℝ) : ℝ :=
  spatialPermutationAverage (fun v => physicalOrderedKernel (n+1) t x (Fin.snoc v z)) y

/-- Integrating one more wave factor in time produces exactly the partially
symmetric physical kernel, with no factorial shift. -/
theorem partialPhysicalKernel_recursion (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x z : ℝ) (y : Fin n → ℝ) :
    partialPhysicalKernel n t x z y = ∫ s in Ioc 0 t,
      waveKernel (t-s) (x-z) * physicalSymmetricKernel n s z y := by
  classical
  let F := fun (σ : Equiv.Perm (Fin n)) (s : ℝ) =>
    waveKernel (t-s) (x-z) * physicalOrderedKernel n s z (fun i => y (σ i))
  have hi (σ : Equiv.Perm (Fin n)) : IntegrableOn (F σ) (Ioc 0 t) := by
    simpa [F] using physicalOrderedKernel_time_integrable n ht x (Fin.snoc (fun i => y (σ i)) z)
  unfold partialPhysicalKernel spatialPermutationAverage
  simp only [physicalOrderedKernel_succ_snoc]
  change _ * (∑ σ, ∫ s in Ioc 0 t, F σ s) = _
  rw [← integral_finsetSum _ (fun σ _ => hi σ), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  simp only [F, physicalSymmetricKernel, spatialPermutationAverage, ← Finset.mul_sum]
  ring

private theorem phase_snoc (n : ℕ) (ξ y : Fin n → ℝ) (η z : ℝ) :
    spatialPhase (Fin.snoc ξ η) (Fin.snoc y z) = angularPhase η z * spatialPhase ξ y := by
  simp only [spatialPhase, angularPhase, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Fourier transform in all variables of an L¹ real kernel may be obtained
by first transforming the stochastic variables, then the free output variable. -/
theorem spatialFourier_free_output {n : ℕ} {F : (Fin (n+1) → ℝ) → ℝ} (hF : Integrable F)
    (ξ : Fin n → ℝ) (η : ℝ) :
    spatialFourier F (Fin.snoc ξ η) = ∫ z : ℝ, angularPhase η z *
      spatialFourier (fun y : Fin n → ℝ => F (Fin.snoc y z)) ξ := by
  let g := fun y : Fin (n+1) → ℝ => spatialPhase (Fin.snoc ξ η) y * (F y : ℂ)
  have hp : Measurable (spatialPhase (Fin.snoc ξ η)) := by unfold spatialPhase; fun_prop
  have hg : Integrable g := (hF.ofReal (𝕜 := ℂ)).bdd_mul hp.aestronglyMeasurable
    (.of_forall fun y => (Complex.norm_exp_ofReal_mul_I _).le)
  let e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  change ∫ y, g y = _
  rw [← e.integral_comp' g, Measure.volume_eq_prod, integral_prod]
  swap
  · exact e.integrable_comp_of_integrable hg
  apply integral_congr_ae
  filter_upwards with z
  rw [spatialFourier, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change g ((MeasurableEquiv.piFinSuccAbove _ _).symm (z,y)) = _
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_last', g, phase_snoc, mul_assoc]

private theorem integrable_snoc {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin (n+1) → ℝ) → E} (hf : Integrable f) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.snoc p.2 p.1)) (volume.prod volume) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm.integrable_comp_of_integrable hf
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_last', Measure.volume_eq_prod] using h

private theorem free_section_integrable {n : ℕ} {F : (Fin (n+1) → ℝ) → ℝ} (hF : Integrable F)
    (ξ : Fin n → ℝ) (η : ℝ) : Integrable (fun z : ℝ => angularPhase η z *
      spatialFourier (fun y : Fin n → ℝ => F (Fin.snoc y z)) ξ) := by
  let A := fun p : ℝ × (Fin n → ℝ) => angularPhase η p.1 * spatialPhase ξ p.2
  have hm : Measurable A := by unfold A angularPhase spatialPhase; fun_prop
  have hn (p : ℝ × (Fin n → ℝ)) : ‖A p‖ ≤ 1 := by
    rw [show A p = angularPhase η p.1 * spatialPhase ξ p.2 from rfl, norm_mul]
    rw [show ‖angularPhase η p.1‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      show ‖spatialPhase ξ p.2‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  have hi := ((integrable_snoc hF).ofReal (𝕜 := ℂ)).bdd_mul hm.aestronglyMeasurable (.of_forall hn)
  apply hi.integral_prod_left.congr
  filter_upwards with z
  rw [spatialFourier, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_assoc _ _ _

/-- The partially symmetric spectral coefficient is the output Fourier transform
of the input-coordinate Fourier transform of the actual partially symmetric physical kernel. -/
theorem physicalPartialCoefficient_free_output {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ⇑(physicalPartialCoefficient hlo hhi ht n x).val =ᵐ[Measure.pi (fun _ : Fin (n+1) => spectralMeasure H)]
      fun ξ => ∫ z : ℝ, angularPhase (ξ (Fin.last n)) z * spatialFourier
        (partialPhysicalKernel n t x z) (Fin.init ξ) := by
  classical
  filter_upwards [physicalPartialTensor_ae hlo hhi ht n x] with ξ hξ
  change (physicalPartialTensor hlo hhi ht n x).val ξ = _
  rw [hξ]
  let F := physicalOrderedKernel (n+1) t x
  have hi : Integrable F := physicalOrderedKernel_integrable _ ht _
  let a := Fin.init ξ
  let b := ξ (Fin.last n)
  let P := fun (σ : Equiv.Perm (Fin n)) (z : ℝ) => angularPhase b z *
    spatialFourier (fun y => F (Fin.snoc y z)) (fun i => a (σ i))
  have hp (σ : Equiv.Perm (Fin n)) : Integrable (P σ) := free_section_integrable hi _ _
  have hsplit (σ : Equiv.Perm (Fin n)) : spatialFourier F (Fin.snoc (fun i => a (σ i)) b) = ∫ z, P σ z :=
    spatialFourier_free_output hi _ _
  change (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), spatialFourier F (Fin.snoc (fun i => a (σ.symm i)) b) = _
  simp_rw [hsplit]
  rw [show (∑ σ : Equiv.Perm (Fin n), ∫ z, P σ.symm z) = ∑ σ : Equiv.Perm (Fin n), ∫ z, P σ z from
    Equiv.sum_comp (Equiv.inv _) (fun σ => ∫ z, P σ z)]
  rw [← integral_finsetSum _ (fun σ _ => hp σ), ← integral_smul]
  apply integral_congr_ae
  filter_upwards [(integrable_snoc hi).prod_right_ae] with z hz
  change _ = angularPhase b z * spatialFourier (spatialPermutationAverage (fun y => F (Fin.snoc y z))) a
  rw [spatialFourier_permutationAverage hz]
  simp [P, Complex.real_smul, ← Finset.mul_sum]
  ring

private theorem physicalSymmetricKernel_mass (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    ∫ y, physicalSymmetricKernel n s z y = s^(2*n) / (2*n).factorial := by
  classical
  let K := physicalOrderedKernel n s z
  have hK := physicalOrderedKernel_integrable n hs z
  have hperm (σ : Equiv.Perm (Fin n)) : Integrable (fun y : Fin n → ℝ => K (fun i => y (σ i))) :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).symm.integrable_comp_of_integrable hK
  change (∫ y : Fin n → ℝ, (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), K (fun i => y (σ i))) = _
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ => hperm σ)]
  simp_rw [show ∀ σ : Equiv.Perm (Fin n), (∫ y : Fin n → ℝ, K (fun i => y (σ i))) = ∫ y, K y from
    fun σ => (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).symm.integral_comp' K]
  simp [K, Fintype.card_perm, nsmul_eq_mul, physicalOrderedKernel_mass n hs z,
    Nat.factorial_ne_zero]

private theorem physicalSymmetricKernel_nonneg (n : ℕ) (s z : ℝ) (y : Fin n → ℝ) :
    0 ≤ physicalSymmetricKernel n s z y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => physicalOrderedKernel_nonneg n s z _)

private theorem integrable_symmetric_time_space (n : ℕ) (t z : ℝ) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => physicalSymmetricKernel n p.1 z p.2)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => physicalSymmetricKernel n p.1 z p.2) := by
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro σ _
    exact (physicalOrderedKernel_measurable n).comp (f := fun p : ℝ × (Fin n → ℝ) => (p.1,z,fun i => p.2 (σ i))) (by fun_prop)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨.of_forall (fun s => physicalSymmetricKernel_integrable n s z), ?_⟩
  have hpoly : Continuous (fun s : ℝ => s ^ (2*n) / (2*n).factorial) := by fun_prop
  apply (hpoly.integrableOn_Icc (a := 0) (b := t) |>.mono_set Ioc_subset_Icc_self).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  rw [← physicalSymmetricKernel_mass n hs.1.le z]
  apply integral_congr_ae
  filter_upwards with y
  exact (Real.norm_of_nonneg (physicalSymmetricKernel_nonneg n s z y)).symm

/-- Fourier transformation in the stochastic coordinates commutes with the time convolution,
for every value of the free physical output coordinate. -/
theorem partialPhysicalKernel_input_fourier (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x z : ℝ) (ξ : Fin n → ℝ) :
    spatialFourier (partialPhysicalKernel n t x z) ξ = ∫ s in Ioc 0 t,
      (waveKernel (t-s) (x-z) : ℂ) * spatialFourier (physicalSymmetricKernel n s z) ξ := by
  let μ := volume.restrict (Ioc 0 t)
  let K := fun (s : ℝ) (y : Fin n → ℝ) => waveKernel (t-s) (x-z) * physicalSymmetricKernel n s z y
  have hM : Measurable (fun p : ℝ × (Fin n → ℝ) => waveKernel (t-p.1) (x-z)) := by
    have htime : Measurable (fun p : ℝ × (Fin n → ℝ) => t-p.1) := measurable_const.sub measurable_fst
    exact measurable_const.indicator ((measurableSet_lt htime.neg (measurable_const (a := x-z))).inter
      (measurableSet_lt (measurable_const (a := x-z)) htime))
  have hB (p : ℝ × (Fin n → ℝ)) : ‖waveKernel (t-p.1) (x-z)‖ ≤ 1 := by
    by_cases h : x-z ∈ Ioo (-(t-p.1)) (t-p.1)
    · rw [waveKernel, indicator_of_mem h]; norm_num
    · rw [waveKernel, indicator_of_notMem h]; norm_num
  have hK : Integrable (Function.uncurry K) (μ.prod volume) :=
    (integrable_symmetric_time_space n t z).bdd_mul hM.aestronglyMeasurable (.of_forall hB)
  let F := fun (s : ℝ) (y : Fin n → ℝ) => spatialPhase ξ y * (K s y : ℂ)
  have hp : Measurable (fun p : ℝ × (Fin n → ℝ) => spatialPhase ξ p.2) := by unfold spatialPhase; fun_prop
  have hF : Integrable (Function.uncurry F) (μ.prod volume) :=
    (hK.ofReal (𝕜 := ℂ)).bdd_mul hp.aestronglyMeasurable (.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  calc
    _ = ∫ y, ∫ s, F s y ∂μ := by
      unfold spatialFourier
      apply integral_congr_ae
      filter_upwards with y
      rw [partialPhysicalKernel_recursion n ht, ← integral_complex_ofReal, ← integral_const_mul]
    _ = ∫ s, (∫ y : Fin n → ℝ, F s y) ∂μ := (integral_integral_swap hF).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with s
      rw [spatialFourier, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [F, K, Complex.ofReal_mul]
      ring

/-- The concrete Fourier representative at every order consists of the output Fourier
transform of the time integral of the preceding scalar symmetric kernel. -/
theorem physicalPartialCoefficient_fourier_recursion {H t : ℝ} (hlo : -(1/4 : ℝ) < H)
    (hhi : H < cap) (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ⇑(physicalPartialCoefficient hlo hhi ht n x).val =ᵐ[Measure.pi (fun _ : Fin (n+1) => spectralMeasure H)]
      fun ξ => ∫ z : ℝ, angularPhase (ξ (Fin.last n)) z * ∫ s in Ioc 0 t,
        (waveKernel (t-s) (x-z) : ℂ) * spatialFourier (physicalSymmetricKernel n s z) (Fin.init ξ) := by
  simpa only [partialPhysicalKernel_input_fourier n ht] using physicalPartialCoefficient_free_output hlo hhi ht n x

end WXZ
