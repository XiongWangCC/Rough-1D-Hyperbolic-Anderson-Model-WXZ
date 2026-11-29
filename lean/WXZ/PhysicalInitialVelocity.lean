import WXZ.PhysicalInitialTrace
import WXZ.PhysicalCandidateField

/-! Weak initial velocity of the physical candidate at all H in the solvability interval. -/

noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
set_option backward.isDefEq.respectTransparency false
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
private theorem integral_lp_eq_of_fubini {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {v : ℝ → Lp ℂ 2 μ} (hv : Integrable v) {K : ℝ → α → ℂ}
    (hk : ∀ x, ⇑(v x) =ᵐ[μ] K x)
    (hf : ∀ d : Lp ℂ 2 μ, Integrable (fun p : ℝ × α =>
      K p.1 p.2 * starRingEnd ℂ (d p.2)) (volume.prod μ))
    (hY : MemLp (fun ξ => ∫ x, K x ξ) 2 μ) :
    ∫ x, v x = hY.toLp (fun ξ => ∫ x, K x ξ) := by
  apply ext_inner_left ℂ
  intro d
  rw [← integral_inner hv, L2.inner_def]
  calc
    _ = ∫ x, (∫ ξ, K x ξ * starRingEnd ℂ (d ξ) ∂μ) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hk x] with ξ h
      rw [RCLike.inner_apply, h]
    _ = ∫ ξ, (∫ x, K x ξ * starRingEnd ℂ (d ξ)) ∂μ := integral_integral_swap (hf d)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hY.coeFn_toLp] with ξ h
      rw [RCLike.inner_apply, h, integral_mul_const]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

private theorem physicalTensor_test_integrable (φ : SchwartzMap ℝ ℝ) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => φ x • physicalSymmetricTensor hlo hhi t.2 n x) := by
  let A (x : ℝ) := physicalSymmetricTensor hlo hhi t.2 n x
  have ha (x : ℝ) : ‖A x‖ = ‖A 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [A, physicalSymmetricTensor_norm_sq]
    exact congrArg ENNReal.toReal (physicalSymmetricEnergy_independent_of_space H n t x 0)
  apply ((φ.integrable (μ := volume)).norm.mul_const ‖A 0‖).mono'
  · exact (φ.continuous.stronglyMeasurable.smul
      ((stronglyMeasurable_physicalSymmetricTensor hlo hhi n).comp_measurable
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_smul]
    exact le_of_eq (congrArg (‖φ x‖ * ·) (ha x))

/-- The spatially tested first chaos has L² norm O(t²), at every H
in the open solvability range. -/
theorem physicalChaosTerm_one_schwartz_bound (φ : SchwartzMap ℝ ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ≥0,
      ‖∫ x : ℝ, φ x • physicalChaosTerm W hlo hhi 1 t x‖ ≤ (t : ℝ)^2 * D := by
  let μ := Measure.pi (fun _ : Fin 1 => spectralMeasure H)
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e μ (spectralMeasure H) := measurePreserving_funUnique _ _
  let T (ξ : Fin 1 → ℝ) := angularSchwartz φ (ξ 0)
  have hT : MemLp T 2 μ := by
    let := spectralMeasure_temperate_lt_one (hhi.trans_le Fact.out)
    exact ((angularSchwartz φ).memLp 2 (spectralMeasure H)).comp_measurePreserving he
  refine ⟨‖hT.toLp T‖, norm_nonneg _, fun t => ?_⟩
  let A (x : ℝ) := physicalSymmetricTensor hlo hhi t.2 1 x
  let v (x : ℝ) : Lp ℂ 2 μ := φ x • (A x).val
  let K (x : ℝ) (ξ : Fin 1 → ℝ) := (φ x : ℂ) * spatialFourier (physicalSymmetricKernel 1 t x) ξ
  let F (ξ : Fin 1 → ℝ) := orderedSpectralKernel 1 t ξ
  have hFmeas : Measurable F := by
    exact Measurable.of_uncurry_left (f := orderedSpectralKernel 1) (x := (t : ℝ))
      (measurable_orderedSpectralKernel 1)
  have hform (x : ℝ) (ξ : Fin 1 → ℝ) : K x ξ = (φ x : ℂ) * (angularPhase (ξ 0) x * F ξ) := by
    unfold K
    rw [spatialFourier_physicalSymmetricKernel, Fin.sum_univ_one]
    have hs : symmetrizedSpectralKernel 1 t ξ = F ξ := by simp [symmetrizedSpectralKernel,F]
    rw [hs]
  have hYmeas : Measurable (fun ξ => ∫ x, K x ξ) := by
    simp only [K, physicalFirst_schwartz_fourier]
    exact ((angularSchwartz φ).continuous.measurable.comp (measurable_pi_apply 0)).mul hFmeas
  have hY : MemLp (fun ξ => ∫ x, K x ξ) 2 μ := by
    apply (hT.norm.const_mul ((t : ℝ)^2)).mono' hYmeas.aestronglyMeasurable
    filter_upwards with ξ
    simpa [K,T,mul_comm] using physicalFirst_schwartz_fourier_norm_le φ t.2 ξ
  have htint := physicalTensor_test_integrable hlo hhi φ t 1
  have hv : Integrable v := ((symmetricSpectralPower H 1).subtypeL).integrable_comp htint
  have hvrep (x : ℝ) : ⇑(v x) =ᵐ[μ] K x := by
    filter_upwards [Lp.coeFn_smul (φ x) (A x).val, physicalSymmetricTensor_ae hlo hhi t.2 1 x] with ξ h₁ h₂
    simpa [v,K,A,Pi.smul_apply, Complex.real_smul, h₂] using h₁
  have hF : MemLp F 2 μ := by
    have h' := physicalSymmetricFourier_memLp hlo hhi t.2 1 0
    have eq : spatialFourier (physicalSymmetricKernel 1 t 0) = F := by
      funext ξ
      simp [spatialFourier_physicalSymmetricKernel, angularPhase, symmetrizedSpectralKernel,F]
    rw [← eq]
    exact h'
  have hpair (d : Lp ℂ 2 μ) : Integrable
      (fun p : ℝ × (Fin 1 → ℝ) => K p.1 p.2 * starRingEnd ℂ (d p.2)) (volume.prod μ) := by
    have hprod := (φ.integrable (μ := volume)).norm.mul_prod (hF.norm.integrable_mul (Lp.memLp d).norm)
    apply hprod.mono'
    · simp_rw [hform]
      apply Measurable.aestronglyMeasurable
      have hp : Measurable (fun p : ℝ × (Fin 1 → ℝ) => angularPhase (p.2 0) p.1) := by
        unfold angularPhase
        fun_prop
      exact ((Complex.continuous_ofReal.measurable.comp (φ.continuous.measurable.comp measurable_fst)).mul
        (hp.mul (hFmeas.comp measurable_snd))).mul
        (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable d).measurable.comp measurable_snd))
    · filter_upwards with p
      have hp : ‖angularPhase (p.2 0) p.1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      simp [hform, hp, mul_assoc]
  have hid := integral_lp_eq_of_fubini hv hvrep hpair hY
  have htest : ‖∫ x, v x‖ ≤ (t : ℝ)^2 * ‖hT.toLp T‖ := by
    rw [hid]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hY.coeFn_toLp, hT.coeFn_toLp] with ξ h₁ h₂
    rw [h₁,h₂,mul_comm]
    exact physicalFirst_schwartz_fourier_norm_le φ t.2 ξ
  have heq : ‖∫ x, φ x • physicalChaosTerm W hlo hhi 1 t x‖ = ‖∫ x,v x‖ := by
    have hI := (spectralWienerIto W hhi 1).integral_comp_comm htint
    simp only [map_smul] at hI
    change (∫ x, φ x • physicalChaosTerm W hlo hhi 1 t x) = _ at hI
    have hA : (∫ x, v x) = (∫ x, φ x • A x).val :=
      (symmetricSpectralPower H 1).subtypeL.integral_comp_comm htint
    rw [hI, hA]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖spectralWienerIto W hhi 1 (∫ x, φ x • A x)‖^2 = ‖∫ x, φ x • A x‖^2
    rw [spectralWienerIto_norm_sq]
    norm_num
  exact heq.trans_le htest

private theorem chaosCandidate_center_eq (k : ℕ) (t : ℝ≥0) (x : ℝ) :
    physicalChaosCandidate W hlo hhi t x -
      ∑ i ∈ Finset.range k, physicalChaosTerm W hlo hhi i t x =
      ∑' m, physicalChaosTerm W hlo hhi (m+k) t x := by
  have h := (physicalChaosTerm_hasSum W hlo hhi t x).summable.sum_add_tsum_nat_add k
  change _ = physicalChaosCandidate W hlo hhi t x at h
  rw [← h, add_sub_cancel_left]

/-- Combining the one-chaos Schwartz estimate and the higher-chaos tail gives
the weak zero initial velocity of the same physical candidate. -/
theorem physicalChaosCandidate_initial_velocity (φ : SchwartzMap ℝ ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x : ℝ, φ x •
      (physicalChaosCandidate W hlo hhi t.toNNReal x - unitField P))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, _, hD⟩ := physicalChaosTerm_one_schwartz_bound W hlo hhi φ
  have hfirst : Tendsto (fun t : ℝ => t⁻¹ • ∫ x : ℝ,
      φ x • physicalChaosTerm W hlo hhi 1 t.toNNReal x) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun t : ℝ => t*D)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht')]
      apply (mul_le_mul_of_nonneg_left (hD t.toNNReal) (inv_nonneg.mpr ht'.le)).trans_eq
      rw [Real.coe_toNNReal _ ht'.le]
      field_simp
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun t : ℝ => t*D) from continuous_id.mul continuous_const).tendsto 0
  have htail := physicalChaosTail_initial_velocity W hlo hhi φ
  have hs := hfirst.add htail
  rw [zero_add] at hs
  apply hs.congr'
  filter_upwards with t
  have hd (x : ℝ) := chaosCandidate_center_eq W hlo hhi 2 t.toNNReal x
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, physicalChaosTerm_zero_order] at hd
  let J (x : ℝ) := φ x • (physicalChaosCandidate W hlo hhi t.toNNReal x - unitField P)
  let G (x : ℝ) := φ x • physicalChaosTerm W hlo hhi 1 t.toNNReal x
  have htens := physicalTensor_test_integrable hlo hhi φ t.toNNReal 1
  have hg : Integrable G := by
    simpa [G,physicalChaosTerm,map_smul] using (spectralWienerIto W hhi 1).integrable_comp htens
  have hj : Integrable J := by
    simpa only [J, physicalCandidateField_value] using physicalCandidateField_test_integrable W hlo hhi φ t
  have hsub (x : ℝ) : φ x • (∑' m, physicalChaosTerm W hlo hhi (m+2) t.toNNReal x) = J x - G x := by
    dsimp only [J, G]
    rw [← hd, ← smul_sub]
    congr 1
    abel
  simp_rw [hsub]
  rw [integral_sub hj hg, ← smul_add]
  change t⁻¹ • ((∫ x, G x) + ((∫ x, J x) - ∫ x, G x)) = t⁻¹ • (∫ x, J x)
  congr 1
  abel

theorem physicalCandidateField_initial (x : ℝ) :
    (physicalCandidateField W hlo hhi).value 0 x = unitField P := by
  simpa only [physicalCandidateField_value, Real.toNNReal_zero] using
    physicalChaosCandidate_initial W hlo hhi x

theorem physicalCandidateField_initial_limit (x : ℝ) :
    Tendsto (fun t : ℝ => (physicalCandidateField W hlo hhi).value t x)
      (𝓝[>] 0) (𝓝 (unitField P)) := by
  simpa only [physicalCandidateField_value] using physicalChaosCandidate_initial_limit W hlo hhi x

/-- The jointly measurable field version satisfies the weak Schwartz-tested
initial velocity of Definition 2.3. -/
theorem physicalCandidateField_initial_velocity (φ : SchwartzMap ℝ ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x : ℝ, φ x •
      ((physicalCandidateField W hlo hhi).value t x - unitField P))
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [physicalCandidateField_value] using physicalChaosCandidate_initial_velocity W hlo hhi φ

end WXZ
