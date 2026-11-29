import WXZ.PhysicalInitialTrace

/-! The exact first-chaos coefficient in the pointwise initial-velocity bound. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
namespace WXZ

/-- Lebesgue integrand for the first-chaos velocity coefficient at unit time. -/
def firstVelocityIntegrand (H ξ : ℝ) : ℝ :=
  (1 - Real.cos ξ)^2 / |ξ|^(3 + 2*H)

/-- The constant in the lower bound in Remark 4.3, including its Fourier normalization. -/
def firstVelocityEnergy (H : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, firstVelocityIntegrand H ξ

private theorem measurable_firstVelocityIntegrand (H : ℝ) : Measurable (firstVelocityIntegrand H) := by
  unfold firstVelocityIntegrand
  fun_prop

private theorem firstVelocityIntegrand_nonneg (H ξ : ℝ) : 0 ≤ firstVelocityIntegrand H ξ :=
  div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The numerator is bounded by its order-four Taylor envelope globally. -/
theorem firstVelocityIntegrand_le_near (H : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    firstVelocityIntegrand H ξ ≤ |ξ|^(1-2*H) := by
  have hab := abs_pos.mpr hξ
  have hc : 0 ≤ 1-Real.cos ξ := sub_nonneg.mpr (Real.cos_le_one ξ)
  have hx := Real.cos_two_mul_eq_one_sub (ξ/2)
  rw [show 2*(ξ/2)=ξ by ring] at hx
  have he : 1-Real.cos ξ ≤ ξ^2 := by
    nlinarith [Real.sin_sq_le_sq (x := ξ/2), sq_nonneg ξ]
  have hs := pow_le_pow_left₀ hc he 2
  have hfour : (ξ^2)^2 = |ξ|^(4 : ℝ) := by
    norm_num [← pow_mul, ← abs_pow, abs_of_nonneg (show 0 ≤ ξ^4 by positivity)]
  calc
    _ ≤ |ξ|^(4 : ℝ) / |ξ|^(3+2*H) :=
      div_le_div_of_nonneg_right (hs.trans_eq hfour) (Real.rpow_nonneg hab.le _)
    _ = _ := by rw [← Real.rpow_sub hab]; congr 1; ring

/-- The bounded cosine numerator gives the power-law upper bound at infinity. -/
theorem firstVelocityIntegrand_le_far (H : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    firstVelocityIntegrand H ξ ≤ 4 * |ξ|^(-3-2*H) := by
  have hab := abs_pos.mpr hξ
  have hs : (1-Real.cos ξ)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one ξ))
      (show 1-Real.cos ξ ≤ 2 by linarith [Real.neg_one_le_cos ξ]) 2
    norm_num at h ⊢
    exact h
  calc
    _ ≤ 4 / |ξ|^(3+2*H) := div_le_div_of_nonneg_right hs (Real.rpow_nonneg hab.le _)
    _ = _ := by rw [show -3-2*H = -(3+2*H) by ring, Real.rpow_neg hab.le, div_eq_mul_inv]

private theorem symmetrizedSpectralKernel_one_one {a : ℝ} (ha : a ≠ 0) :
    symmetrizedSpectralKernel 1 1 (fun _ => a) = (((1-Real.cos a)/a^2 : ℝ) : ℂ) := by
  have hlist : (List.ofFn (cumulativeFrequency (fun _ : Fin 1 => a))).reverse = [a] := by
    simp [List.ofFn_succ, cumulativeFrequency_apply]
  have hs : (∫ r in (0 : ℝ)..1, r * Real.sinc (r*a)) = (1-Real.cos a)/a^2 := by
    have hm (r : ℝ) : r * Real.sinc (r*a) = Real.sin (a*r)/a := by
      by_cases hr : r = 0
      · simp [hr]
      rw [Real.sinc_of_ne_zero (mul_ne_zero hr ha), mul_comm a r]
      field_simp
    simp_rw [hm]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left Real.sin ha, integral_sin]
    simp only [mul_one, mul_zero, Real.cos_zero, smul_eq_mul]
    field_simp
  simp only [symmetrizedSpectralKernel, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, one_smul,
    orderedSpectralKernel, hlist]
  rw [orderedWave, posConvolution, indicator_of_mem (show (1 : ℝ) ∈ Ioi 0 by norm_num)]
  simp only [orderedWave, ContinuousLinearMap.mul_apply', one_mul]
  rw [intervalIntegral.integral_ofReal, ← hs]
  congr 1
  simpa using (intervalIntegral.integral_comp_sub_left (fun r : ℝ => r*Real.sinc (r*a)) (a := 0) (b := 1) 1)

private theorem firstVelocity_weight {a : ℝ} (ha : a ≠ 0) (H : ℝ) :
    spectralDensity H a * ((1-Real.cos a)/a^2)^2 = (2*Real.pi)⁻¹ * firstVelocityIntegrand H a := by
  have hab := abs_pos.mpr ha
  have hfour : (a^2)^2 = |a|^(4 : ℝ) := by norm_num [← pow_mul, ← abs_pow, abs_of_nonneg (show 0 ≤ a^4 by positivity)]
  have he : |a|^(1-2*H) / (a^2)^2 = (|a|^(3+2*H))⁻¹ := by
    rw [hfour, ← Real.rpow_sub hab, show 1-2*H-4 = -(3+2*H) by ring, Real.rpow_neg hab.le]
  unfold spectralDensity firstVelocityIntegrand
  rw [div_pow]
  linear_combination (2 * Real.pi)⁻¹ * (1 - Real.cos a)^2 * he

private theorem physicalSymmetricEnergy_one_eq_lintegral {H : ℝ} (hhi : H < 1/2) (x : ℝ) :
    physicalSymmetricEnergy H 1 1 x = ENNReal.ofReal ((2 * Real.pi)⁻¹) *
      ∫⁻ r : ℝ, ENNReal.ofReal (firstVelocityIntegrand H r) := by
  let K := fun a : ℝ => symmetrizedSpectralKernel 1 1 (fun _ => a)
  have hmpar : Measurable (fun a : ℝ => ((1 : ℝ), fun _ : Fin 1 => a)) :=
    measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id)
  have hm : Measurable K := by
    change Measurable ((fun p : ℝ × (Fin 1 → ℝ) => symmetrizedSpectralKernel 1 p.1 p.2) ∘
      (fun a : ℝ => ((1 : ℝ), fun _ : Fin 1 => a)))
    exact Measurable.comp (f := fun a : ℝ => ((1 : ℝ), fun _ : Fin 1 => a))
      (g := fun p : ℝ × (Fin 1 → ℝ) => symmetrizedSpectralKernel 1 p.1 p.2)
      (measurable_symmetrizedSpectralKernel 1) hmpar
  let f := fun a : ℝ => ENNReal.ofReal (‖K a‖^2)
  have hf : Measurable f := (hm.norm.pow_const 2).ennreal_ofReal
  rw [physicalSymmetricEnergy_eq, spectralSquareEnergy]
  calc
    _ = ∫⁻ a : ℝ, f a ∂spectralMeasure H := by
      rw [← (measurePreserving_funUnique (spectralMeasure H) (Fin 1)).lintegral_comp hf]
      apply lintegral_congr
      intro ξ
      have hh : ξ = fun _ => ξ 0 := funext fun i => congrArg ξ (Subsingleton.elim i 0)
      change ENNReal.ofReal (‖symmetrizedSpectralKernel 1 1 ξ‖^2) =
        ENNReal.ofReal (‖symmetrizedSpectralKernel 1 1 (fun _ => ξ 0)‖^2)
      exact congrArg (fun v => ENNReal.ofReal (‖symmetrizedSpectralKernel 1 1 v‖^2)) hh
    _ = ∫⁻ a : ℝ, ENNReal.ofReal ((2*Real.pi)⁻¹) * ENNReal.ofReal (firstVelocityIntegrand H a) := by
      rw [spectralMeasure, lintegral_withDensity_eq_lintegral_mul _
        (continuous_spectralDensity hhi).measurable.ennreal_ofReal hf]
      apply lintegral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with a ha
      simp only [Pi.mul_apply, f, K, symmetrizedSpectralKernel_one_one ha, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← ENNReal.ofReal_mul (spectralDensity_nonneg _ _), firstVelocity_weight ha,
        ENNReal.ofReal_mul (by positivity)]
    _ = _ := lintegral_const_mul _ (measurable_firstVelocityIntegrand H).ennreal_ofReal

theorem firstVelocityIntegrand_integrable {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) :
    Integrable (firstVelocityIntegrand H) := by
  refine ⟨(measurable_firstVelocityIntegrand H).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (firstVelocityIntegrand_nonneg H))]
  have hb := ((physicalSymmetricEnergy_gamma_factorial_bounds H hlo hhi).choose_spec.2
    1 (by norm_num) 1 (by norm_num) 0).1
  rw [physicalSymmetricEnergy_one_eq_lintegral hhi] at hb
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hb
  exact lt_irrefl _ hb

theorem firstVelocityEnergy_pos {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) :
    0 < firstVelocityEnergy H := by
  unfold firstVelocityEnergy
  apply mul_pos (by positivity)
  rw [integral_pos_iff_support_of_nonneg (firstVelocityIntegrand_nonneg H)
    (firstVelocityIntegrand_integrable hlo hhi)]
  refine lt_of_lt_of_le (show 0 < volume (Ioo (0 : ℝ) Real.pi) by simp [Real.pi_pos]) (measure_mono ?_)
  intro a ha
  have hc : Real.cos a < 1 := by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) ha.2.le ha.1
  exact (div_pos (sq_pos_of_pos (sub_pos.mpr hc)) (Real.rpow_pos_of_pos (abs_pos.mpr ha.1.ne') _)).ne'

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}
    (W : SpatialGaussianField H P)

theorem physicalChaosTerm_one_norm_sq (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) (x : ℝ) :
    ‖physicalChaosTerm W hlo hhi 1 1 x‖^2 = firstVelocityEnergy H := by
  rw [physicalChaosTerm, spectralWienerIto_norm_sq, physicalSymmetricTensor_norm_sq]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  change (physicalSymmetricEnergy H 1 1 x).toReal = firstVelocityEnergy H
  rw [physicalSymmetricEnergy_one_eq_lintegral hhi, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), firstVelocityEnergy,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (firstVelocityIntegrand_nonneg H))
      (measurable_firstVelocityIntegrand H).aestronglyMeasurable]

end WXZ
