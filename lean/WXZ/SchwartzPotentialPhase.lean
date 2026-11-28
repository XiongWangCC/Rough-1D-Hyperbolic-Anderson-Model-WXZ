import WXZ.PotentialSphereData

/-! Fourier inversion for admissible real test potentials in the noise Hilbert space. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace WXZ

private theorem noiseFourier_density_ae {H : ℝ} {V : SchwartzMap ℝ ℝ}
    {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) :
    (fun ξ => spectralDensity H ξ • (dualSpectralToNoise H v).val ξ)
      =ᵐ[volume] fun ξ => (2 * Real.pi)⁻¹ • angularSchwartz V ξ := by
  change (fun ξ => spectralDensity H ξ • spectralMultiplierEquiv H v.val ξ) =ᵐ[volume] _
  rw [spectralMultiplierEquiv_apply]
  filter_upwards [spectralMultiplier_ae H v.val, hv, (volume : Measure ℝ).ae_ne 0] with ξ h e hξ
  rw [h, e, ← mul_smul]
  congr 1
  unfold spectralDensity dualSpectralWeight
  rw [div_mul_eq_mul_div, ← Real.rpow_add (abs_pos.mpr hξ)]
  ring_nf
  simp

theorem SchwartzPotentialRep.integrable_noiseFourier {H : ℝ} {V : SchwartzMap ℝ ℝ}
    {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) :
    Integrable (dualSpectralToNoise H v).val (spectralMeasure H) := by
  have hm : Measurable (spectralDensity H) := by unfold spectralDensity; fun_prop
  apply (integrable_withDensity_iff_integrable_smul' (μ := volume) hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _)]
  exact ((angularSchwartz V).integrable.smul (2 * Real.pi)⁻¹).congr (noiseFourier_density_ae hv).symm

private theorem schwartz_inversion_phase (V : SchwartzMap ℝ ℝ) (y : ℝ) :
    (2 * Real.pi)⁻¹ • (∫ ξ, starRingEnd ℂ (angularSchwartz V ξ) * angularPhase ξ y) = V y := by
  let f := V.postcompCLM Complex.ofRealCLM
  let F := fun ξ => starRingEnd ℂ (angularSchwartz V ξ) * angularPhase ξ y
  have hπ : 0 < 2 * Real.pi := by positivity
  change (2 * Real.pi)⁻¹ • (∫ ξ, F ξ) = _
  rw [← abs_of_pos (inv_pos.mpr hπ), ← Measure.integral_comp_mul_left]
  calc
    (∫ ξ, F (2*Real.pi*ξ)) = 𝓕 ((𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ) (-y) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp only [F]
      rw [← angularSchwartz_neg]
      have hc : angularFrequencyChange (-(2*Real.pi*ξ)) = ξ := by
        change ((-2 * Real.pi)⁻¹ : ℝ) * (-(2*Real.pi*ξ)) = ξ
        field_simp [Real.pi_ne_zero]
      change (𝓕 f) (angularFrequencyChange (-(2*Real.pi*ξ))) * angularPhase _ _ = _
      rw [hc, angularPhase, smul_eq_mul, mul_comm,
        show 2*Real.pi*ξ*y = -2*Real.pi*ξ*(-y) by ring]
    _ = _ := by
      change (𝓕⁻ (𝓕 f) : SchwartzMap ℝ ℂ) y = _
      simp only [FourierTransform.fourierInv_fourier_eq]
      rfl

theorem SchwartzPotentialRep.integral_noiseFourier_phase {H : ℝ} {V : SchwartzMap ℝ ℝ}
    {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) (y : ℝ) :
    (∫ ξ, starRingEnd ℂ ((dualSpectralToNoise H v).val ξ) * angularPhase ξ y ∂spectralMeasure H) =
      (V y : ℂ) := by
  have hm : Measurable (spectralDensity H) := by unfold spectralDensity; fun_prop
  refine (integral_withDensity_eq_integral_toReal_smul (μ := volume) hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans ?_
  rw [← schwartz_inversion_phase V y, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [noiseFourier_density_ae hv] with ξ h
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _)]
  have e := congrArg (starRingEnd ℂ) h
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal] at e ⊢
  rw [← mul_assoc, e, mul_assoc]

end WXZ
