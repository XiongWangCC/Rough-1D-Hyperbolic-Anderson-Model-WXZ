import WXZ.PotentialSphereData
import WXZ.SquaredProfileDilation

/-! Scaling of a physical real Schwartz potential in the reciprocal spectral
space. The squared dual norm gains the factor a^(2H+2). -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- The potential used in the wave equation after changing spatial and temporal units. -/
def schwartzPotentialDilate {a : ℝ} (ha : 0 < a) (V : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  a^2 • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne')) V

@[simp] theorem schwartzPotentialDilate_apply {a : ℝ} (ha : 0 < a) (V : SchwartzMap ℝ ℝ) (x : ℝ) :
    schwartzPotentialDilate ha V x = a^2 * V (a*x) := rfl

/-- The positive angular Fourier transform acquires the amplitude a and the inverse dilation. -/
theorem angularSchwartz_potentialDilate {a : ℝ} (ha : 0 < a) (V : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    angularSchwartz (schwartzPotentialDilate ha V) ξ = (a : ℂ) * angularSchwartz V (a⁻¹*ξ) := by
  rw [angularSchwartz_apply,angularSchwartz_apply, ← fourierPositive_mass_dilate _ ha,
    fourierPositive,fourierPositive, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [schwartzPotentialDilate_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private def potentialEnergyDensity (H : ℝ) (V : SchwartzMap ℝ ℝ) (ξ : ℝ) : ℝ :=
  spectralDensity (1-H) ξ * ‖angularSchwartz V ξ‖^2

private theorem potentialEnergy_integrable_iff (H : ℝ) (V : SchwartzMap ℝ ℝ) :
    Integrable (potentialEnergyDensity H V) ↔ MemLp (angularSchwartz V) 2 (spectralMeasure (1-H)) := by
  have hm : Measurable (spectralDensity (1-H)) := by unfold spectralDensity; fun_prop
  rw [memLp_two_iff_integrable_sq_norm (angularSchwartz V).continuous.aestronglyMeasurable,
    spectralMeasure,integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul]
  rfl

private theorem SchwartzPotentialRep.norm_sq_eq_density {H : ℝ}
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) :
    ‖v‖^2 = ∫ ξ, potentialEnergyDensity H V ξ := by
  have hm : Measurable (spectralDensity (1-H)) := by unfold spectralDensity; fun_prop
  calc
    ‖v‖^2 = ∫ ξ, ‖angularSchwartz V ξ‖^2 ∂spectralMeasure (1-H) := by
      change ‖v.val‖^2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(equivalent_spectral_ae (1-H)).mpr hv] with ξ h
      rw [real_inner_self_eq_norm_sq,h]
    _ = _ := by
      rw [spectralMeasure,
        integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul]
      rfl

private theorem potentialEnergy_dilate {H a : ℝ} (ha : 0 < a) (V : SchwartzMap ℝ ℝ) (ξ : ℝ) :
    potentialEnergyDensity H (schwartzPotentialDilate ha V) ξ =
      a^(2*H+1) * potentialEnergyDensity H V (a⁻¹*ξ) := by
  have hd := spectralDensity_mul_pos (1-H) ha (a⁻¹*ξ)
  rw [mul_inv_cancel_left₀ ha.ne'] at hd
  have hc : a^(1-2*(1-H)) * a^2 = a^(2*H+1) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha, show 1-2*(1-H)+2 = 2*H+1 by ring]
  simp only [potentialEnergyDensity,angularSchwartz_potentialDilate ha V ξ, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ha.le, hd,mul_pow]
  rw [← hc]
  ring

/-- The rescaled potential is again admissible, with the exact squared dual norm
appearing in the lower moment estimate. This applies to every H < 1/2. -/
theorem SchwartzPotentialRep.dilate {H a : ℝ} (hH : H < cap) (ha : 0 < a)
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) :
    ∃ va : dualSpectralSpace H, SchwartzPotentialRep (schwartzPotentialDilate ha V) va ∧
      ‖va‖^2 = a^(2*H+2) * ‖v‖^2 := by
  have hV : MemLp (angularSchwartz V) 2 (spectralMeasure (1-H)) :=
    (Lp.memLp v.val).ae_eq ((equivalent_spectral_ae (1-H)).mpr hv)
  have hi := (potentialEnergy_integrable_iff H V).mpr hV
  have he := (hi.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a^(2*H+1))
  have hVa := (potentialEnergy_integrable_iff H (schwartzPotentialDilate ha V)).mp
    (he.congr (.of_forall fun ξ => (potentialEnergy_dilate ha V ξ).symm))
  obtain ⟨va,hva⟩ := schwartzPotentialRep_of_memLp hH _ hVa
  refine ⟨va,hva,?_⟩
  rw [hva.norm_sq_eq_density,hv.norm_sq_eq_density]
  simp_rw [potentialEnergy_dilate ha V]
  rw [integral_const_mul,Measure.integral_comp_mul_left,inv_inv,abs_of_pos ha,smul_eq_mul,← mul_assoc]
  congr 1
  rw [← Real.rpow_add_one ha.ne',show 2*H+1+1=2*H+2 by ring]

end WXZ
