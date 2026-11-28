import WXZ.SecondWaveTransform

/-! The instantaneous displacement kernel in Remark 2.4. Translating the sine by a
quarter period turns it into a cosine, recovering the harmonic tail at the critical index. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WXZ

private theorem not_integrableOn_sin_sq_div {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun z : ℝ => Real.sin (r*z)^2 / z) (Ioi 1) := by
  intro h
  let g := (Ioi (1:ℝ)).indicator (fun z => Real.sin (r*z)^2 / z)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr h
  let k := Real.pi/(2*r)
  have hk : 0 < k := div_pos Real.pi_pos (mul_pos two_pos hr)
  have hshift : Integrable (fun z => g (z+k)) :=
    (measurePreserving_add_right volume k).integrable_comp_of_integrable hg
  let a := max 1 k
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := a) (s := -1) le_rfl
  apply (hg.add (hshift.const_mul 2)).integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := a))] with z hz
  have hz1 : 1 < z := (le_max_left _ _).trans_lt hz
  have hkz : k < z := (le_max_right _ _).trans_lt hz
  have hzpos : 0 < z := zero_lt_one.trans hz1
  have hzk : 1 < z+k := by linarith
  have hangle : r*(z+k) = r*z+Real.pi/2 := by dsimp [k]; field_simp
  change ‖z^(-1:ℝ)‖ ≤ g z + 2 * g (z+k)
  rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le)]
  simp only [g, Set.indicator_of_mem (show z ∈ Ioi (1:ℝ) from hz1),
    Set.indicator_of_mem (show z+k ∈ Ioi (1:ℝ) from hzk), hangle, Real.sin_add_pi_div_two]
  have he : Real.cos (r*z)^2 / z ≤ 2 * (Real.cos (r*z)^2 / (z+k)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hzpos (by linarith : 0 < z+k)]
    nlinarith [mul_nonneg (sq_nonneg (Real.cos (r*z))) (sub_nonneg.mpr hkz.le)]
  calc
    z⁻¹ = Real.sin (r*z)^2 / z + Real.cos (r*z)^2 / z := by
      rw [← add_div, Real.sin_sq_add_cos_sq, one_div]
    _ ≤ _ := add_le_add_right he _

private def waveWeight (H r ξ : ℝ) : ℝ := |ξ|^(1-2*H) * (r*Real.sinc (r*ξ))^2

private theorem waveWeight_eq {r ξ : ℝ} (hr : 0 < r) (hξ : 0 < ξ) (H : ℝ) :
    waveWeight H r ξ = Real.sin (r*ξ)^2 * ξ^(-1-2*H) := by
  have hsin : r*Real.sinc (r*ξ) = Real.sin (r*ξ)/ξ := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero hr.ne' hξ.ne')]
    field_simp
  unfold waveWeight
  have hp : ξ^(-1-2*H) = ξ^(1-2*H) / ξ^2 := calc
    _ = ξ^((1-2*H)-2) := congrArg (ξ^·) (by ring : -1-2*H = (1-2*H)-2)
    _ = _ := by rw [Real.rpow_sub hξ, Real.rpow_two]
  rw [hsin, abs_of_pos hξ, div_pow, hp]
  ring

private theorem wave_memLp_iff_weight (H : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    MemLp (fun ξ => fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ) 2 (spectralMeasure H) ↔
      Integrable (waveWeight H r) := by
  have he (ξ : ℝ) : fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ =
      angularPhase ξ x * ((r*Real.sinc (r*ξ) : ℝ) : ℂ) := shifted_wave_transform hr x ξ
  simp_rw [he]
  have hm : Measurable (fun ξ : ℝ => angularPhase ξ x * ((r*Real.sinc (r*ξ) : ℝ):ℂ)) := by
    unfold angularPhase; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, spectralMeasure,
    integrable_withDensity_iff_integrable_smul₀' (by unfold spectralDensity; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hphase (ξ : ℝ) : ‖angularPhase ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul, norm_mul,
    hphase, one_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_mul, sq_abs]
  simp only [spectralDensity, div_eq_inv_mul, mul_assoc]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero))) _

/-- The translated instantaneous wave kernel belongs to the spectral L² space exactly
for positive H in the paper's rough regime. -/
theorem instantaneousWave_memLp_iff {H r : ℝ} (hH : H < 1/2) (hr : 0 < r) (x : ℝ) :
    MemLp (fun ξ => fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ) 2 (spectralMeasure H) ↔ 0 < H := by
  rw [wave_memLp_iff_weight H hr.le x]
  have hc : Continuous (waveWeight H r) := by
    unfold waveWeight
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ 1-2*H)).comp continuous_abs).mul
      ((continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).pow 2)
  constructor
  · intro hi
    by_contra! hn
    apply not_integrableOn_sin_sq_div hr
    apply hi.integrableOn.mono' ((show Measurable (fun z : ℝ => Real.sin (r*z)^2 / z) by fun_prop).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with z hz
    have hpos : 0 < z := zero_lt_one.trans hz
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpos.le), waveWeight_eq hr hpos, div_eq_mul_inv,
      ← Real.rpow_neg_one z]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)) (sq_nonneg _)
  · intro hp
    have htail : IntegrableOn (waveWeight H r) (Ioi 1) := by
      apply ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith : -1-2*H < -1)).mono' hc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with z hz
      have hpos : 0 < z := zero_lt_one.trans hz
      rw [waveWeight_eq hr hpos, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hpos.le _)
        (by nlinarith [Real.sin_sq_add_cos_sq (r*z), sq_nonneg (Real.cos (r*z))])
    have hneg : IntegrableOn (waveWeight H r) (Iio (-1)) := by
      have htail' : IntegrableOn (waveWeight H r) (Ioi (-(-1:ℝ))) := by simpa using htail
      simpa only [waveWeight, abs_neg, mul_neg, Real.sinc_neg] using! htail'.comp_neg_Iio
    have hfull := (hneg.union (hc.integrableOn_Icc (a := -1) (b := 1))).union htail
    rwa [show (Iio (-1:ℝ) ∪ Icc (-1) 1) ∪ Ioi 1 = univ by ext y; simp, integrableOn_univ] at hfull

/-- The actual extended squared Fourier norm, including the angular-frequency normalization. -/
theorem instantaneousWave_energy_eq (H : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ‖^2)
      ∂spectralMeasure H) = ENNReal.ofReal ((2*Real.pi)⁻¹) *
      ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.sin (r*ξ)^2 / |ξ|^(1+2*H)) := by
  have he (ξ : ℝ) : fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ =
      angularPhase ξ x * ((r*Real.sinc (r*ξ) : ℝ) : ℂ) := shifted_wave_transform hr.le x ξ
  have hnorm (ξ : ℝ) : ‖fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ‖^2 =
      (r*Real.sinc (r*ξ))^2 := by
    rw [he, norm_mul, show ‖angularPhase ξ x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [spectralMeasure, lintegral_withDensity_eq_lintegral_mul _ (by unfold spectralDensity; fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  have hw {z : ℝ} (hz : 0 < z) : waveWeight H r z = Real.sin (r*z)^2 / |z|^(1+2*H) := by
    rw [waveWeight_eq hr hz, abs_of_pos hz, show -1-2*H = -(1+2*H) by ring, Real.rpow_neg hz.le, div_eq_mul_inv]
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with z hz
  have hza : waveWeight H r z = Real.sin (r*z)^2 / |z|^(1+2*H) := by
    rcases lt_or_gt_of_ne hz with hn | hp
    · simpa [waveWeight, mul_neg, Real.sinc_neg, Real.sin_neg] using hw (neg_pos.mpr hn)
    · exact hw hp
  change ENNReal.ofReal (spectralDensity H z) * ENNReal.ofReal ((r*Real.sinc (r*z))^2) =
    ENNReal.ofReal ((2*Real.pi)⁻¹) * ENNReal.ofReal (Real.sin (r*z)^2 / |z|^(1+2*H))
  rw [← ENNReal.ofReal_mul (spectralDensity_nonneg H z),
    ← ENNReal.ofReal_mul (show 0 ≤ (2*Real.pi)⁻¹ by positivity)]
  rw [← hza]
  unfold spectralDensity waveWeight
  congr 1
  ring

/-- Infinite instantaneous energy on and below the logarithmic threshold. -/
theorem instantaneousWave_energy_eq_top {H r : ℝ} (hH : H ≤ 0) (hr : 0 < r) (x : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ‖^2)
      ∂spectralMeasure H) = ⊤ := by
  by_contra hn
  have hm : Measurable (fun ξ => fourierPositive (fun y => (waveKernel r (x-y) : ℂ)) ξ) := by
    change Measurable (fun ξ => ∫ y, angularPhase ξ y * (waveKernel r (x-y) : ℂ))
    simp_rw [shifted_wave_transform hr.le]
    unfold angularPhase
    fun_prop
  apply (not_lt_of_ge hH) ((instantaneousWave_memLp_iff (by linarith) hr x).mp ?_)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  exact ⟨(hm.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr (lt_top_iff_ne_top.mpr hn)⟩

end WXZ
