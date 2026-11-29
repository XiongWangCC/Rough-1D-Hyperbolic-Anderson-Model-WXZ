import WXZ.SpectralIntegrability
import WXZ.Plancherel

/-! Test functions and the white endpoint in the spectral comparison with BCC22. -/
noncomputable section
open Set Real MeasureTheory
open scoped ENNReal
namespace WXZ

/-- Half and one are the two public upper cutoffs used by the rough and
full-range statements. In shared proofs the cutoff is inferred from H < cap. -/
instance : Fact ((1/2:ℝ) ≤ 1) := ⟨by norm_num⟩
instance : Fact ((1:ℝ) ≤ 1) := ⟨le_rfl⟩


theorem spectralMeasure_white :
    spectralMeasure (1/2) = ENNReal.ofReal (1/(2*Real.pi)) • (volume : Measure ℝ) := by
  unfold spectralMeasure spectralDensity
  norm_num [withDensity_const]

/-- Temperate growth through the locally singular Riesz range. -/
theorem spectralMeasure_temperate_lt_one {H : ℝ} (hH : H < 1) :
    (spectralMeasure H).HasTemperateGrowth := by
  by_cases hlo : H < 1/2
  · exact spectralMeasure_temperate hlo
  refine ⟨⟨4, ?_⟩⟩
  have hm : Measurable (fun x => ENNReal.ofReal (spectralDensity H x)) := by
    unfold spectralDensity
    fun_prop
  norm_num only [Nat.cast_ofNat]
  rw [spectralMeasure, integrable_withDensity_iff_integrable_smul₀' (μ := volume)
    (g := fun x : ℝ => (1+‖x‖)^(-(4:ℝ))) hm.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul]
  have hi := (spectralThreshold_iff hH (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  apply hi.mono_nonneg (Measurable.aestronglyMeasurable (by unfold spectralDensity; fun_prop))
    (.of_forall fun x => mul_nonneg (spectralDensity_nonneg _ _) (Real.rpow_nonneg (by positivity) _))
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two]
  rw [← div_eq_mul_inv]
  apply div_le_div₀ (Real.rpow_nonneg (abs_nonneg x) _) _ (by positivity) _
  · exact div_le_self (Real.rpow_nonneg (abs_nonneg x) _) (by linarith [Real.two_le_pi])
  · have hx : 1+x^2 ≤ (1+|x|)^2 := by nlinarith [sq_abs x,abs_nonneg x]
    calc
      _ ≤ ((1+|x|)^2)^2 := pow_le_pow_left₀ (by positivity) hx 2
      _ = _ := by norm_num [← pow_mul, Real.rpow_ofNat]

theorem fourierPositive_memLp_spectral_lt_one {H : ℝ} (hH : H < 1) (φ : SchwartzMap ℝ ℝ) :
    MemLp (fourierPositive (fun x => (φ x : ℂ))) 2 (spectralMeasure H) := by
  let := spectralMeasure_temperate_lt_one hH
  rw [show fourierPositive (fun x => (φ x : ℂ)) = (angularSchwartz φ : ℝ → ℂ) from
    funext fun ξ => (angularSchwartz_apply φ ξ).symm]
  exact (angularSchwartz φ).memLp 2 _

/-- The endpoint test energy agrees with the spatial white-noise energy. -/
theorem white_test_energy (φ : SchwartzMap ℝ ℝ) :
    (∫ ξ, ‖fourierPositive (fun x => (φ x : ℂ)) ξ‖^2 ∂spectralMeasure (1/2)) =
      ∫ x, (φ x)^2 := by
  let f := φ.postcompCLM Complex.ofRealCLM
  have h := fourierPositive_plancherel f.integrable (f.memLp 2 volume)
  rw [spectralMeasure_white, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, one_div]
  have hf : (f : ℝ → ℂ) = fun x => (φ x : ℂ) := rfl
  rw [hf] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  simp [Real.norm_eq_abs]

theorem spectralDensity_measurable (H : ℝ) : Measurable (spectralDensity H) := by
  unfold spectralDensity
  fun_prop

/-- Finite spectral mass on compacts, including the integrable singularity at zero. -/
theorem spectralMeasure_finiteOnCompacts_lt_one {H : ℝ} (hH : H < 1) :
    IsFiniteMeasureOnCompacts (spectralMeasure H) := by
  obtain ⟨n,hn⟩ := (spectralMeasure_temperate_lt_one hH).exists_integrable
  constructor
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  let w := fun x : ℝ => (1+‖x‖)^(-(n:ℝ))
  have hc : Continuous w := by
    apply Continuous.rpow_const (continuous_const.add continuous_norm)
    exact fun x => Or.inl (show (1:ℝ)+‖x‖ ≠ 0 from (by positivity : 0 < (1:ℝ)+‖x‖).ne')
  obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hp (x : ℝ) : 0 < w x := by dsimp [w]; positivity
  refine (measure_mono (t := {x | w z ≤ ‖w x‖}) ?_).trans_lt (hn.measure_norm_ge_lt_top (hp z))
  intro x hx
  change w z ≤ ‖w x‖
  rw [Real.norm_of_nonneg (hp x).le]; exact hm hx

def lowWeight (H ξ : ℝ) := |ξ|^(1-2*H)/(1+ξ^2)

theorem spectralDensity_integrableOn_Icc {H : ℝ} (hu : H<1) (a b : ℝ) :
    IntegrableOn (spectralDensity H) (Icc a b) := by
  let := spectralMeasure_finiteOnCompacts_lt_one hu
  refine ⟨(spectralDensity_measurable H).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (spectralDensity_nonneg H))]
  have h := (isCompact_Icc (a := a) (b := b)).measure_lt_top (μ := spectralMeasure H)
  rwa [spectralMeasure,withDensity_apply _ measurableSet_Icc] at h

/-- Control the spectral energy of a bounded Fourier multiplier by its
unweighted square energy and the integrable mass near the origin. -/
theorem smooth_bounded_multiplier_energy {H : ℝ} (hlo : 1/2 ≤ H) (hhi : H < 1)
    {F : ℝ → ℂ} (hmeas : Measurable F) (hF : ∀ ξ, ‖F ξ‖ ≤ 1)
    (hsq : Integrable (fun ξ => ‖F ξ‖^2)) :
    MemLp F 2 (spectralMeasure H) ∧ (∫ ξ, ‖F ξ‖^2 ∂spectralMeasure H) ≤
      2*(∫ ξ : ℝ, |ξ|^(1-2*H)/(1+ξ^2)) + (2*π)⁻¹*∫ ξ, ‖F ξ‖^2 := by
  have hlow : Integrable (lowWeight H) := by
    unfold lowWeight
    simpa only [rpow_one] using (spectralThreshold_iff hhi (by norm_num : (0:ℝ)<1)).mpr (by linarith)
  let d := (2*π)⁻¹
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := by dsimp [d]; exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hmajor := (hlow.const_mul 2).add (hsq.const_mul d)
  have hbound (ξ : ℝ) : spectralDensity H ξ * ‖F ξ‖^2 ≤ 2*lowWeight H ξ + d*‖F ξ‖^2 := by
    let w := |ξ|^(1-2*H)
    have hw : 0 ≤ w := rpow_nonneg (abs_nonneg _) _
    have he : spectralDensity H ξ = w*d := by rfl
    by_cases hξ : |ξ| ≤ 1
    · have hs : ‖F ξ‖^2 ≤ 1 := by nlinarith [sq_nonneg (‖F ξ‖),sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr (hF ξ)]
      have hc : spectralDensity H ξ * ‖F ξ‖^2 ≤ w :=
        (mul_le_of_le_one_right (spectralDensity_nonneg _ _) hs).trans (he.le.trans (mul_le_of_le_one_right hw hd₁))
      have hg' : ξ^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
      have hh : w ≤ 2*lowWeight H ξ := by
        change w ≤ 2*(w/(1+ξ^2))
        rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hw (sub_nonneg.mpr hg')]
      linarith [hc.trans hh,mul_nonneg hd₀.le (sq_nonneg ‖F ξ‖)]
    · have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hξ) (by linarith)
      have hh := mul_le_mul_of_nonneg_right (show spectralDensity H ξ ≤ d by rw [he]; exact mul_le_of_le_one_left hd₀.le hw1) (sq_nonneg ‖F ξ‖)
      have hlow' : 0 ≤ lowWeight H ξ := div_nonneg hw (by positivity)
      linarith
  have hI : Integrable (fun ξ => spectralDensity H ξ * ‖F ξ‖^2) :=
    hmajor.mono_nonneg (Measurable.aestronglyMeasurable (by unfold spectralDensity; fun_prop))
      (.of_forall fun ξ => mul_nonneg (spectralDensity_nonneg _ _) (sq_nonneg _)) (.of_forall hbound)
  have hm : MemLp F 2 (spectralMeasure H) := by
    rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable,spectralMeasure,
      integrable_withDensity_iff_integrable_smul₀' (by unfold spectralDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _),smul_eq_mul] using hI
  refine ⟨hm,?_⟩
  have hchange := integral_withDensity_eq_integral_toReal_smul (μ := volume)
    (show Measurable (fun ξ => ENNReal.ofReal (spectralDensity H ξ)) by unfold spectralDensity; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) (fun ξ => ‖F ξ‖^2)
  rw [spectralMeasure,hchange]
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _),smul_eq_mul]
  have hest := integral_mono hI hmajor hbound
  change _ ≤ ∫ ξ, 2*lowWeight H ξ+d*‖F ξ‖^2 at hest
  rw [integral_add (hlow.const_mul 2) (hsq.const_mul d),integral_const_mul,integral_const_mul] at hest
  exact hest

end WXZ
