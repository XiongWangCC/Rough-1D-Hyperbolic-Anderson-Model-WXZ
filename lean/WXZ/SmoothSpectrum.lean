import WXZ.SpectralThreshold
import WXZ.Plancherel

/-! Test functions and the white endpoint in the spectral comparison with BCC22. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ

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

end WXZ
