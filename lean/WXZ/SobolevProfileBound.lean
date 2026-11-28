import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The pointwise one-dimensional Sobolev estimate for smooth compactly supported profiles. -/

open MeasureTheory Set

namespace WXZ

/-- Equation `g_sup`, in squared form, for every real compactly supported `C¹` function. -/
theorem sq_abs_le_two_mul_lpNorm_mul_lpNorm_deriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : ℝ) :
    |φ x| ^ 2 ≤ 2 * lpNorm φ 2 volume * lpNorm (deriv φ) 2 volume := by
  have hd (y : ℝ) : deriv (fun z => φ z * φ z) y = 2 * (φ y * deriv φ y) := by
    have hy := hφ.differentiable one_ne_zero y
    rw [deriv_fun_mul hy hy]
    ring
  have hFTC : (∫ y in Iic x, 2 * (φ y * deriv φ y)) = φ x ^ 2 := by
    simpa only [hd, Pi.mul_apply, pow_two] using
      HasCompactSupport.integral_Iic_deriv_eq (hφ.mul hφ) hc.mul_right x
  have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd₂ : MemLp (deriv φ) 2 volume :=
    (hφ.continuous_deriv le_rfl).memLp_of_hasCompactSupport hc.deriv
  have hprod : Integrable (fun y => ‖φ y‖ * ‖deriv φ y‖) volume :=
    hφ₂.norm.integrable_mul hd₂.norm
  have hholder : (∫ y, ‖φ y‖ * ‖deriv φ y‖) ≤ lpNorm φ 2 volume * lpNorm (deriv φ) 2 volume := by
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hφ₂ : MemLp φ (ENNReal.ofReal 2) volume)
      (by simpa using hd₂ : MemLp (deriv φ) (ENNReal.ofReal 2) volume)
    simp only [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      hφ₂.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num)
      (by norm_num) hd₂.aestronglyMeasurable]
    simpa only [one_div, ENNReal.toReal_ofNat] using h
  have hset : (∫ y in Iic x, ‖φ y‖ * ‖deriv φ y‖) ≤ ∫ y, ‖φ y‖ * ‖deriv φ y‖ :=
    setIntegral_le_integral hprod (.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    |φ x| ^ 2 = ‖∫ y in Iic x, 2 * (φ y * deriv φ y)‖ := by
      rw [hFTC, Real.norm_eq_abs, abs_pow]
    _ ≤ ∫ y in Iic x, ‖2 * (φ y * deriv φ y)‖ := norm_integral_le_integral_norm _
    _ = 2 * ∫ y in Iic x, ‖φ y‖ * ‖deriv φ y‖ := by simp [norm_mul, integral_const_mul]
    _ ≤ 2 * (lpNorm φ 2 volume * lpNorm (deriv φ) 2 volume) :=
      mul_le_mul_of_nonneg_left (hset.trans hholder) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end WXZ
