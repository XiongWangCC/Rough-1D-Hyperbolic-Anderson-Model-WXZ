import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The one-dimensional displacement kernel in WXZ, using the paper's
positive-sign unnormalized Fourier transform. Frequencies are angular. -/

noncomputable section

open Set MeasureTheory Real
open scoped Interval

namespace WXZ

def waveKernel (t x : ℝ) : ℝ :=
  (Ioo (-t) t).indicator (fun _ => 1 / 2) x

def fourierPositive (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp ((ξ * x : ℝ) * Complex.I) * f x

theorem waveKernel_integrable (t : ℝ) : Integrable (waveKernel t) := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  exact integrableOn_const (C := (1 / 2 : ℝ)) measure_Ioo_lt_top.ne

private theorem angularIntegral (t ξ : ℝ) :
    (∫ x in -t..t, Complex.exp ((ξ * x : ℝ) * Complex.I)) =
      ((2 * t * Real.sinc (t * ξ) : ℝ) : ℂ) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
    ring
  change (∫ x in -t..t, (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) (ξ * x)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) hξ, mul_neg, integral_exp_mul_I_eq_sinc,
    Complex.real_smul, mul_comm ξ t]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hξ]

/-- The factor in the ordered chaos kernels, including its value t at ξ=0. -/
theorem fourierPositive_waveKernel {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    fourierPositive (fun x => (waveKernel t x : ℂ)) ξ = ((t * Real.sinc (t * ξ) : ℝ) : ℂ) := by
  have hind (x : ℝ) : Complex.exp ((ξ * x : ℝ) * Complex.I) * (waveKernel t x : ℂ) =
      (Ioo (-t) t).indicator (fun y : ℝ => (1 / 2 : ℂ) *
        Complex.exp ((ξ * y : ℝ) * Complex.I)) x := by
    by_cases hx : x ∈ Ioo (-t) t <;> simp [waveKernel, hx, mul_comm]
  simp only [fourierPositive, hind]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -t ≤ t),
    angularIntegral]
  push_cast
  ring

end WXZ
