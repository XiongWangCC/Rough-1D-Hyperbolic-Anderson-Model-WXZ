import WXZ.WaveFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The complex Laplace transform of the one-dimensional wave multiplier (WXZ, Lapa). -/

noncomputable section

open Complex MeasureTheory Set

namespace WXZ

/-- The integrand uses the continuous value `r` of the Fourier multiplier at zero frequency. -/
def dampedWaveMultiplier (z : ℂ) (ξ r : ℝ) : ℂ :=
  Complex.exp (-z * r) * ((r * Real.sinc (r * ξ) : ℝ) : ℂ)

private theorem dampedWave_bound (z : ℂ) (ξ r : ℝ) (hr : 0 ≤ r) :
    ‖dampedWaveMultiplier z ξ r‖ ≤ r * Real.exp (-z.re * r) := by
  simp only [dampedWaveMultiplier, norm_mul, Complex.norm_exp,
    Complex.neg_re, Complex.re_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]
  rw [mul_comm r (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr (Real.abs_sinc_le_one _))
    (Real.exp_pos _).le

private theorem dampedWave_majorant (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (fun r : ℝ => r * Real.exp (-z.re * r)) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -(z.re / 2)) (by linarith) 0
  refine Integrable.mono' (h.const_mul (2 / z.re)) ?_ ?_
  · exact (by fun_prop : Continuous (fun r : ℝ => r * Real.exp (-z.re * r))).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    refine .of_forall fun r hr => ?_
    have hr' : 0 < r := hr
    have he : r ≤ (2 / z.re) * Real.exp (z.re / 2 * r) := by
      have hexp := Real.add_one_le_exp (z.re / 2 * r)
      rw [div_mul_eq_mul_div, le_div_iff₀ hz]
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hr'.le (Real.exp_pos _).le)]
    calc
      _ ≤ ((2 / z.re) * Real.exp (z.re / 2 * r)) * Real.exp (-z.re * r) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem dampedWaveMultiplier_integrableOn (z : ℂ) (hz : 0 < z.re) (ξ : ℝ) :
    IntegrableOn (dampedWaveMultiplier z ξ) (Ioi 0) := by
  refine Integrable.mono' (dampedWave_majorant z hz) ?_ ?_
  · exact (by unfold dampedWaveMultiplier; fun_prop : Continuous (dampedWaveMultiplier z ξ)).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr <|
      .of_forall fun r hr => dampedWave_bound z ξ r (le_of_lt hr)

private theorem resolvent_nonzero (z : ℂ) (hz : 0 < z.re) (ξ : ℝ) :
    z ^ 2 + (ξ : ℂ) ^ 2 ≠ 0 := by
  have hm : z - (ξ : ℂ) * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hp : z + (ξ : ℂ) * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  convert mul_ne_zero hm hp using 1
  linear_combination (ξ : ℂ)^2 * Complex.I_sq

private theorem laplace_wave_ne_zero (z : ℂ) (hz : 0 < z.re) {ξ : ℝ} (hξ : ξ ≠ 0) :
    (∫ r in Ioi 0, dampedWaveMultiplier z ξ r) = 1 / (z ^ 2 + (ξ : ℂ) ^ 2) := by
  let m : ℂ := -z - (ξ : ℂ) * I
  let p : ℂ := -z + (ξ : ℂ) * I
  have hm : m.re < 0 := by simp [m]; linarith
  have hp : p.re < 0 := by simp [p]; linarith
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  have pointwise (r : ℝ) : dampedWaveMultiplier z ξ r =
      ((Complex.exp (m * r) - Complex.exp (p * r)) * I) / (2 * (ξ : ℂ)) := by
    have hs : r * Real.sinc (r * ξ) = Real.sin (r * ξ) / ξ := by
      by_cases hr : r = 0
      · simp [hr]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hr hξ)]
        field_simp [hr, hξ]
    rw [dampedWaveMultiplier, hs, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
    simp only [Complex.ofReal_mul]
    rw [show m * (r : ℂ) = -z * r + -(r * (ξ : ℂ)) * I by dsimp [m]; ring,
        show p * (r : ℂ) = -z * r + r * (ξ : ℂ) * I by dsimp [p]; ring,
        Complex.exp_add, Complex.exp_add]
    field_simp [hξc]
  simp_rw [pointwise]
  rw [integral_div, integral_mul_const, integral_sub (integrableOn_exp_mul_complex_Ioi hm 0)
    (integrableOn_exp_mul_complex_Ioi hp 0), integral_exp_mul_complex_Ioi hm,
    integral_exp_mul_complex_Ioi hp]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  change (((-1) / m - (-1) / p) * I) / (2 * (ξ : ℂ)) = 1 / (z ^ 2 + (ξ : ℂ) ^ 2)
  have hfac : z ^ 2 + (ξ : ℂ) ^ 2 = m * p := by
    dsimp [m, p]
    linear_combination (ξ : ℂ)^2 * Complex.I_sq
  have hd : (m - p) * I = 2 * (ξ : ℂ) := by
    dsimp [m, p]
    linear_combination -2 * (ξ : ℂ) * Complex.I_sq
  calc
    _ = ((m - p) * I) / ((2 * (ξ : ℂ)) * (m * p)) := by
      field_simp [hξc, hm0, hp0]
      ring
    _ = _ := by rw [hd, hfac]; field_simp [hξc, hm0, hp0]

/-- WXZ's formula `Lapa` on the whole open right half-plane, including frequency zero. -/
theorem wave_laplace (z : ℂ) (hz : 0 < z.re) (ξ : ℝ) :
    (∫ r in Ioi 0, dampedWaveMultiplier z ξ r) = 1 / (z ^ 2 + (ξ : ℂ) ^ 2) := by
  have hc : Continuous fun η : ℝ => ∫ r in Ioi 0, dampedWaveMultiplier z η r := by
    apply continuous_of_dominated (bound := fun r => r * Real.exp (-z.re * r))
    · intro η
      exact (dampedWaveMultiplier_integrableOn z hz η).aestronglyMeasurable
    · intro η
      exact (ae_restrict_iff' measurableSet_Ioi).mpr <|
        .of_forall fun r hr => dampedWave_bound z η r (le_of_lt hr)
    · exact dampedWave_majorant z hz
    · exact .of_forall fun r => by unfold dampedWaveMultiplier; fun_prop
  have hr : Continuous fun η : ℝ => 1 / (z ^ 2 + (η : ℂ) ^ 2) := by
    exact continuous_const.div (by fun_prop) (resolvent_nonzero z hz)
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc hr
    (fun η hη => laplace_wave_ne_zero z hz hη)) ξ

/-- The integral for the actual spatial Fourier transform in the normalization of WXZ. -/
theorem fourierPositive_waveKernel_laplace (z : ℂ) (hz : 0 < z.re) (ξ : ℝ) :
    IntegrableOn (fun r : ℝ => Complex.exp (-z * r) *
      fourierPositive (fun x => (waveKernel r x : ℂ)) ξ) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), Complex.exp (-z * r) *
      fourierPositive (fun x => (waveKernel r x : ℂ)) ξ) = 1 / (z ^ 2 + (ξ : ℂ) ^ 2) := by
  have he : EqOn (dampedWaveMultiplier z ξ)
      (fun r : ℝ => Complex.exp (-z * r) * fourierPositive (fun x => (waveKernel r x : ℂ)) ξ)
      (Ioi 0) := fun r hr => by
    simp only [dampedWaveMultiplier, fourierPositive_waveKernel (le_of_lt hr)]
  exact ⟨(dampedWaveMultiplier_integrableOn z hz ξ).congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he).symm.trans (wave_laplace z hz ξ)⟩

end WXZ
