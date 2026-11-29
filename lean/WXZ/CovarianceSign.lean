import WXZ.WaveSpectralTests
import WXZ.SchwartzPotentialDilation
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! A nonnegative real Schwartz test on which the spatial covariance is negative.
We use the difference of a Gaussian and its spatial compression. -/

noncomputable section
open MeasureTheory Polynomial
namespace WXZ

private theorem gaussian_monomial_bound (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x|^k * Real.exp (-(x^2/2)) ≤ C := by
  refine ⟨max 1 ((2:ℝ)^k * k.factorial), fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · apply le_trans _ (le_max_left _ _)
    simpa using mul_le_mul (pow_le_one₀ (abs_nonneg _) hx (n := k))
      (Real.exp_le_one_iff.mpr (show -(x^2/2) ≤ 0 by nlinarith [sq_nonneg x])) (Real.exp_pos _).le zero_le_one
  · apply le_trans _ (le_max_right _ _)
    have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ x^2/2 by positivity) k
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have he : |x|^k ≤ (x^2)^k := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      nlinarith [sq_abs x, sq_nonneg (|x|-1)]
    calc
      _ ≤ (x^2)^k := he
      _ = (2:ℝ)^k * (x^2/2)^k := by rw [← mul_pow]; ring_nf
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)] at h
        nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^k by positivity)]

private theorem gaussian_polynomial_bound (p : Polynomial ℤ) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x|^k * |aeval x p| * Real.exp (-(x^2/2)) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA⟩ := hp
    obtain ⟨B,hB⟩ := hq
    refine ⟨A+B, fun x => ?_⟩
    rw [map_add]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_add_le (aeval x p) (aeval x q)) (pow_nonneg (abs_nonneg x) k)) (Real.exp_pos (-(x^2/2))).le
    linarith [hA x,hB x]
  | monomial n a =>
    obtain ⟨C,hC⟩ := gaussian_monomial_bound (k+n)
    refine ⟨|(a:ℝ)| * C, fun x => ?_⟩
    simpa [Polynomial.aeval_monomial, abs_mul, abs_pow, pow_add, mul_assoc, mul_comm,
      mul_left_comm] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg (a:ℝ))

private def covarianceGaussian : SchwartzMap ℝ ℝ where
  toFun x := Real.exp (-(x^2/2))
  smooth' := by fun_prop
  decay' k n := by
    obtain ⟨C,hC⟩ := gaussian_polynomial_bound (hermite n) k
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      deriv_gaussian_eq_hermite_mul_gaussian]
    simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_assoc] using hC x

private theorem angularGaussian_positive (ξ : ℝ) : 0 < (angularSchwartz covarianceGaussian ξ).re := by
  have he : angularSchwartz covarianceGaussian ξ =
      ((Real.pi / (1/2)) ^ (1/2 : ℝ) * Real.exp (-ξ^2 / 2) : ℝ) := by
    rw [angularSchwartz_apply, fourierPositive]
    convert fourierIntegral_gaussian (b := ((1/2:ℝ) : ℂ)) (by norm_num) (ξ : ℂ) using 1
    · apply integral_congr_ae
      filter_upwards with x
      change _ * (Real.exp (-(x^2/2)) : ℂ) = _
      rw [Complex.ofReal_exp]
      push_cast
      congr 2 <;> ring
    · push_cast
      rw [Complex.ofReal_cpow (x := Real.pi / (1/2)) (by positivity) (1/2)]
      push_cast
      congr 2
      ring
  rw [he, Complex.ofReal_re]
  positivity

/-- The real spatial covariance distribution on real Schwartz functions, in the
positive angular Fourier convention of the manuscript. -/
def covarianceOnTest (H : ℝ) (φ : SchwartzMap ℝ ℝ) : ℝ :=
  ∫ ξ, (angularSchwartz φ ξ).re ∂spectralMeasure H

/-- A single nonnegative test detects the sign obstruction for every H < 1/2. -/
theorem exists_negative_covariance_test :
    ∃ φ : SchwartzMap ℝ ℝ, (∀ x, 0 ≤ φ x) ∧ ∀ H : ℝ, H < 1/2 → covarianceOnTest H φ < 0 := by
  let g := covarianceGaussian
  let d := schwartzPotentialDilate (show (0:ℝ) < 2 by norm_num) g
  refine ⟨(g+g)+(g+g)-d, fun x => ?_, fun H hH => ?_⟩
  · change 0 ≤ (g x + g x) + (g x + g x) - 2^2 * g (2*x)
    have he : g (2*x) ≤ g x := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    linarith
  · let F := fun ξ : ℝ => (angularSchwartz g ξ).re
    have hi : Integrable F (spectralMeasure H) := (angularSchwartz_integrable hH g).re
    have hp : 0 < ∫ ξ, F ξ ∂spectralMeasure H := by
      apply lt_of_le_of_ne (integral_nonneg fun ξ => (angularGaussian_positive ξ).le)
      intro hz
      have he := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ξ => (angularGaussian_positive ξ).le) hi).mp hz.symm
      obtain ⟨ξ,hξ⟩ := ((spectral_ae_eq_iff hH).mp he).exists
      exact (angularGaussian_positive ξ).ne' hξ
    have emb : MeasurableEmbedding (fun x : ℝ => (2:ℝ)⁻¹*x) := measurableEmbedding_const_smul₀ (by norm_num : (2:ℝ)⁻¹ ≠ 0)
    have hscale := emb.integral_map (μ := spectralMeasure H) F
    rw [spectralMeasure_map_dilate hH (by norm_num), integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)] at hscale
    have hlin (ξ : ℝ) : (angularSchwartz ((g+g)+(g+g)-d) ξ).re =
        (F ξ + F ξ) + (F ξ + F ξ) - (angularSchwartz d ξ).re := by
      simp only [angularSchwartz, F, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_add, map_sub,
        add_apply, sub_apply, Complex.add_re, Complex.sub_re]
    have hd (ξ : ℝ) : (angularSchwartz d ξ).re = 2 * F ((2:ℝ)⁻¹*ξ) := by
      dsimp only [d]
      rw [angularSchwartz_potentialDilate]
      simp [F, Complex.mul_re]
    unfold covarianceOnTest
    simp_rw [hlin]
    have ha : Integrable (fun ξ => F ξ + F ξ) (spectralMeasure H) := hi.add hi
    have hb : Integrable (fun ξ => (F ξ + F ξ) + (F ξ + F ξ)) (spectralMeasure H) := ha.add ha
    have hdint : Integrable (fun ξ => (angularSchwartz d ξ).re) (spectralMeasure H) := (angularSchwartz_integrable hH d).re
    rw [integral_sub hb hdint]
    simp_rw [hd]
    rw [integral_const_mul, ← hscale, integral_add ha ha, integral_add hi hi]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show 1 < -(2*H-2) by linarith)
    rw [Real.rpow_one] at hpow
    nlinarith [mul_lt_mul_of_pos_right hpow hp]

/-- A nonnegative covariance distribution in this family forces H ≥ 1/2
(the nonnegativity hypothesis discussed in Remark 1.5). -/
theorem nonnegative_covariance_requires_half {H : ℝ}
    (h : ∀ φ : SchwartzMap ℝ ℝ, (∀ x, 0 ≤ φ x) → 0 ≤ covarianceOnTest H φ) :
    1/2 ≤ H := by
  by_contra! hlo
  obtain ⟨φ,hφ,hneg⟩ := exists_negative_covariance_test
  exact (hneg H hlo).not_ge (h φ hφ)

/-- The convolution square of a nonnegative kernel, evaluated against a test
as a double integral, cannot represent the rough covariance. -/
theorem no_nonnegative_covariance_square {H : ℝ} (hH : H < 1/2) :
    ¬ ∃ K : ℝ → ℝ, (∀ x, 0 ≤ K x) ∧ ∀ φ : SchwartzMap ℝ ℝ,
      covarianceOnTest H φ = ∫ x, ∫ y, φ (x+y) * K x * K y := by
  rintro ⟨K,hK,hr⟩
  apply hH.not_ge (nonnegative_covariance_requires_half (fun φ hφ => ?_))
  rw [hr]
  exact integral_nonneg fun x => integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (hφ _) (hK x)) (hK y)

open Filter
open scoped Topology

theorem homogeneous_moment_scale (H p t : ℝ) :
    (p-1)^(1/(3-(2-2*H))) * t^((4-(2-2*H))/(3-(2-2*H))) =
      MomentLimits.scale H (p,t) := by
  simp only [MomentLimits.scale]
  ring_nf

/-- The polynomial cost of the temporal-frequency comparison vanishes at root scale. -/
theorem frequency_loss_root {C : ℝ} (hC : 0 < C) (H : ℝ) :
    Tendsto (fun n : ℕ => (C * (n:ℝ)^(3/2-H))^(1/(n:ℝ))) atTop (𝓝 1) := by
  have hc : Tendsto (fun n : ℕ => C^(1/(n:ℝ))) atTop (𝓝 1) := by
    simp_rw [one_div]
    exact ((continuous_iff_continuousAt.mpr fun _ => Real.continuousAt_const_rpow hC.ne').tendsto'
      0 1 (Real.rpow_zero C)).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hn := tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hc.mul (hn.rpow_const (p := 3/2-H) (.inl one_ne_zero))
  simpa only [Function.comp_apply, Real.one_rpow, mul_one] using h.congr
    (fun n => by dsimp; rw [Real.mul_rpow hC.le (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm (1/(n:ℝ))])

end WXZ
