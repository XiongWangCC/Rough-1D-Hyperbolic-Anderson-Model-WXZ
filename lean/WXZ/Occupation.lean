import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cutoff Brownian interaction starts with a pathwise statement. We
take the Fourier transform of the occupation measure itself, so no assumption
about the Sobolev regularity of an individual local time is needed. -/

noncomputable section

open Set MeasureTheory Complex
open scoped Interval ComplexConjugate

namespace WXZ.Occupation

def occupationMeasure (path : ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  Measure.map path (volume.restrict (Ioc 0 t))

def multiplier (path : ℝ → ℝ) (t ξ : ℝ) : ℂ :=
  ∫ r in 0..t, Complex.exp (((ξ * path r : ℝ) : ℂ) * I)

theorem multiplier_eq_fourier {path : ℝ → ℝ} (hp : Measurable path)
    {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    multiplier path t ξ =
      ∫ x, Complex.exp (((ξ * x : ℝ) : ℂ) * I) ∂occupationMeasure path t := by
  rw [occupationMeasure, integral_map hp.aemeasurable (by fun_prop),
    multiplier, intervalIntegral.integral_of_le ht]

theorem multiplier_norm_le (path : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    ‖multiplier path t ξ‖ ≤ t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun r => Complex.exp (((ξ * path r : ℝ) : ℂ) * I))
    (fun r _ => (Complex.norm_exp_ofReal_mul_I _).le)
  simpa [multiplier, abs_of_nonneg ht] using h

theorem multiplier_continuous {path : ℝ → ℝ} (hp : Continuous path) (t : ℝ) :
    Continuous (multiplier path t) := by
  unfold multiplier
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

def interaction (H R : ℝ) (p q : ℝ → ℝ) (s t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℝ) : ℝ) •
    ∫ ξ in -R..R, ((|ξ| ^ (1 - 2*H) : ℝ) : ℂ) * multiplier p s ξ * conj (multiplier q t ξ)

theorem interaction_integrable {H : ℝ} (hH : H < 1/2) (R s t : ℝ)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
    IntervalIntegrable (fun ξ => ((|ξ| ^ (1-2*H) : ℝ) : ℂ) * multiplier p s ξ *
      conj (multiplier q t ξ)) volume (-R) R := by
  have ha : 0 < 1 - 2*H := by linarith
  have hp' := multiplier_continuous hp s
  have hq' := multiplier_continuous hq t
  apply Continuous.intervalIntegrable
  fun_prop (disch := positivity)

/-- The cutoff bound in WXZ Remark 3.1, for all nonnegative times. -/
theorem interaction_norm_le {H R s t : ℝ} (hH : H < 1/2) (hR : 0 < R)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (p q : ℝ → ℝ) :
    ‖interaction H R p q s t‖ ≤ (1 / Real.pi) * R ^ (2 - 2*H) * s * t := by
  have ha : 0 < 1 - 2*H := by linarith
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (C := R ^ (1-2*H) * s * t)
      (f := fun ξ => ((|ξ| ^ (1-2*H) : ℝ) : ℂ) * multiplier p s ξ * conj (multiplier q t ξ))
      (fun ξ hξ => by
        have hi : |ξ| ≤ R := by
          rw [uIoc_of_le (by linarith)] at hξ
          exact abs_le.mpr ⟨hξ.1.le, hξ.2⟩
        simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        gcongr
        · exact multiplier_norm_le p hs ξ
        · exact multiplier_norm_le q ht ξ)
  rw [interaction, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [abs_of_nonneg (by linarith : 0 ≤ R - -R),
    show 2 - 2*H = (1-2*H) + 1 by ring, Real.rpow_add_one hR.ne']
  apply le_of_eq
  ring
end WXZ.Occupation
