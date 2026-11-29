import WXZ.SmoothSpectrum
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

namespace WXZ.BrownianModel
open Set MeasureTheory
open scoped ENNReal ComplexConjugate
variable {cap : ℝ} [Fact (cap ≤ 1)]
theorem finite_spectral_restriction {H R : ℝ} (hH : H < cap) {B : Set ℝ}
    (hm : MeasurableSet B) (hb : B ⊆ Icc (-R) R) :
    IsFiniteMeasure ((spectralMeasure H).restrict B) := by
  apply isFiniteMeasure_restrict.2
  rw [spectralMeasure, withDensity_apply _ hm]
  exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun x => spectralDensity_nonneg H x)).1
    ((spectralDensity_integrableOn_Icc (hH.trans_le Fact.out) (-R) R).mono_set hb).hasFiniteIntegral).ne

theorem band_interaction {H R : ℝ} (hH : H < cap) (hR : 0 ≤ R)
    (p q : ℝ → ℝ) (s t : ℝ) :
    Occupation.interaction H R p q s t = ∫ ξ in Ioc (-R) R,
      Occupation.multiplier p s ξ * conj (Occupation.multiplier q t ξ) ∂spectralMeasure H := by
  rw [Occupation.interaction, intervalIntegral.integral_of_le (by linarith), spectralMeasure,
    restrict_withDensity measurableSet_Ioc,integral_withDensity_eq_integral_toReal_smul
      (spectralDensity_measurable H).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
    Complex.real_smul, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun ξ => by
    dsimp only
    rw [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), Complex.real_smul]
    unfold spectralDensity
    push_cast
    ring

end WXZ.BrownianModel

namespace WXZ.Occupation
open MeasureTheory Set
/-- The mass of the frequency cutoff, finite even for an integrable
Riesz singularity at the origin. -/
def bandMass (H R : ℝ) := ((spectralMeasure H).restrict (Ioc (-R) R)).real univ

theorem interaction_norm_le_mass {H cap R s t : ℝ} [Fact (cap ≤ 1)] (hu : H<cap)
    (hR : 0<R) (hs : 0≤s) (ht : 0≤t) (p q : ℝ → ℝ) :
    ‖interaction H R p q s t‖ ≤ bandMass H R * s * t := by
  let ν := (spectralMeasure H).restrict (Ioc (-R) R)
  let : IsFiniteMeasure ν := BrownianModel.finite_spectral_restriction hu measurableSet_Ioc Ioc_subset_Icc_self
  rw [BrownianModel.band_interaction hu hR.le]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono_of_nonneg (μ := ν)
    (.of_forall fun ξ => norm_nonneg (multiplier p s ξ * starRingEnd ℂ (multiplier q t ξ)))
    (integrable_const (s*t)) (.of_forall fun ξ => by
      dsimp only
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (multiplier_norm_le p hs ξ) (multiplier_norm_le q ht ξ) (norm_nonneg _) hs)
  exact h.trans_eq (by simp [bandMass,ν,smul_eq_mul,mul_assoc])

end WXZ.Occupation
