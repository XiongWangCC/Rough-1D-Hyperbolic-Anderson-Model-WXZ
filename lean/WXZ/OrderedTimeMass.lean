import WXZ.KernelPlancherel
import WXZ.OrderedSpectralKernel
import WXZ.ResolventProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The fixed-spatial-frequency Plancherel identity in a form that can be
integrated in product spectral measure by Tonelli. -/

noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal

namespace WXZ

private theorem resolventDenominator_one_le (ω η : ℝ) :
    1 ≤ resolventDenominator ω η := by
  rw [resolventDenominator, scalarResolvent_factorization]
  exact one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (η-ω)])
    (by nlinarith [sq_nonneg (η+ω)])

private theorem resolvent_map_real (l : List ℝ) (ω : ℝ) :
    l.map (fun a => 1/((1-I*ω)^2 + (a:ℂ)^2)) =
      l.map (fun a : ℝ => 1/((1-I*ω)^2 + (a:ℂ)^2)) := by
  simp only [bind_pure_comp, List.map_eq_map, List.map_map, Function.comp_def]

private theorem resolvent_time_norm {n : ℕ} (η : Fin n → ℝ) (ω : ℝ) :
    ‖(1/(1-I*ω)) * ((List.ofFn η).reverse.map
      (fun a : ℝ => 1/((1-I*ω)^2 + (a:ℂ)^2))).prod‖^2 =
      (1/(1+ω^2)) * (1/ ∏ j, resolventDenominator ω (η j)) := by
  have hfirst : ‖1-I*(ω : ℂ)‖^2 = 1+ω^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, sq]
  simp only [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn, one_div,
    norm_mul, norm_inv, mul_pow, inv_pow, hfirst, Complex.norm_prod, ← Finset.prod_pow,
    Function.comp_apply, resolventDenominator, Finset.prod_inv_distrib]

private theorem integrable_time_resolvent {n : ℕ} (η : Fin n → ℝ) :
    Integrable (fun ω : ℝ => (1/(1+ω^2)) * (1/ ∏ j, resolventDenominator ω (η j))) := by
  apply integrable_inv_one_add_sq.mono' (by
    apply Measurable.aestronglyMeasurable
    unfold resolventDenominator
    fun_prop)
  filter_upwards with ω
  have hprod : 1 ≤ ∏ j, resolventDenominator ω (η j) :=
    Finset.one_le_prod₀ (fun j _ => resolventDenominator_one_le ω (η j))
  have h0 : 0 < ∏ j, resolventDenominator ω (η j) := lt_of_lt_of_le zero_lt_one hprod
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [one_div] using mul_le_of_le_one_right (by positivity : 0 ≤ 1/(1+ω^2))
    ((div_le_one h0).2 hprod)

/-- The time Plancherel formula in `inner1` with one real resolvent
denominator for each cumulative frequency and the angular factor `(2π)⁻¹`. -/
theorem orderedSpectralKernel_lplancherel (n : ℕ) (ξ : Fin n → ℝ) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(2*t))) *
      ENNReal.ofReal (‖orderedSpectralKernel n t ξ‖^2)) =
    ENNReal.ofReal ((2*Real.pi)⁻¹) * ∫⁻ ω : ℝ,
      ENNReal.ofReal (1/(1+ω^2)) *
        ENNReal.ofReal (1/ ∏ j, resolventDenominator ω (cumulativeFrequency ξ j)) := by
  let η := cumulativeFrequency ξ
  let freqs := (List.ofFn η).reverse
  have h := orderedWave_plancherel freqs
  simp_rw [resolvent_map_real] at h
  change (∫ t in Ioi (0:ℝ), Real.exp (-(2*t)) * ‖orderedWave freqs t‖^2) =
    (2*Real.pi)⁻¹ * ∫ ω : ℝ, ‖(1/(1-I*ω)) * ((List.ofFn η).reverse.map
      (fun a : ℝ => 1/((1-I*ω)^2 + (a:ℂ)^2))).prod‖^2 at h
  simp_rw [resolvent_time_norm] at h
  have he := congrArg ENNReal.ofReal h
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi)⁻¹),
    ofReal_integral_eq_lintegral_ofReal (orderedWave_damped_sq_integrableOn freqs)
      (.of_forall fun t => by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrable_time_resolvent η)
      (.of_forall fun ω => by
        have hp := Finset.prod_nonneg (s := Finset.univ) (fun j _ => (show 0 ≤ resolventDenominator ω (η j) from sq_nonneg _))
        positivity)] at he
  have hfac (ω : ℝ) (v : ℝ) : ENNReal.ofReal ((1/(1+ω^2)) * v) =
      ENNReal.ofReal (1/(1+ω^2)) * ENNReal.ofReal v := ENNReal.ofReal_mul (by positivity)
  simpa only [orderedSpectralKernel, freqs, η, ENNReal.ofReal_mul (Real.exp_pos _).le, hfac] using he

end WXZ
