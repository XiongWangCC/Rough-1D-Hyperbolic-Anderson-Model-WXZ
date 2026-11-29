import WXZ.BrownianModel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Polynomial integrability of exponential clocks and the physical finite-band interaction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

theorem integrable_clock_pow (i : Fin 2) (n : ℕ) : Integrable (fun ω => (clock i ω)^n) law := by
  apply (clock_law i).integrable_fun_comp (f := fun x : ℝ => x^n)
  change Integrable _ (volume.withDensity (gammaPDF 1 1))
  rw [integrable_withDensity_iff (show Measurable (gammaPDF 1 1) by unfold gammaPDF; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hp : IntegrableOn (fun x : ℝ => x^n * Real.exp (-x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (s := (n:ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one
  have hc := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 hp
  apply (hc.integrable_indicator measurableSet_Ici).congr
  exact .of_forall fun x => by
    by_cases hx : 0 ≤ x <;>
      simp [indicator, hx, gammaPDF, gammaPDFReal, Real.exp_nonneg]

/-- All absolute moments of the two-path cutoff at independent clocks exist before
the cutoff is removed. -/
theorem integrable_killedCutoff_abs_pow {H R : ℝ} (hH : H < cap) (hR : 0 < R) (n : ℕ) :
    Integrable (fun ω => |killedCutoff H R ω|^n) law := by
  have hI : IndepFun (clock 0) (clock 1) law :=
    independent.indepFun (show Sum.inr (0:Fin 2) ≠ (Sum.inr (1:Fin 2) : Index) by simp)
  have hpow := hI.comp (measurable_id.pow_const n) (measurable_id.pow_const n)
  have hprod := hpow.integrable_mul (integrable_clock_pow 0 n) (integrable_clock_pow 1 n)
  let C := Occupation.bandMass H R
  refine (hprod.const_mul (C^n)).mono' ((continuous_abs.measurable.comp (measurable_killedCutoff H R)).pow_const n).aestronglyMeasurable ?_
  filter_upwards [clock_pos_ae 0, clock_pos_ae 1] with ω h0 h1
  have hb : |killedCutoff H R ω| ≤ C * clock 0 ω * clock 1 ω :=
    (Complex.abs_re_le_norm _).trans (Occupation.interaction_norm_le_mass hH hR h0.le h1.le _ _)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb n
  simpa [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (killedCutoff H R ω)) n),
    mul_pow, mul_assoc, Function.comp_def] using hh

/-- At finite positive cutoff the stopped interaction has absolute moments of all
finite nonnegative real orders, including noninteger orders below one. -/
theorem integrable_killedCutoff_abs_rpow {H R p : ℝ} (hH : H < cap) (hR : 0 < R)
    (hp : 0 ≤ p) : Integrable (fun ω => |killedCutoff H R ω|^p) law := by
  apply integrable_norm_rpow_of_le (measurable_killedCutoff H R).aestronglyMeasurable hp
    (Nat.cast_nonneg ⌈p⌉₊) (Nat.le_ceil p)
  simpa using integrable_killedCutoff_abs_pow hH hR ⌈p⌉₊

end WXZ.BrownianModel
