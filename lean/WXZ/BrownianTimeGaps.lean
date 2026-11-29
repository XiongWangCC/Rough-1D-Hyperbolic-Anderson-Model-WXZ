import WXZ.BrownianModel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exponential killing and the resolvent factors for ordered Brownian time integrals. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace WXZ.BrownianModel

/-- Survival at a deterministic time on the actual four-factor auxiliary space. -/
theorem clock_survival (i : Fin 2) {s : ℝ} (hs : 0 ≤ s) :
    law.real {ω | s < clock i ω} = Real.exp (-s) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h := (clock_law i).measureReal_eq (p := fun x : ℝ => s < x) measurableSet_Ioi
  change law.real _ = (expMeasure 1).real (Ioi s) at h
  rw [h, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  simp [cdf_expMeasure_eq zero_lt_one, hs]

private theorem integral_killed_gaussian (ξ : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.exp (-u * ξ^2 / 2) = 2 / (2 + ξ^2) := by
  have hr : -(1 + ξ^2 / 2) < 0 := by nlinarith [sq_nonneg ξ]
  calc
    _ = ∫ u in Ioi (0 : ℝ), Real.exp (-(1 + ξ^2 / 2) * u) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [integral_exp_mul_Ioi hr]
      simp only [mul_zero, Real.exp_zero]
      field_simp

/-- Integrating over the positive gaps of one ordered simplex produces one resolvent
for each cumulative frequency. The frequencies may come from any permutation. -/
theorem integral_ordered_gaps {n : ℕ} (ξ : Fin n → ℝ) :
    (∫ u : Fin n → ℝ, ∏ j, (Real.exp (-(u j)) * Real.exp (-(u j) * (ξ j)^2 / 2))
      ∂Measure.pi (fun _ => volume.restrict (Ioi 0))) =
      ∏ j, 2 / (2 + (ξ j)^2) := by
  rw [integral_fintype_prod_eq_prod (fun j u => Real.exp (-u) * Real.exp (-u * (ξ j)^2 / 2))]
  simp_rw [integral_killed_gaussian]

end WXZ.BrownianModel
