import WXZ.ScalarResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Scalar estimates for the Brownian high-frequency moment comparison. -/
noncomputable section
open MeasureTheory Set
namespace WXZ.BrownianTail

def q (α x : ℝ) := |x| ^ α * (2 / (2 + x^2))^2

theorem q_nonneg (α x : ℝ) : 0 ≤ q α x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)

theorem q_measurable (α : ℝ) : Measurable (q α) := by unfold q; fun_prop

theorem q_integrable {α : ℝ} (hα : 0 ≤ α) (h3 : α < 3) : Integrable (q α) := by
  obtain ⟨_, _, h⟩ := scalarResolvent_integral_bound α hα h3
  refine ((h 0).1.const_mul 4).mono' (q_measurable α).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (q_nonneg α x)]
  simp only [scalarResolvent_factorization, sub_zero, add_zero]
  have hd : (1 + x^2)^2 ≤ (2 + x^2)^2 := by nlinarith [sq_nonneg x]
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ |x|^α)
    (by positivity : 0 < (1+x^2)^2) hd
  calc
    _ = 4 * (|x|^α / (2+x^2)^2) := by unfold q; rw [div_pow]; ring
    _ ≤ 4 * (|x|^α / (1+x^2)^2) := by linarith
    _ = _ := by ring

private theorem q_le_power {x : ℝ} (hx : 0 < x) (α : ℝ) :
    q α x ≤ 4 * x^(α - 4) := by
  have hc : (2/(2+x^2))^2 ≤ (2/x^2)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hx) (by linarith)
  rw [q, abs_of_pos hx, Real.rpow_sub hx]
  calc
    _ ≤ x^α * (2/x^2)^2 := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hx.le _)
    _ = _ := by norm_num [Real.rpow_ofNat, div_pow, ← pow_mul]; ring

/-- The two-sided scalar tail has its exact power for every 0 ≤ α < 3. -/
theorem q_tail {α r : ℝ} (hα : 0 ≤ α) (h3 : α < 3) (hr : 0 < r) :
    (∫ x in {x : ℝ | r ≤ |x|}, q α x) ≤ (8 / (3-α)) * r^(α-3) := by
  let A := {x : ℝ | r ≤ |x|}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  let f := (Ici r).indicator (q α)
  have he (x : ℝ) : A.indicator (q α) x = f |x| := by
    by_cases h : r ≤ |x| <;> simp [A,f,indicator,h,q]
  rw [← integral_indicator hA]
  simp_rw [he]
  rw [integral_comp_abs, setIntegral_indicator measurableSet_Ici,
    inter_eq_right.2 (Ici_subset_Ioi.2 hr), integral_Ici_eq_integral_Ioi]
  have hi := (integrableOn_Ioi_rpow_of_lt (a := α-4) (by linarith) hr).const_mul 4
  have hb := setIntegral_mono_on (q_integrable hα h3).integrableOn hi measurableSet_Ioi
    (fun x hx => q_le_power (hr.trans hx) α)
  calc
    _ ≤ 2 * ∫ x in Ioi r, 4 * x^(α-4) := by exact mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr, show α-4+1 = α-3 by ring]
      rw [show 3 - α = -(α-3) by ring, div_neg]
      ring

/-- Weight the high part by the reciprocal of its decay. Its total integral is
bounded uniformly in the cutoff radius. -/
def weightedQ (r α x : ℝ) := q α x +
  r^(3-α) * {x : ℝ | r ≤ |x|}.indicator (q α) x

theorem weightedQ_nonneg {r : ℝ} (hr : 0 ≤ r) (α x : ℝ) : 0 ≤ weightedQ r α x :=
  add_nonneg (q_nonneg ..) (mul_nonneg (Real.rpow_nonneg hr _) (indicator_nonneg (fun _ _ => q_nonneg ..) _))

theorem weightedQ_bound {α r : ℝ} (hα : 0 ≤ α) (h3 : α < 3) (hr : 0 < r) :
    Integrable (weightedQ r α) ∧
      (∫ x, weightedQ r α x) ≤ (∫ x, q α x) + 8 / (3-α) := by
  have hi := q_integrable hα h3
  have hA : MeasurableSet {x : ℝ | r ≤ |x|} := measurableSet_le measurable_const continuous_abs.measurable
  have htail := (hi.indicator hA).const_mul (r^(3-α))
  refine ⟨hi.add htail, ?_⟩
  unfold weightedQ
  rw [integral_add hi htail, integral_const_mul, integral_indicator hA]
  apply add_le_add_right
  calc
    _ ≤ r^(3-α) * ((8/(3-α)) * r^(α-3)) :=
      mul_le_mul_of_nonneg_left (q_tail hα h3 hr) (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hr]; ring_nf; simp

end WXZ.BrownianTail
