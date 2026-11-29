import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A geometric majorant for the factorial-power series used in the WXZ upper moment bound. -/

namespace WXZ

/-- A uniform exponential bound with a freely chosen rate multiplier `c > 1`.
The prefactor depends only on `a,c` and hence works for every `s ≥ 0`. -/
theorem factorial_power_series_bound {a c s : ℝ} (ha : 0 < a) (hc : 1 < c) (hs : 0 ≤ s) :
    Summable (fun n : ℕ => (s ^ n / (n.factorial : ℝ)) ^ a) ∧
      (∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) ^ a) ≤
        Real.exp ((c * s) * a) * (1 - (c⁻¹) ^ a)⁻¹ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hq0 : 0 ≤ (c⁻¹) ^ a := Real.rpow_nonneg (inv_nonneg.mpr hc0.le) _
  have hq1 : (c⁻¹) ^ a < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr hc0.le) (inv_lt_one_of_one_lt₀ hc) ha
  have hmajorant (n : ℕ) :
      (s ^ n / (n.factorial : ℝ)) ^ a ≤ Real.exp ((c * s) * a) * ((c⁻¹) ^ a) ^ n := by
    have hterm := Real.pow_div_factorial_le_exp (c * s) (mul_nonneg hc0.le hs) n
    have hscaled : s ^ n / (n.factorial : ℝ) ≤ Real.exp (c * s) * (c⁻¹) ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hc0 n)]
      rw [mul_pow] at hterm
      calc
        s ^ n / (n.factorial : ℝ) * c ^ n = c ^ n * s ^ n / (n.factorial : ℝ) := by ring
        _ ≤ _ := hterm
    calc
      _ ≤ (Real.exp (c * s) * (c⁻¹) ^ n) ^ a :=
        Real.rpow_le_rpow (div_nonneg (pow_nonneg hs _) (Nat.cast_nonneg _)) hscaled ha.le
      _ = _ := by
        rw [Real.mul_rpow (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr hc0.le) _),
          ← Real.exp_mul, Real.rpow_pow_comm (inv_nonneg.mpr hc0.le) a n]
  have hg := (summable_geometric_of_lt_one hq0 hq1).mul_left (Real.exp ((c * s) * a))
  have hS := Summable.of_nonneg_of_le
    (fun n => Real.rpow_nonneg (div_nonneg (pow_nonneg hs n) (Nat.cast_nonneg n.factorial)) a)
    hmajorant hg
  refine ⟨hS, (hS.tsum_le_tsum hmajorant hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]

/-- The exponent can be taken arbitrarily close to `a`, uniformly for all nonnegative inputs. -/
theorem factorial_power_series_exp_slack {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
      (∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) ^ a) ≤ C * Real.exp ((a + ε) * s) := by
  let c := 1 + ε / a
  have hc : 1 < c := lt_add_of_pos_right _ (div_pos hε ha)
  let C := (1 - (c⁻¹) ^ a)⁻¹
  refine ⟨max 1 C, le_max_left _ _, fun s hs => ?_⟩
  have h := (factorial_power_series_bound ha hc hs).2
  have hr : (c * s) * a = (a + ε) * s := by
    dsimp [c]
    field_simp [ha.ne']
  rw [hr, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le)

end WXZ
