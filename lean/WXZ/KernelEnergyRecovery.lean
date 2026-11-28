import WXZ.KernelTime
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Recover finite pointwise kernel energies from the extended nonnegative
integral in WXZ equation `inner1` and the scaling in `ker_scale`. -/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace WXZ

/-- Gamma identity in extended nonnegative reals, valid even if the
time-one energy is infinite. This allows finiteness to follow from the
damped bound itself. -/
theorem damped_energy_eq_gamma {b : ℝ} (hb : -1 < b) (E : ℝ → ℝ≥0∞)
    (hscale : ∀ t : ℝ, 0 < t → E t = ENNReal.ofReal (t ^ b) * E 1) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(2*t))) * E t) =
      ENNReal.ofReal ((1/2 : ℝ) ^ (b+1) * Gamma (b+1)) * E 1 := by
  let f (t : ℝ) := t ^ b * exp (-(2*t))
  have hi : IntegrableOn f (Ioi 0) := by
    simpa [f, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := b) (p := 1) (b := 2) hb one_pos two_pos
  have hval : (∫ t in Ioi (0 : ℝ), f t) = (1/2 : ℝ) ^ (b+1) * Gamma (b+1) := by
    simpa [f] using integral_rpow_mul_exp_neg_mul_Ioi (a := b+1) (r := 2) (by linarith) two_pos
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) * E 1 :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [hscale t ht, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
        simp only [f, mul_comm]
    _ = _ := by
      rw [lintegral_mul_const'' _ (hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal),
        ← ofReal_integral_eq_lintegral_ofReal hi, hval]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le

/-- Exact constant before absorbing powers of 2 into the chaos-order bound. -/
theorem energy_le_gamma_of_damped {b M : ℝ} (hb : -1 < b) (E : ℝ → ℝ≥0∞)
    (hscale : ∀ t : ℝ, 0 < t → E t = ENNReal.ofReal (t ^ b) * E 1)
    (hbound : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(2*t))) * E t) ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : 0 < t) :
    E t ≤ ENNReal.ofReal (t ^ b * (2 ^ (b+1) * M / Gamma (b+1))) := by
  let k := (1/2 : ℝ) ^ (b+1) * Gamma (b+1)
  have hg : 0 < Gamma (b+1) := Gamma_pos_of_pos (by linarith)
  have hk : 0 < k := by dsimp [k]; positivity
  rw [damped_energy_eq_gamma hb E hscale] at hbound
  have h1 : E 1 ≤ ENNReal.ofReal (M/k) := by
    rw [ENNReal.ofReal_div_of_pos hk, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hk).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hbound
  have hk' : M / k = 2 ^ (b+1) * M / Gamma (b+1) := by
    dsimp [k]
    rw [one_div, inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  rw [hscale t ht, ENNReal.ofReal_mul (rpow_nonneg ht.le _), ← hk']
  exact mul_le_mul_right h1 _

/-- The unsymmetrized Gamma and factorial bounds in Lemma 4.1, from the
scaling and the damped integral of the same nonnegative extended energy.
The constant K precedes the order and time, and applies to both estimates. -/
theorem energy_gamma_factorial_bounds {b C : ℝ} (hb : 0 < b) (hC : 0 < C)
    (E : ℕ → ℝ → ℝ≥0∞)
    (hscale : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      E n t = ENNReal.ofReal (t ^ (b*n)) * E n 1)
    (hdamped : ∀ n : ℕ, 1 ≤ n →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(2*t))) * E n t) ≤ ENNReal.ofReal (C ^ n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 0 < t →
      E n t < ⊤ ∧
      E n t ≤ ENNReal.ofReal (K ^ n * t ^ (b*n) / Gamma (b*n+1)) ∧
      E n t ≤ ENNReal.ofReal (K ^ n * t ^ (b*n) / (n.factorial : ℝ) ^ b) := by
  let A := 2 * ((2 : ℝ) ^ b * C)
  let K := A / exp (-2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := div_pos hA (exp_pos _)
  refine ⟨K, hK, ?_⟩
  intro n hn t ht
  let T := t ^ (b*n)
  let G := Gamma (b*n+1)
  let F := (n.factorial : ℝ) ^ b
  have hb' : 0 ≤ b*n := mul_nonneg hb.le (Nat.cast_nonneg _)
  have hG : 0 < G := Gamma_pos_of_pos (by linarith)
  have hF : 0 < F := rpow_pos_of_pos (by positivity) _
  have hT : 0 < T := rpow_pos_of_pos ht _
  have hbase : (2 : ℝ) ^ (b*n + 1) * C ^ n ≤ A ^ n := by
    have hc2 : (2 : ℝ) ≤ 2 ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
    dsimp [A]
    rw [rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      mul_pow, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hc2
      (mul_nonneg (pow_nonneg (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) b) n) (pow_nonneg hC.le n))]
  have hbound : E n t ≤ ENNReal.ofReal (A^n * T / G) := by
    apply (energy_le_gamma_of_damped (b := b*n) (by linarith) (E n) (hscale n hn)
      (hdamped n hn) ht).trans
    apply ENNReal.ofReal_le_ofReal
    change T * (_ / G) ≤ _
    rw [← mul_div_assoc, mul_comm T]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbase hT.le) hG.le
  have hAK : A ≤ K := le_div_self hA.le (exp_pos _) (by rw [exp_le_one_iff]; norm_num)
  have hgam : E n t ≤ ENNReal.ofReal (K ^ n * T / G) := hbound.trans <| ENNReal.ofReal_le_ofReal <|
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hAK n) hT.le) hG.le
  refine ⟨hgam.trans_lt ENNReal.ofReal_lt_top, hgam, hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hgF := gamma_factorial_lower b hb n hn
  have hDF : 0 < exp (-2) ^ n * F := mul_pos (pow_pos (exp_pos _) _) hF
  calc
    A ^ n * T / G ≤ A ^ n * T / (exp (-2) ^ n * F) :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hA.le _) hT.le) hDF hgF
    _ = K ^ n * T / F := by dsimp only [K]; rw [div_pow]; ring

end WXZ
