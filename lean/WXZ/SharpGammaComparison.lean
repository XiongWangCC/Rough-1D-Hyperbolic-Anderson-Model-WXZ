import WXZ.KernelTime
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! A one-sided real-parameter Stirling estimate, with the exponential base
and the square-root factor needed for the sharp moment comparison. -/
noncomputable section
open MeasureTheory Set Real
namespace WXZ

/-- Restrict Euler's integral to the interval of length √x starting at x. -/
theorem log_gamma_lower {x : ℝ} (hx : 0 < x) :
    (x + 1/2)*log x - x - 1 ≤ log (Gamma (x+1)) := by
  let C := exp (x*log x-x-1)
  let f := fun t : ℝ => exp (-t) * t^x
  have harg : 0 < x+1 := by linarith
  have hi : IntegrableOn f (Ioi 0) := by simpa [f] using GammaIntegral_convergent harg
  have hsub : Ioc x (x+sqrt x) ⊆ Ioi 0 := fun t ht => hx.trans ht.1
  have hpoint (t : ℝ) (ht : t ∈ Ioc x (x+sqrt x)) : C ≤ f t := by
    have ht₀ := hx.trans ht.1
    have hsq : (t-x)^2 ≤ x :=
      (pow_le_pow_left₀ (sub_nonneg.2 ht.1.le) (by linarith [ht.2] : t-x ≤ sqrt x) 2).trans_eq (sq_sqrt hx.le)
    have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos ht₀ hx)) hx.le
    rw [log_div ht₀.ne' hx.ne',inv_div] at hh
    have hlin : t-x-1 ≤ x*(1-x/t) := by
      field_simp
      nlinarith [ht.1]
    rw [show f t = exp (-t+ log t*x) by rw [exp_add,← rpow_def_of_pos ht₀]]
    exact exp_le_exp.2 (by linarith only [hlin.trans hh])
  have hmass : sqrt x * C ≤ Gamma (x+1) := calc
    _ = ∫ _t in Ioc x (x+sqrt x), C := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith [sqrt_nonneg x]),smul_eq_mul]
      ring
    _ ≤ ∫ t in Ioc x (x+sqrt x), f t := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      (hi.mono_set hsub) measurableSet_Ioc hpoint
    _ ≤ ∫ t in Ioi 0, f t := by
      apply setIntegral_mono_set hi _ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (rpow_nonneg ht.le _)
    _ = _ := by simp [Gamma_eq_integral harg,f]
  have h := log_le_log (mul_pos (sqrt_pos.2 hx) (exp_pos _)) hmass
  rw [log_mul (sqrt_pos.2 hx).ne' (exp_pos _).ne',log_sqrt hx.le,show log C = _ from log_exp _] at h
  linarith

private theorem log_factorial_upper (n : ℕ) (hn : 0 < n) :
    log (n.factorial:ℝ) ≤ ((n:ℝ)+1/2)*log n - n + 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (show 0 ≤ m from Nat.zero_le _)
  change log (Stirling.stirlingSeq (m+1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula,Stirling.stirlingSeq_one, log_div (exp_pos _).ne' (by positivity),
    log_sqrt (by norm_num), log_mul (by norm_num) (by positivity),
    log_div (by positivity) (exp_pos _).ne', log_exp] at h
  linarith

/-- The reciprocal-Gamma estimate used in Lemma 5.6; the multiplicative
constant depends only on b, while the power of n and exponential base are exact. -/
theorem sharp_gamma_factorial_comparison {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      (Gamma (b*n+1))⁻¹ ≤ C * (n:ℝ)^((b-1)/2) /
        (b^(b*n) * (n.factorial:ℝ)^b) := by
  let A := b + 1 - log b / 2
  refine ⟨exp A, exp_pos _, fun n hn => ?_⟩
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.2 hn
  have hg := log_gamma_lower (mul_pos hb hn₀)
  rw [log_mul hb.ne' hn₀.ne'] at hg
  have hf := mul_le_mul_of_nonneg_left (log_factorial_upper n hn) hb.le
  have hpos := Gamma_pos_of_pos (show 0 < b*n+1 by positivity)
  apply (log_le_log_iff (inv_pos.2 hpos) (by positivity)).mp
  rw [log_inv,log_div (by positivity) (by positivity),log_mul (exp_pos _).ne' (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_rpow hn₀,log_rpow hb,log_rpow (by positivity)]
  dsimp [A]
  linarith only [hg,hf]

end WXZ
