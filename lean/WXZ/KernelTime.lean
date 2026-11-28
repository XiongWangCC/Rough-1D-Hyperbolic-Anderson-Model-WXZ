import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the time-one kernel mass (unsymmetrized or symmetrized) from
its damped time integral, once its homogeneous scaling is known. -/

noncomputable section

open Real MeasureTheory Set

namespace WXZ

/-- In (gamma_id) the Cauchy/Plancherel estimate concerns the left-hand
integral. The exact Gamma factor is needed for the sharp moment constant. -/
theorem damped_kernel_mass {b : ℝ} (hb : -1 < b) (m : ℝ → ℝ)
    (scale : ∀ t : ℝ, 0 < t → m t = t ^ b * m 1) :
    (∫ t in Ioi (0 : ℝ), exp (-(2*t)) * m t) =
      ((1/2 : ℝ) ^ (b+1) * Gamma (b+1)) * m 1 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := b+1) (r := 2) (by linarith) (by norm_num)
  simp only [add_sub_cancel_right] at h
  calc
    _ = ∫ t in Ioi (0 : ℝ), (t^b * exp (-(2*t))) * m 1 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change exp (-(2 * t)) * m t = (t ^ b * exp (-(2 * t))) * m 1
      rw [scale t ht]
      ring
    _ = _ := by rw [integral_mul_const, h]

/-- Gamma-denominator bound in (unsym_resolvent_bd), with constants
displayed before absorbing the power of two. -/
theorem kernel_mass_le_of_damped_bound {b M : ℝ} (hb : -1 < b) (m : ℝ → ℝ)
    (scale : ∀ t : ℝ, 0 < t → m t = t ^ b * m 1)
    (bound : (∫ t in Ioi (0 : ℝ), exp (-(2*t)) * m t) ≤ M) {t : ℝ} (ht : 0 < t) :
    m t ≤ t ^ b * (2 ^ (b+1) * M / Gamma (b+1)) := by
  rw [damped_kernel_mass hb m scale] at bound
  rw [scale t ht]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg ht.le _)
  have hg : 0 < Gamma (b+1) := Gamma_pos_of_pos (by linarith)
  apply (le_div_iff₀ hg).2
  have hp : 0 < (2:ℝ)^(b+1) := by positivity
  have he : (1/2 : ℝ)^(b+1) = ((2:ℝ)^(b+1))⁻¹ := by
    rw [one_div, inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
  rw [he] at bound
  calc m 1 * Gamma (b+1)
      = (2:ℝ)^(b+1) * ((((2:ℝ)^(b+1))⁻¹ * Gamma (b+1)) * m 1) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hp.le
/-- The non-sharp Gamma comparison (gam_low) follows directly by restricting
Euler's integral to [n,n+1]. The constant exp(-2) works for every b>0. -/
theorem gamma_factorial_lower (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : 1 ≤ n) :
    exp (-2) ^ n * (n.factorial : ℝ) ^ b ≤ Gamma (b*n+1) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 ≤ b * n := mul_nonneg hb.le (by positivity)
  have harg : 0 < b * n + 1 := by linarith
  let f := fun x : ℝ => exp (-x) * x ^ (b*n)
  let C := exp (-2) ^ n * (n.factorial : ℝ) ^ b
  have hi : IntegrableOn f (Ioi 0) := by
    simpa [f] using GammaIntegral_convergent harg
  have hsub : Ioc (n:ℝ) (n+1) ⊆ Ioi (0:ℝ) := fun x hx => by
    exact lt_trans (by linarith : (0:ℝ) < n) hx.1
  have hpoint (x : ℝ) (hx : x ∈ Ioc (n:ℝ) (n+1)) : C ≤ f x := by
    have hpow : ((n.factorial : ℝ) ^ b) ≤ x ^ (b * n) := by
      have hfac : (n.factorial : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
      rw [mul_comm b, rpow_natCast_mul (by linarith [hx.1] : 0 ≤ x)]
      apply Real.rpow_le_rpow (by positivity) _ hb.le
      exact hfac.trans (by gcongr; exact hx.1.le)
    apply mul_le_mul _ hpow (by positivity) (exp_pos _).le
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by linarith [hx.2])
  calc
    _ = ∫ _x in Ioc (n:ℝ) (n+1), C := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
      simp [C]
    _ ≤ ∫ x in Ioc (n:ℝ) (n+1), f x :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hi.mono_set hsub) measurableSet_Ioc hpoint
    _ ≤ ∫ x in Ioi 0, f x := by
      apply setIntegral_mono_set hi _ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact mul_nonneg (exp_pos _).le (rpow_nonneg hx.le _)
    _ = _ := by simp [Gamma_eq_integral harg, f]

end WXZ
