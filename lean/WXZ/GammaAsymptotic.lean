import WXZ.SharpGammaComparison
import WXZ.FactorialRate
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Lemma 2.5(i) with its leading constant. Interpolate the logarithm of
Gamma between consecutive integers before applying integer Stirling. -/

noncomputable section
open Real Filter
open scoped Topology
namespace WXZ

private def logRemainder (x : ℝ) := log (Gamma (x+1)) - ((x+1/2)*log x-x)

private theorem logRemainder_nat :
    Tendsto (fun n : ℕ => logRemainder n) atTop (𝓝 (log (2*π)/2)) := by
  have h := (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hl := h.add_const (log 2/2)
  rw [log_sqrt Real.pi_pos.le] at hl
  have he : log π / 2 + log 2 / 2 = log (2*π)/2 := by
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero]; ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, Stirling.log_stirlingSeq_formula, logRemainder, Gamma_nat_eq_factorial,
    log_div hn'.ne' (exp_pos _).ne', log_exp,log_mul (by norm_num : (2:ℝ) ≠ 0) hn'.ne']
  ring

/-- Integer Stirling in logarithmic form, retaining the constant for the
local Gaussian approximation to the factorial series. -/
theorem log_factorial_stirling_limit :
    Tendsto (fun n : ℕ => log (n.factorial : ℝ) - (((n:ℝ)+1/2)*log n-n))
      atTop (𝓝 (log (2*π)/2)) := by
  simpa only [logRemainder, Gamma_nat_eq_factorial] using logRemainder_nat

/-- Logarithmic Stirling error changes by at most 2/m within the m-th unit interval. -/
private theorem logRemainder_interpolate (m : ℕ) (hm : 0 < m) {x : ℝ}
    (hl : (m:ℝ) ≤ x) (hu : x ≤ (m:ℝ)+1) :
    |logRemainder x - logRemainder m| ≤ 2/(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hx := hm'.trans_le hl
  rcases hl.eq_or_lt with he | hlt
  · subst x; simp only [sub_self,abs_zero]; positivity
  let z := x-m
  have hz : 0 < z := sub_pos.mpr hlt
  have hz' : z ≤ 1 := by dsimp [z]; linarith
  have hrec : ∀ {y : ℝ}, 0 < y → (log ∘ Gamma) (y+1) = (log ∘ Gamma) y + log y := by
    intro y hy
    simp only [Function.comp_apply, Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne', add_comm]
  have hgu := Real.BohrMollerup.f_add_nat_le convexOn_log_Gamma hrec (Nat.succ_ne_zero m) hz hz'
  have hgl := Real.BohrMollerup.f_add_nat_ge convexOn_log_Gamma hrec (n := m+1) (by omega) hz
  have heq : (m:ℝ)+1+z = x+1 := by dsimp [z]; ring
  simp only [Function.comp_apply,Nat.cast_succ,heq,add_sub_cancel_right] at hgu hgl
  have hlog (b : ℝ) (hb : 0 < b) : log b - log m ≤ (b-m)/m := by
    have h := log_le_sub_one_of_pos (div_pos hb hm')
    rw [log_div hb.ne' hm'.ne'] at h
    exact h.trans_eq (by field_simp)
  have hlog' : z ≤ x*(log x-log m) := by
    have h := one_sub_inv_le_log_of_pos (div_pos hx hm')
    rw [log_div hx.ne' hm'.ne', inv_div] at h
    calc
      z = x*(1-(m:ℝ)/x) := by dsimp [z]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hx.le
  have hlogpos : 0 ≤ log x-log m := sub_nonneg.mpr (log_le_log hm' hlt.le)
  have hshape₀ : 0 ≤ (x+1/2)*(log x-log m)-z := by linarith
  have hshape₁ : (x+1/2)*(log x-log m)-z ≤ 2/m := by
    have hb := mul_le_mul_of_nonneg_left (hlog x hx) (by linarith : 0 ≤ x+1/2)
    change (x+1/2)*(log x-log m) ≤ (x+1/2)*(z/m) at hb
    apply (le_div_iff₀ hm').mpr
    have hc := (mul_le_mul_of_nonneg_right hb hm'.le)
    rw [show (x+1/2)*(z/m)*m = (x+1/2)*z by field_simp] at hc
    have hsq := mul_nonneg (sub_nonneg.mpr hz') hz.le
    have hzm : x = (m:ℝ)+z := by dsimp [z]; ring
    nlinarith only [hc,hsq,hzm,hz',(congrArg (·*z) hzm)]
  have hgap : z*(log ((m:ℝ)+1)-log m) ≤ 1/m := by
    have h := hlog ((m:ℝ)+1) (by positivity)
    rw [add_sub_cancel_left] at h
    exact (mul_le_mul_of_nonneg_left h hz.le).trans
      (mul_le_of_le_one_left (by positivity) hz')
  rw [abs_le]
  dsimp only [logRemainder]
  have hzm : z * log m = (x-m)*log m := rfl
  constructor <;> nlinarith only [hgu,hgl,hshape₀,hshape₁,hgap,hzm,
    show z = x-m from rfl, show (0:ℝ) ≤ 1/m by positivity,
    show 1/(m:ℝ) ≤ 2/m from div_le_div_of_nonneg_right (by norm_num) hm'.le]

private theorem logRemainder_real : Tendsto logRemainder atTop (𝓝 (log (2*π)/2)) := by
  have hm : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hn := logRemainder_nat.comp hm
  have he : Tendsto (fun x : ℝ => 2/(⌊x⌋₊:ℝ)) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)).const_mul (2:ℝ)
  have hb : ∀ᶠ x : ℝ in atTop, |logRemainder x-logRemainder ⌊x⌋₊| ≤ 2/(⌊x⌋₊:ℝ) := by
    filter_upwards [hm.eventually (eventually_ge_atTop 1), eventually_ge_atTop (0:ℝ)] with x hx hx'
    exact logRemainder_interpolate _ hx (Nat.floor_le hx') (Nat.lt_floor_add_one x).le
  have lo := hn.sub he
  have hi := hn.add he
  simp only [sub_zero,add_zero] at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [hb] with x hx
    dsimp [Function.comp_def]
    linarith [(abs_le.mp hx).1]
  · filter_upwards [hb] with x hx
    dsimp [Function.comp_def]
    linarith [(abs_le.mp hx).2]

/-- The ratio in (stir) tends to one for every real a > 0, including the
square root of a, the power of n and the Fourier-independent factor 2π. -/
theorem gamma_factorial_asymptotic {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Gamma (a*n+1) /
      ((2*π)^((1-a)/2) * sqrt a * (n.factorial:ℝ)^a * a^(a*n) * (n:ℝ)^((1-a)/2)))
      atTop (𝓝 1) := by
  let L := log (2*π)/2
  have h := logRemainder_real.comp (tendsto_natCast_atTop_atTop.const_mul_atTop' ha)
  have he := ((h.sub (logRemainder_nat.const_mul a)).sub_const (L-a*L)).exp
  simp only [← Real.exp_eq_exp_ℝ,L,sub_self,exp_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have hg := Gamma_pos_of_pos (show 0 < a*(n:ℝ)+1 by positivity)
  dsimp only [Function.comp_apply]
  apply Real.log_injOn_pos (Real.exp_pos _) (div_pos hg (by positivity))
  simp (disch := positivity) only [log_exp,logRemainder,Gamma_nat_eq_factorial,
    log_div,log_mul,log_rpow,log_sqrt]
  ring

/-- The all-x bound in (series), for the power series in the original
variable x and one constant on the whole nonnegative half-line. -/
theorem factorial_series_global_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (∑' n : ℕ, x^n/(n.factorial:ℝ)^a) ≤ C*exp (C*x^(1/a)) := by
  obtain ⟨D,hD,hseries⟩ := factorial_power_series_exp_slack ha (by norm_num : (0:ℝ)<1)
  let C := max D (a+1)
  refine ⟨C,lt_of_lt_of_le (zero_lt_one.trans_le hD) (le_max_left _ _),fun x hx => ?_⟩
  let y := x^(1/a)
  have hy : 0 ≤ y := rpow_nonneg hx _
  have hy' : y^a = x := by dsimp [y]; rw [← rpow_mul hx,one_div_mul_cancel ha.ne',rpow_one]
  have he (n : ℕ) : (y^n/(n.factorial:ℝ))^a = x^n/(n.factorial:ℝ)^a := by
    rw [div_rpow (pow_nonneg hy n) (Nat.cast_nonneg _),← rpow_pow_comm hy,hy']
  have hb := hseries y hy
  simp_rw [he] at hb
  exact hb.trans (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_right _ _) hy)) (exp_pos _).le (hD.trans' zero_le_one |>.trans (le_max_left _ _)))

end WXZ
