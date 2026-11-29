import WXZ.ContinuousOccupationTilt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Recovery of the half-Dirichlet cost for a single nonnegative smooth square density. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WXZ.Occupation
open BrownianModel

/-- For density g² use the positive test 1+n g. The error in recovering the
Dirichlet cost is bounded by the L¹ norm of the second derivative over 2n. -/
theorem smooth_generator_recovery {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hc : HasCompactSupport g) (hp : ∀ x, 0 ≤ g x) {n : ℝ} (hn : 0 < n) :
    |(∫ x, g x ^ 2 * generatorPotential (fun y => 1+n*g y) x) -
      (∫ x, (deriv g x)^2)/2| ≤ (∫ x, |iteratedDeriv 2 g x|)/(2*n) := by
  let q := iteratedDeriv 2 g
  have hq : Continuous q := hg.continuous_iteratedDeriv _ (by norm_num)
  have hqc : HasCompactSupport q := by
    simpa only [q,iteratedDeriv_succ,iteratedDeriv_zero] using hc.deriv.deriv
  have hd := hg.continuous_deriv (by norm_num)
  have hdif : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.differentiable_iteratedDeriv 1 (by norm_num)
  have hipp : (∫ x, g x * q x) = -(∫ x, (deriv g x)^2) := by
    simpa only [pow_two] using integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := g) (u' := deriv g) (v := deriv g) (v' := q)
      (fun x _ => ((hg.differentiable (by norm_num)) x).hasDerivAt)
      (fun x _ => by simpa only [q,iteratedDeriv_succ,iteratedDeriv_zero] using (hdif x).hasDerivAt)
      ((hg.continuous.mul hq).integrable_of_hasCompactSupport hc.mul_right)
      ((hd.mul hd).integrable_of_hasCompactSupport hc.deriv.mul_right)
      ((hg.continuous.mul hd).integrable_of_hasCompactSupport hc.mul_right)
  let den := fun x => 1+n*g x
  have hden (x) : 0 < den x := by dsimp [den]; positivity [hp x]
  let F := fun x => g x^2 * generatorPotential den x
  have heq (x) : generatorPotential den x = -(n*q x)/(2*den x) := by
    simp only [generatorPotential,den,iteratedDeriv_const_add (by decide : 0 < 2),iteratedDeriv_const_mul_field,q]
  have hV : Continuous (generatorPotential den) := by
    simp_rw [funext heq]
    exact (continuous_const.mul hq).neg.div (continuous_const.mul (continuous_const.add
      (continuous_const.mul hg.continuous))) (fun x => mul_ne_zero (by norm_num) (hden x).ne')
  have hc2 : HasCompactSupport (fun x => g x ^ 2) := by
    simp only [pow_two]; change HasCompactSupport (g*g); exact hc.mul_right
  have hF : Integrable F := ((hg.continuous.pow 2).mul hV).integrable_of_hasCompactSupport
    hc2.mul_right
  have hG : Integrable (fun x => g x*q x/2) :=
    ((hg.continuous.mul hq).integrable_of_hasCompactSupport hc.mul_right).div_const 2
  have hbound : Integrable (fun x => |q x|/(2*n)) :=
    (hq.abs.integrable_of_hasCompactSupport hqc.abs).div_const _
  have hpoint (x) : |F x+g x*q x/2| ≤ |q x|/(2*n) := by
    have hid : F x+g x*q x/2 = q x * g x/(2*den x) := by
      dsimp only [F]; rw [heq]; field_simp [(hden x).ne']; dsimp [den]; ring
    rw [hid,abs_div,abs_mul,abs_of_nonneg (hp x),abs_of_pos (mul_pos (by norm_num) (hden x)),
      div_le_div_iff₀ (mul_pos (by norm_num) (hden x)) (by positivity)]
    dsimp [den]; nlinarith only [abs_nonneg (q x)]
  have hh := norm_integral_le_of_norm_le (f := fun x => F x + g x*q x/2) hbound (.of_forall hpoint)
  rw [integral_add hF hG,integral_div,hipp,integral_div,Real.norm_eq_abs] at hh
  simpa only [sub_eq_add_neg,neg_div] using hh

end WXZ.Occupation
