import WXZ.BrownianHeatTilt
import Mathlib.Analysis.Calculus.Taylor

/-! The one-sided heat generator estimate needed for the Brownian occupancy upper bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WXZ.BrownianModel

def realHeat (d : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f (x+y) ∂gaussianReal 0 d

private theorem quadratic_taylor_upper {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ}
    (hM : ∀ x, |iteratedDeriv 3 f x| ≤ M) (x y : ℝ) :
    f (x+y) ≤ f x + deriv f x*y + iteratedDeriv 2 f x/2*y^2 + M/6*|y|^3 := by
  by_cases hy : y = 0
  · simp [hy]
  have hx : x ≠ x+y := by intro h; apply hy; linarith
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hf.contDiffOn
  have hu := uniqueDiffOn_uIcc hx
  have hder (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n f (uIcc x (x+y)) x = iteratedDeriv n f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by exact_mod_cast hn)) left_mem_uIcc
  norm_num [taylorWithinEval_succ, hder 1 (by decide), hder 2 (by decide), smul_eq_mul] at hz
  have hb : iteratedDeriv 3 f z*y^3 ≤ M*|y|^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hM z) (by positivity)
  linarith

private theorem gaussian_second (d : ℝ≥0) : (∫ y : ℝ, y^2 ∂gaussianReal 0 d) = d := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := d)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero] using h

private theorem gaussian_abs_third (d : ℝ≥0) :
    (∫ y : ℝ, |y|^3 ∂gaussianReal 0 d) =
      (d:ℝ)*Real.sqrt d * ∫ z : ℝ, |z|^3 ∂gaussianReal 0 1 := by
  let b := Real.sqrt (d:ℝ)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hd : b^2 = d := Real.sq_sqrt d.coe_nonneg
  have he : (gaussianReal 0 1).map (b * ·) = gaussianReal 0 d := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hd
  rw [← he,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg hb, mul_pow, integral_const_mul]
  rw [pow_succ,hd]

/-- The error in the heat operator after subtracting the diffusion term is
bounded above by a constant times d^(3/2), uniformly in the starting point. -/
theorem realHeat_generator_upper {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M C : ℝ}
    (hM : ∀ x, |iteratedDeriv 3 f x| ≤ M) (hC : ∀ x, |f x| ≤ C) (d : ℝ≥0) (x : ℝ) :
    realHeat d f x ≤ f x + (d:ℝ)*iteratedDeriv 2 f x/2 +
      (M/6 * ∫ z : ℝ, |z|^3 ∂gaussianReal 0 1) * d * Real.sqrt d := by
  let μ := gaussianReal 0 d
  have hi : Integrable (fun y => f (x+y)) μ := (integrable_const C).mono'
    (hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (.of_forall fun y => hC (x+y))
  have h1 : Integrable (fun y : ℝ => y) μ :=
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp)))
  have h2 : Integrable (fun y : ℝ => y^2) μ := (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have h3 : Integrable (fun y : ℝ => |y|^3) μ := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (MemLp.integrable_norm_pow (p := 3) (memLp_id_gaussianReal' 3 (by norm_num) (μ := 0) (v := d)) (by decide))
  have hadd := ((integrable_const (f x)).add (h1.const_mul (deriv f x))).add
    (h2.const_mul (iteratedDeriv 2 f x/2))
  have h := integral_mono hi (hadd.add (h3.const_mul (M/6))) (quadratic_taylor_upper hf hM x)
  unfold realHeat
  apply h.trans_eq
  rw [integral_add' hadd (h3.const_mul _),integral_add' ((integrable_const _).add (h1.const_mul _)) (h2.const_mul _),
    integral_add' (integrable_const _) (h1.const_mul _)]
  simp only [μ, integral_const, probReal_univ, one_smul, integral_const_mul, gaussian_second]
  rw [gaussian_abs_third d, integral_const_mul (deriv f x) (fun y : ℝ => y), integral_id_gaussianReal, mul_zero, add_zero]
  ring

/-- A lower bound on a single positive occupation weight. The sign reverses
because the heat average occurs in the denominator. -/
theorem exists_heat_weight_lower {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {C M : ℝ}
    (h1 : ∀ x, 1 ≤ f x) (hC : ∀ x, f x ≤ C) (hM : ∀ x, |iteratedDeriv 3 f x| ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (d : ℝ≥0) (x : ℝ),
      ENNReal.ofReal (Real.exp ((d:ℝ)*(-iteratedDeriv 2 f x/(2*f x)) - A*d*Real.sqrt d)) ≤
        ENNReal.ofReal (f x) / heatAverage d (fun y => ENNReal.ofReal (f y)) x := by
  let A := M/6 * ∫ z : ℝ, |z|^3 ∂gaussianReal 0 1
  have hM0 := (abs_nonneg _).trans (hM 0)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))
  refine ⟨A,hA,fun d x => ?_⟩
  have hp (y) : 0 < f y := zero_lt_one.trans_le (h1 y)
  have hi : Integrable (fun y => f (x+y)) (gaussianReal 0 d) := (integrable_const C).mono'
    (hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (.of_forall fun y => by simpa only [Real.norm_eq_abs,abs_of_pos (hp _)] using hC (x+y))
  have hheat : 1 ≤ realHeat d f x := by
    unfold realHeat
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono (integrable_const (1:ℝ)) hi (fun y => h1 (x+y))
  have hid : heatAverage d (fun y => ENNReal.ofReal (f y)) x = ENNReal.ofReal (realHeat d f x) :=
    (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => (hp (x+y)).le)).symm
  rw [hid,← ENNReal.ofReal_div_of_pos (zero_lt_one.trans_le hheat)]
  apply ENNReal.ofReal_le_ofReal
  let u := (d:ℝ)*iteratedDeriv 2 f x/(2*f x) + A*d*Real.sqrt d
  have he : realHeat d f x / f x ≤ Real.exp u := by
    apply le_trans _ (Real.add_one_le_exp _)
    apply (div_le_iff₀ (hp x)).mpr
    have hh := realHeat_generator_upper hf hM (fun y => (abs_of_pos (hp y)).trans_le (hC y)) d x
    have hmul := mul_le_mul_of_nonneg_left (h1 x) (mul_nonneg (mul_nonneg hA d.coe_nonneg) (Real.sqrt_nonneg (d:ℝ)))
    have hid : (u+1)*f x = f x + (d:ℝ)*iteratedDeriv 2 f x/2 + A*d*Real.sqrt d*f x := by
      dsimp [u]; field_simp [(hp x).ne']; ring
    rw [hid]
    exact hh.trans (add_le_add_right (by simpa only [mul_one] using hmul) _)
  rw [show (d:ℝ)*(-iteratedDeriv 2 f x/(2*f x)) - A*d*Real.sqrt d = -u by dsimp [u]; ring,
    Real.exp_neg]
  calc
    _ ≤ (realHeat d f x / f x)⁻¹ := inv_anti₀ (div_pos (zero_lt_one.trans_le hheat) (hp x)) he
    _ = _ := inv_div _ _

end WXZ.BrownianModel
