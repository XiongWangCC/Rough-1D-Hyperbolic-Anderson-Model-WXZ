/-
Copyright (c) 2026 The lean-malliavin contributors. All rights reserved.
Released under Apache 2.0, see ../third-party/lean-malliavin-LICENSE.
The scalar Hermite recurrence and centered Gaussian polynomial integration
proofs are adapted from Malliavin/BrownianHermite.lean and
Malliavin/GaussianHermite.lean at savarin/lean-malliavin revision
a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Variance-parametrized Hermite polynomials for the Wick powers of one
Gaussian coordinate, including zero variance. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace WXZ.Hermite

/-- The monic Hermite family with variance parameter `variance`, characterized by
`H₀ = 1`, `H₁ = X`, and `Hₙ₊₂ = X Hₙ₊₁ - (n+1) variance Hₙ`. -/
noncomputable def varianceHermite (variance : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 =>
      Polynomial.X * varianceHermite variance (n + 1) -
        Polynomial.C (variance * (n + 1)) * varianceHermite variance n

/-- Unified successor recurrence for variance-parametrized Hermite polynomials. -/
theorem varianceHermite_succ (variance : ℝ) (n : ℕ) :
    varianceHermite variance (n + 1) =
      Polynomial.X * varianceHermite variance n -
        Polynomial.C (variance * n) * varianceHermite variance (n - 1) := by
  cases n with
  | zero => simp [varianceHermite]
  | succ n => simp [varianceHermite]

/-- Variance-parametrized Hermite polynomials form an Appell sequence. -/
theorem derivative_varianceHermite (variance : ℝ) (n : ℕ) :
    Polynomial.derivative (varianceHermite variance n) =
      Polynomial.C (n : ℝ) * varianceHermite variance (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [varianceHermite]
  | one => simp [varianceHermite]
  | more n hn hn1 =>
      rw [varianceHermite]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, Polynomial.derivative_C, one_mul, zero_mul, zero_add]
      simp only [Nat.add_sub_cancel] at hn1
      rw [hn1, hn]
      push_cast
      simp_rw [varianceHermite_succ variance n]
      simp only [map_add, map_mul]
      norm_num
      rw [show Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) by
        exact Polynomial.C_ofNat 2]
      ring

/-- Centered Gaussian moments satisfy the Stein recurrence. -/
theorem integral_pow_succ_centeredGaussian (variance : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 1) ∂gaussianReal 0 variance) =
      (variance : ℝ) * n * ∫ x : ℝ, x ^ (n - 1) ∂gaussianReal 0 variance := by
  have hmoment (k : ℕ) :
      (∫ x : ℝ, x ^ k ∂gaussianReal 0 variance) =
        iteratedDeriv k (mgf (fun x : ℝ ↦ x) (gaussianReal 0 variance)) 0 := by
    rw [iteratedDeriv_mgf_zero (by simp)]
    rfl
  rw [hmoment (n + 1), hmoment (n - 1), mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  have hderiv :
      deriv (fun t : ℝ ↦ Real.exp ((variance : ℝ) * t ^ 2 / 2)) =
        fun t ↦ (variance : ℝ) * t * Real.exp ((variance : ℝ) * t ^ 2 / 2) := by
    funext t
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
      Nat.cast_ofNat, DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul,
      deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
    ring
  rw [iteratedDeriv_succ', hderiv]
  simp only [mul_assoc]
  rw [iteratedDeriv_const_mul_field]
  apply congrArg (fun z : ℝ ↦ (variance : ℝ) * z)
  have hmul := iteratedDeriv_mul (n := n) (x := (0 : ℝ))
    (f := id) (g := fun t : ℝ ↦ Real.exp ((variance : ℝ) * t ^ 2 / 2))
    (by fun_prop) (by fun_prop)
  change iteratedDeriv n
    (id * fun t : ℝ ↦ Real.exp ((variance : ℝ) * t ^ 2 / 2)) 0 = _
  rw [hmul]
  cases n with
  | zero => simp [iteratedDeriv_id]
  | succ n =>
      rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_id]
      · intro b _hb hb1
        simp [iteratedDeriv_id, hb1]
      · simp

/-- Every polynomial is integrable under a centered Gaussian law. -/
theorem integrable_polynomial_centeredGaussian (variance : ℝ≥0) (p : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ p.eval x) (gaussianReal 0 variance) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      exact (hp.add hq).congr <| Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, Polynomial.eval_add]
  | monomial n a =>
      simpa only [Polynomial.eval_monomial] using
        (integrable_pow_of_mem_interior_integrableExpSet
          (X := fun x : ℝ ↦ x) (by simp) n).const_mul a

/-- Gaussian integration by parts for real polynomials. -/
theorem integral_mul_polynomial_centeredGaussian (variance : ℝ≥0) (p : Polynomial ℝ) :
    (∫ x : ℝ, x * p.eval x ∂gaussianReal 0 variance) =
      (variance : ℝ) * ∫ x : ℝ, p.derivative.eval x ∂gaussianReal 0 variance := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have hxp : Integrable (fun x : ℝ ↦ x * p.eval x)
          (gaussianReal 0 variance) := by
        refine (integrable_polynomial_centeredGaussian variance
          (Polynomial.X * p)).congr <| Filter.Eventually.of_forall fun x ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
      have hxq : Integrable (fun x : ℝ ↦ x * q.eval x)
          (gaussianReal 0 variance) := by
        refine (integrable_polynomial_centeredGaussian variance
          (Polynomial.X * q)).congr <| Filter.Eventually.of_forall fun x ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
      simp only [Polynomial.eval_add, mul_add, Polynomial.derivative_add]
      rw [integral_add hxp hxq,
        integral_add (integrable_polynomial_centeredGaussian variance p.derivative)
          (integrable_polynomial_centeredGaussian variance q.derivative), hp, hq]
      ring
  | monomial n a =>
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      calc
        (∫ x : ℝ, x * (a * x ^ n) ∂gaussianReal 0 variance) =
            a * ∫ x : ℝ, x ^ (n + 1) ∂gaussianReal 0 variance := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with x
          rw [pow_succ]
          ring
        _ = a * ((variance : ℝ) * n *
            ∫ x : ℝ, x ^ (n - 1) ∂gaussianReal 0 variance) := by
          rw [integral_pow_succ_centeredGaussian]
        _ = (variance : ℝ) *
            ∫ x : ℝ, a * n * x ^ (n - 1) ∂gaussianReal 0 variance := by
          rw [integral_const_mul]
          ring

/-- Generalized Hermite polynomials of positive order are centered under their matching
centered Gaussian law. -/
theorem integral_varianceHermite_centeredGaussian (variance : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, (varianceHermite (variance : ℝ) n).eval x
      ∂gaussianReal 0 variance) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [varianceHermite]
  | succ n =>
      simp only [Nat.succ_ne_zero, ite_false]
      rw [varianceHermite_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      have hx : Integrable (fun x : ℝ ↦ x *
          (varianceHermite (variance : ℝ) n).eval x)
          (gaussianReal 0 variance) := by
        refine (integrable_polynomial_centeredGaussian variance
          (Polynomial.X * varianceHermite (variance : ℝ) n)).congr <|
            Filter.Eventually.of_forall fun x ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
      have hc : Integrable (fun x : ℝ ↦
          ((variance : ℝ) * n) *
            (varianceHermite (variance : ℝ) (n - 1)).eval x)
          (gaussianReal 0 variance) :=
        (integrable_polynomial_centeredGaussian variance
          (varianceHermite (variance : ℝ) (n - 1))).const_mul _
      rw [integral_sub hx hc, integral_mul_polynomial_centeredGaussian,
        derivative_varianceHermite]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [integral_const_mul, integral_const_mul]
      ring

/-- Raising one Hermite order transfers one order to the other factor in Gaussian inner
products. -/
theorem integral_varianceHermite_succ_mul_centeredGaussian
    (variance : ℝ≥0) (m n : ℕ) :
    (∫ x : ℝ, (varianceHermite (variance : ℝ) (m + 1)).eval x *
        (varianceHermite (variance : ℝ) n).eval x ∂gaussianReal 0 variance) =
      (variance : ℝ) * n *
        ∫ x : ℝ, (varianceHermite (variance : ℝ) m).eval x *
          (varianceHermite (variance : ℝ) (n - 1)).eval x
          ∂gaussianReal 0 variance := by
  rw [varianceHermite_succ]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, sub_mul]
  have hfirst : Integrable (fun x : ℝ ↦
      x * (varianceHermite (variance : ℝ) m).eval x *
        (varianceHermite (variance : ℝ) n).eval x)
      (gaussianReal 0 variance) := by
    refine (integrable_polynomial_centeredGaussian variance
      (Polynomial.X * varianceHermite (variance : ℝ) m *
        varianceHermite (variance : ℝ) n)).congr <|
          Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
  have hsecond : Integrable (fun x : ℝ ↦
      ((variance : ℝ) * m *
        (varianceHermite (variance : ℝ) (m - 1)).eval x) *
          (varianceHermite (variance : ℝ) n).eval x)
      (gaussianReal 0 variance) := by
    refine (integrable_polynomial_centeredGaussian variance
      (Polynomial.C ((variance : ℝ) * m) *
        varianceHermite (variance : ℝ) (m - 1) *
          varianceHermite (variance : ℝ) n)).congr <|
            Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [integral_sub hfirst hsecond]
  have hstein := integral_mul_polynomial_centeredGaussian variance
    (varianceHermite (variance : ℝ) m * varianceHermite (variance : ℝ) n)
  simp only [Polynomial.eval_mul] at hstein
  have hstein' :
      (∫ x : ℝ, x * (varianceHermite (variance : ℝ) m).eval x *
          (varianceHermite (variance : ℝ) n).eval x
          ∂gaussianReal 0 variance) =
        (variance : ℝ) *
          ∫ x : ℝ, ((varianceHermite (variance : ℝ) m *
            varianceHermite (variance : ℝ) n).derivative).eval x
            ∂gaussianReal 0 variance := by
    calc
      (∫ x : ℝ, x * (varianceHermite (variance : ℝ) m).eval x *
          (varianceHermite (variance : ℝ) n).eval x
          ∂gaussianReal 0 variance) =
          ∫ x : ℝ, x * ((varianceHermite (variance : ℝ) m).eval x *
            (varianceHermite (variance : ℝ) n).eval x)
            ∂gaussianReal 0 variance := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := hstein
  rw [hstein']
  have hderiv :
      (∫ x : ℝ, ((varianceHermite (variance : ℝ) m *
          varianceHermite (variance : ℝ) n).derivative).eval x
          ∂gaussianReal 0 variance) =
        m * (∫ x : ℝ, (varianceHermite (variance : ℝ) (m - 1)).eval x *
          (varianceHermite (variance : ℝ) n).eval x
          ∂gaussianReal 0 variance) +
        n * (∫ x : ℝ, (varianceHermite (variance : ℝ) m).eval x *
          (varianceHermite (variance : ℝ) (n - 1)).eval x
          ∂gaussianReal 0 variance) := by
    rw [Polynomial.derivative_mul, derivative_varianceHermite,
      derivative_varianceHermite]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have hleft : Integrable (fun x : ℝ ↦
        (m * (varianceHermite (variance : ℝ) (m - 1)).eval x) *
          (varianceHermite (variance : ℝ) n).eval x)
        (gaussianReal 0 variance) := by
      refine (integrable_polynomial_centeredGaussian variance
        (Polynomial.C (m : ℝ) * varianceHermite (variance : ℝ) (m - 1) *
          varianceHermite (variance : ℝ) n)).congr <|
            Filter.Eventually.of_forall fun x ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
    have hright : Integrable (fun x : ℝ ↦
        (varianceHermite (variance : ℝ) m).eval x *
          (n * (varianceHermite (variance : ℝ) (n - 1)).eval x))
        (gaussianReal 0 variance) := by
      refine (integrable_polynomial_centeredGaussian variance
        (varianceHermite (variance : ℝ) m * Polynomial.C (n : ℝ) *
          varianceHermite (variance : ℝ) (n - 1))).congr <|
            Filter.Eventually.of_forall fun x ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [integral_add hleft hright]
    have hleftIntegral :
        (∫ x : ℝ, (m * (varianceHermite (variance : ℝ) (m - 1)).eval x) *
            (varianceHermite (variance : ℝ) n).eval x
            ∂gaussianReal 0 variance) =
          m * ∫ x : ℝ, (varianceHermite (variance : ℝ) (m - 1)).eval x *
            (varianceHermite (variance : ℝ) n).eval x
            ∂gaussianReal 0 variance := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hrightIntegral :
        (∫ x : ℝ, (varianceHermite (variance : ℝ) m).eval x *
            (n * (varianceHermite (variance : ℝ) (n - 1)).eval x)
            ∂gaussianReal 0 variance) =
          n * ∫ x : ℝ, (varianceHermite (variance : ℝ) m).eval x *
            (varianceHermite (variance : ℝ) (n - 1)).eval x
            ∂gaussianReal 0 variance := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [hleftIntegral, hrightIntegral]
  rw [hderiv]
  have hsecondIntegral :
      (∫ x : ℝ, ((variance : ℝ) * m *
          (varianceHermite (variance : ℝ) (m - 1)).eval x) *
            (varianceHermite (variance : ℝ) n).eval x
          ∂gaussianReal 0 variance) =
        (variance : ℝ) * m *
          ∫ x : ℝ, (varianceHermite (variance : ℝ) (m - 1)).eval x *
            (varianceHermite (variance : ℝ) n).eval x
            ∂gaussianReal 0 variance := by
    calc
      (∫ x : ℝ, ((variance : ℝ) * m *
          (varianceHermite (variance : ℝ) (m - 1)).eval x) *
            (varianceHermite (variance : ℝ) n).eval x
          ∂gaussianReal 0 variance) =
          ∫ x : ℝ, ((variance : ℝ) * m) *
            ((varianceHermite (variance : ℝ) (m - 1)).eval x *
              (varianceHermite (variance : ℝ) n).eval x)
            ∂gaussianReal 0 variance := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := by rw [integral_const_mul]
  rw [hsecondIntegral]
  ring

/-- Generalized Hermite polynomials are orthogonal under the centered Gaussian law with their
matching variance, with squared norm `n! variance^n`. -/
theorem integral_varianceHermite_mul_centeredGaussian
    (variance : ℝ≥0) (m n : ℕ) :
    (∫ x : ℝ, (varianceHermite (variance : ℝ) m).eval x *
        (varianceHermite (variance : ℝ) n).eval x ∂gaussianReal 0 variance) =
      if m = n then m.factorial * (variance : ℝ) ^ m else 0 := by
  induction m generalizing n with
  | zero =>
      simp only [varianceHermite, Polynomial.eval_one, one_mul, Nat.factorial_zero,
        Nat.cast_one, one_mul, pow_zero]
      rw [integral_varianceHermite_centeredGaussian]
      by_cases hn : n = 0
      · simp [hn]
      · have hn' : 0 ≠ n := Ne.symm hn
        simp [hn, hn']
  | succ m ih =>
      rw [integral_varianceHermite_succ_mul_centeredGaussian]
      cases n with
      | zero => simp
      | succ n =>
          simp only [Nat.add_sub_cancel]
          rw [ih n]
          by_cases hmn : m = n
          · subst n
            simp [Nat.factorial_succ, pow_succ]
            ring
          · simp [hmn]

private def polynomialAverage (v : ℝ≥0) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂gaussianReal 0 v
  map_add' p q := by
    simp only [Polynomial.eval_add]
    exact integral_add (integrable_polynomial_centeredGaussian v p)
      (integrable_polynomial_centeredGaussian v q)
  map_smul' c p := by
    simp [Polynomial.smul_eq_C_mul, integral_const_mul]

/-- A Wick polynomial of order m+1 moves one derivative onto an arbitrary
polynomial test. This Stein identity also holds for the zero-variance law. -/
theorem wick_stein (v : ℝ≥0) (m : ℕ) (p : Polynomial ℝ) :
    (∫ x, (varianceHermite v (m+1)).eval x * p.eval x ∂gaussianReal 0 v) =
      (v : ℝ) * ∫ x, (varianceHermite v m).eval x * p.derivative.eval x ∂gaussianReal 0 v := by
  let A := polynomialAverage v
  let q := varianceHermite v m
  have hs : varianceHermite v (m+1) = Polynomial.X * q - (v : ℝ) • q.derivative := by
    rw [varianceHermite_succ, Polynomial.smul_eq_C_mul]
    simp [q, derivative_varianceHermite, Polynomial.C_mul, mul_assoc]
  have hibp : A (Polynomial.X * (q * p)) = (v : ℝ) * A ((q*p).derivative) := by
    simpa [A, polynomialAverage] using integral_mul_polynomial_centeredGaussian v (q*p)
  have heq : varianceHermite v (m+1) * p =
      Polynomial.X * (q*p) - (v : ℝ) • (q.derivative * p) := by
    rw [hs, sub_mul, smul_mul_assoc, mul_assoc]
  calc
    _ = A (varianceHermite v (m+1) * p) := by simp [A, polynomialAverage]
    _ = (v : ℝ) * A (q * p.derivative) := by
      rw [heq, map_sub, map_smul, hibp, Polynomial.derivative_mul, map_add]
      simp only [smul_eq_mul]
      ring
    _ = _ := by simp [A, polynomialAverage, q]

/-- Stein reduction for a second Hermite polynomial evaluated at an affine
coordinate. -/
theorem wick_stein_affine (v : ℝ≥0) (w c y : ℝ) (m n : ℕ) :
    (∫ x, (varianceHermite v (m+1)).eval x * (varianceHermite w n).eval (c*x+y)
      ∂gaussianReal 0 v) = (v : ℝ) * c * n *
      ∫ x, (varianceHermite v m).eval x * (varianceHermite w (n-1)).eval (c*x+y)
        ∂gaussianReal 0 v := by
  let p := (varianceHermite w n).comp (Polynomial.C c * Polynomial.X + Polynomial.C y)
  have h := wick_stein v m p
  simp only [p, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C] at h
  rw [h]
  simp only [Polynomial.derivative_comp, derivative_varianceHermite, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C, mul_one,
    zero_mul, zero_add, add_zero, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rw [← integral_const_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

end WXZ.Hermite
