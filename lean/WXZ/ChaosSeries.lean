import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Pointwise and strip-uniform convergence from the numerical majorant in
WXZ, proof of Proposition 4.2, display `ham_tail`. The Gaussian estimate
that supplies this majorant is a separate input. -/

namespace WXZ

open Filter
open scoped Topology

/-- A factorial raised to any positive real power dominates an exponential.
The ratio argument also works when the base is zero. -/
theorem summable_pow_div_factorial_rpow {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a) :
    Summable (fun n : ℕ => b ^ n / (n.factorial : ℝ) ^ a) := by
  have grow : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have ratio : Tendsto (fun n : ℕ => b / ((n + 1 : ℕ) : ℝ) ^ a) atTop (𝓝 0) :=
    grow.const_div_atTop b
  have nonneg_term (n : ℕ) : 0 ≤ b ^ n / (n.factorial : ℝ) ^ a :=
    div_nonneg (pow_nonneg hb _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
  filter_upwards [ratio.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (nonneg_term _)]
  calc
    b ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) ^ a =
        b / ((n + 1 : ℕ) : ℝ) ^ a * (b ^ n / (n.factorial : ℝ) ^ a) := by
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_mul_div_comm]
    _ ≤ 1 / 2 * (b ^ n / (n.factorial : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_right hn (nonneg_term _)

/-- Passing from the squared kernel norm bound in `wker_bd` to the
chaos second-moment series `cond_w` costs one factor of `n!`. -/
theorem summable_factorial_mul_kernel_sq
    {H b : ℝ} (hH : -(1 / 4 : ℝ) < H) (hb : 0 ≤ b)
    {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n)
    (bound : ∀ n, k n ≤ b ^ n / (n.factorial : ℝ) ^ (2 * H + 2)) :
    Summable (fun n => (n.factorial : ℝ) * k n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hk n)) _
    (summable_pow_div_factorial_rpow hb (by linarith : 0 < 2 * H + 1))
  intro n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    (n.factorial : ℝ) * k n ≤ n.factorial * (b ^ n / (n.factorial : ℝ) ^ (2 * H + 2)) :=
      mul_le_mul_of_nonneg_left (bound n) (Nat.cast_nonneg _)
    _ = b ^ n / (n.factorial : ℝ) ^ (2 * H + 1) := by
      rw [show 2 * H + 2 = (2 * H + 1) + 1 by linarith, Real.rpow_add_one hfac,
        mul_comm (n.factorial : ℝ), div_mul_eq_mul_div, mul_div_mul_right _ _ hfac]

/-- The summability test `conv_sum` for kernels with one reserved variable.
Here `k n` is the squared norm of the ordered kernel of degree `n` and
`v n` is the squared norm after symmetrizing the first `n` variables
of the kernel of degree `n+1`. -/
theorem summable_partial_symm_energy
    {H b : ℝ} (hH : -(1 / 4 : ℝ) < H) (hb : 0 ≤ b)
    {k v : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (hv : ∀ n, 0 ≤ v n)
    (bound : ∀ n, k n ≤ b ^ n / (n.factorial : ℝ) ^ (2 * H + 2))
    (contract : ∀ n, v n ≤ k (n + 1)) :
    Summable (fun n => (n.factorial : ℝ) * v n) := by
  have shift : Summable (fun n : ℕ => ((n + 1).factorial : ℝ) * k (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_factorial_mul_kernel_sq hH hb hk bound)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hv n)) ?_ shift
  intro n
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n)))
    (contract n) (hv n) (Nat.cast_nonneg _)

/-- With `E = Lp ℝ p μ`, this is the convergence step from the norm estimate
on each chaos to the sum at a fixed space-time point. -/
theorem summable_chaos_of_factorial_bound
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {u : ℕ → E}
    {H b : ℝ} (hH : -(1 / 4 : ℝ) < H) (hb : 0 ≤ b)
    (bound : ∀ n, ‖u n‖ ≤ b ^ n / (n.factorial : ℝ) ^ (H + 1 / 2)) :
    Summable u :=
  Summable.of_norm_bounded (summable_pow_div_factorial_rpow hb (by linarith : 0 < H + 1 / 2))
    bound

/-- The same radius `b` for every point of a strip gives uniform convergence
of the chaos partial sums on that strip. No compactness of the strip is needed. -/
theorem uniform_chaos_of_factorial_bound
    {X E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → X → E} {strip : Set X} {H b : ℝ}
    (hH : -(1 / 4 : ℝ) < H) (hb : 0 ≤ b)
    (bound : ∀ n x, x ∈ strip → ‖u n x‖ ≤ b ^ n / (n.factorial : ℝ) ^ (H + 1 / 2)) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, u n x)
      (fun x => ∑' n, u n x) atTop strip :=
  tendstoUniformlyOn_tsum_nat
    (summable_pow_div_factorial_rpow hb (by linarith : 0 < H + 1 / 2)) bound

section OrthogonalSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℝ (G n)]
  {V : ∀ n, G n →ₗᵢ[ℝ] E}

/-- A real isometric realization of each orthogonal chaos gives exactly the
series test `cond_w` after restoring its √(n!) Wiener–Itô normalization.
Construction and completeness of the actual Gaussian chaoses are separate. -/
theorem orthogonal_series_iff_weighted_kernel_sq
    (orth : OrthogonalFamily ℝ G V) (f : ∀ n, G n) :
    (Summable fun n => V n (Real.sqrt (n.factorial : ℝ) • f n)) ↔
      Summable fun n => (n.factorial : ℝ) * ‖f n‖ ^ 2 := by
  rw [orth.summable_iff_norm_sq_summable]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Exact squared norm of the convergent orthogonal sum, with the
zeroth chaos included. Taking a unit constant as the zeroth term gives the
second-moment formula used in Proposition 1.4. -/
theorem norm_sq_orthogonal_series
    (orth : OrthogonalFamily ℝ G V) (f : ∀ n, G n)
    (hs : Summable fun n => (n.factorial : ℝ) * ‖f n‖ ^ 2) :
    ‖∑' n, V n (Real.sqrt (n.factorial : ℝ) • f n)‖ ^ 2 =
      ∑' n, (n.factorial : ℝ) * ‖f n‖ ^ 2 := by
  have hsum := ((orthogonal_series_iff_weighted_kernel_sq orth f).2 hs).hasSum
  refine tendsto_nhds_unique_of_forall (hsum.norm.pow 2) hs.hasSum fun s => ?_
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using
    orth.norm_sum (fun n => Real.sqrt (n.factorial : ℝ) • f n) s

end OrthogonalSeries

end WXZ
