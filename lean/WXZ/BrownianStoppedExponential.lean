import WXZ.BrownianStoppedLimit
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Square-root exponential integrability of the full stopped frequency tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- Sum nonnegative even Taylor coefficients with geometrically bounded integrals. -/
private theorem exp_bound_of_cosh_terms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : Ω → ℝ) (hm : AEStronglyMeasurable z μ)
    (h : ∀ k : ℕ, let F := fun ω => z ω ^ (2*k) / ((2*k).factorial:ℝ)
      Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ (1/2:ℝ)^k) :
    Integrable (fun ω => Real.exp (z ω)) μ ∧ (∫ ω, Real.exp (z ω) ∂μ) ≤ 4 := by
  let F := fun (k : ℕ) ω => z ω ^ (2*k) / ((2*k).factorial:ℝ)
  have hp (k ω) : 0 ≤ F k ω := by
    dsimp [F]
    exact div_nonneg ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _)
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hi : Summable fun k => ∫ ω, F k ω ∂μ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg (hp k)) (fun k => (h k).2) hs
  have hnorm : Summable fun k => ∫ ω, ‖F k ω‖ ∂μ := by
    simpa only [Real.norm_of_nonneg (hp _ _)] using hi
  have heq : (∑' k, ∫ ω, F k ω ∂μ) = ∫ ω, Real.cosh (z ω) ∂μ := by
    rw [integral_tsum_of_summable_integral_norm (fun k => (h k).1) hnorm]
    simp only [← Real.cosh_eq_tsum]
  have hlow := hi.le_tsum 0 (fun k _ => integral_nonneg (hp k))
  have hzero : (∫ ω, F 0 ω ∂μ) = 1 := by simp [F]
  rw [hzero, heq] at hlow
  have hcos : Integrable (fun ω => Real.cosh (z ω)) μ := .of_integral_ne_zero (by linarith)
  have hle (ω) : Real.exp (z ω) ≤ 2 * Real.cosh (z ω) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-z ω)]
  have hbound := hcos.const_mul 2
  have hei : Integrable (fun ω => Real.exp (z ω)) μ :=
    hbound.mono' (Real.continuous_exp.comp_aestronglyMeasurable hm)
      (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hle ω)
  refine ⟨hei, (integral_mono hei hbound hle).trans ?_⟩
  have hu := hi.tsum_le_tsum (fun k => (h k).2) hs
  rw [heq, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at hu
  rw [integral_const_mul]
  linarith

/-- Equation (exp33) with a constant uniform in all real radii R ≥ 1. -/
theorem stoppedInteraction_exponential_tail {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R : ℝ}, 1 ≤ R →
      let z := fun ω => c * R^(H+1/4) * Real.sqrt |stoppedInteraction hlo hhi ω - killedCutoff H R ω|
      Integrable (fun ω => Real.exp (z ω)) law ∧ (∫ ω, Real.exp (z ω) ∂law) ≤ 4 := by
  obtain ⟨C,hC,h⟩ := stoppedInteraction_even_tail hlo hhi
  let c := Real.sqrt ((2*C)⁻¹)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c^2 * C = 1/2 := by
    rw [show c^2 = (2*C)⁻¹ from Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨c,hc,?_⟩
  intro R hR z
  let D := fun ω => |stoppedInteraction hlo hhi ω - killedCutoff H R ω|
  let b := 2*H+1/2
  have hr : 0 < R := by linarith
  have hmD : AEStronglyMeasurable D law := continuous_abs.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable (stoppedInteraction hlo hhi)).sub (measurable_killedCutoff H R).aestronglyMeasurable)
  have hmz : AEStronglyMeasurable z law := (Real.continuous_sqrt.comp_aestronglyMeasurable hmD).const_mul _
  apply exp_bound_of_cosh_terms law z hmz
  intro k F
  rcases k with _ | k
  · simp [F]
  let m := k+1
  let N := (2*m).factorial
  let A := (c^2 * R^b)^m / (N:ℝ)
  have hN : (0:ℝ) < N := Nat.cast_pos.2 (Nat.factorial_pos _)
  have he (ω) : F ω = A * D ω ^ m := by
    have hz : z ω ^ 2 = c^2 * R^b * D ω := by
      change (c * R^(H+1/4) * Real.sqrt (D ω))^2 = _
      rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), ← Real.rpow_mul_natCast hr.le]
      congr 2
      dsimp [b]
      ring
    change z ω ^ (2*m) / (N:ℝ) = _
    rw [pow_mul, hz, mul_pow]
    dsimp only [A]
    ring
  have h2m : NeZero (2*m) := ⟨by dsimp [m]; omega⟩
  obtain ⟨hi,hb⟩ := h (2*m) (even_two_mul _) hR
  have hsq (ω) : (F ω)^2 = A^2 * D ω^(2*m) := by rw [he, mul_pow, ← pow_mul, Nat.mul_comm m 2]
  have hI : Integrable (fun ω => F ω ^ 2) law := by
    simp_rw [hsq]
    exact hi.const_mul _
  have hLp : MemLp F 2 law := (memLp_two_iff_integrable_sq (by
    change AEStronglyMeasurable (fun ω => z ω ^ (2*m) / (N:ℝ)) law
    simpa only [div_eq_mul_inv, Pi.pow_apply] using (hmz.pow (2*m)).mul_const (N:ℝ)⁻¹)).2 hI
  have hbound : A^2 * (C^(2*m) * (N:ℝ)^2 * R^(-(2*H+1/2)*((2*m:ℕ):ℝ))) =
      ((1/2:ℝ)^m)^2 := by
    have heR : ((R^b)^m) ^ (2:ℕ) = R^(b*(2*m:ℕ)) := by
      rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_mul_natCast hr.le]
      push_cast
      ring_nf
    dsimp only [A]
    rw [div_pow, mul_pow, mul_pow, show C^(2*m) = (C^m)^2 by rw [←pow_mul, Nat.mul_comm]]
    have hcancel : R^(b*(2*m:ℕ)) * R^(-(2*H+1/2)*((2*m:ℕ):ℝ)) = 1 := by
      rw [← Real.rpow_add hr, show b*(2*m:ℕ) + -(2*H+1/2)*((2*m:ℕ):ℝ) = 0 by dsimp [b]; ring, Real.rpow_zero]
    rw [heR]
    conv_rhs => rw [← hc2, mul_pow, mul_pow]
    calc
      _ = (((c^2)^m)^2 * (C^m)^2) *
          (R^(b*(2*m:ℕ)) * R^(-(2*H+1/2)*((2*m:ℕ):ℝ))) := by field_simp
      _ = _ := by rw [hcancel, mul_one]
  have hupper : (∫ ω, (F ω)^2 ∂law) ≤ ((1/2:ℝ)^m)^2 := by
    simp_rw [hsq]
    rw [integral_const_mul, ← hbound]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hv := variance_nonneg F law
  rw [variance_eq_sub hLp] at hv
  change 0 ≤ (∫ ω, F ω ^ 2 ∂law) - (∫ ω, F ω ∂law)^2 at hv
  refine ⟨hLp.integrable (by norm_num), ?_⟩
  change _ ≤ (1/2:ℝ)^m
  nlinarith [pow_pos (by norm_num : (0:ℝ) < 1/2) m]

end WXZ.BrownianModel
