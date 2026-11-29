import WXZ.FactorialRate
import WXZ.MomentLimits
import WXZ.ChaosSolvabilityCriterion
import WXZ.PhysicalLpChaosSeries

/-! The factorial kernel estimate gives a uniform exponential bound on the
physical random field with the time and real-moment scale of Proposition 4.2. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- Summing the numerical majorant in (ham_tail) produces the paper's exact
scale; the same constant works for every real moment order and every time. -/
theorem physicalChaos_majorant_exp {H B : ℝ} (hlo : -(1/4 : ℝ) < H) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ) (_ : 2 ≤ p) (t : ℝ≥0),
      (∑' n : ℕ, (B * Real.sqrt (p-1) * (t:ℝ)^(H+1))^n /
        (n.factorial : ℝ)^(H+1/2)) ≤ C * Real.exp (C * MomentLimits.scale H (p,t)) := by
  let a := H + 1/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hden : 0 < 2*H+1 := by linarith
  obtain ⟨D,hD,hseries⟩ := factorial_power_series_exp_slack ha (ε := 1) (by norm_num)
  let c := (a+1) * B^(1/a)
  let C := max D c
  have hDC : D ≤ C := le_max_left _ _
  have hcC : c ≤ C := le_max_right _ _
  refine ⟨C, lt_of_lt_of_le zero_lt_one (hD.trans hDC), ?_⟩
  intro p hp t
  let b := B * Real.sqrt (p-1) * (t:ℝ)^(H+1)
  have hp0 : 0 ≤ p-1 := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpow : (b ^ (1/a)) ^ a = b := by
    rw [← Real.rpow_mul hb, one_div_mul_cancel ha.ne', Real.rpow_one]
  have hconv (n : ℕ) : b^n / (n.factorial:ℝ)^a =
      ((b^(1/a))^n / (n.factorial:ℝ))^a := by
    rw [Real.div_rpow (by positivity) (Nat.cast_nonneg _),
      ← Real.rpow_pow_comm (Real.rpow_nonneg hb _) a n, hpow]
  have hscale : 0 ≤ MomentLimits.scale H (p,t) := by
    unfold MomentLimits.scale
    positivity
  have htime : b^(1/a) = B^(1/a) * MomentLimits.scale H (p,t) := by
    unfold MomentLimits.scale
    dsimp only [b, Prod.fst, Prod.snd]
    rw [Real.mul_rpow (mul_nonneg hB (Real.sqrt_nonneg (p-1))) (Real.rpow_nonneg (show 0 ≤ (t:ℝ) from t.2) (H+1)),
      Real.mul_rpow hB (Real.sqrt_nonneg (p-1)), Real.sqrt_eq_rpow, ← Real.rpow_mul hp0,
      ← Real.rpow_mul (show 0 ≤ (t:ℝ) from t.2), mul_assoc]
    have h1 : (1/2 : ℝ)*(1/a) = 1/(2*H+1) := by
      dsimp [a]
      field_simp
    have h2 : (H+1)*(1/a) = (2*H+2)/(2*H+1) := by
      dsimp [a]
      field_simp
    rw [h1,h2]
  have hr : (a+1) * b^(1/a) = c * MomentLimits.scale H (p,t) := by
    rw [htime, ← mul_assoc]
  change (∑' n : ℕ, b^n / (n.factorial:ℝ)^a) ≤ _
  calc
    _ = _ := tsum_congr hconv
    _ ≤ D * Real.exp ((a+1) * b^(1/a)) := hseries _ (Real.rpow_nonneg hb _)
    _ ≤ C * Real.exp (C * MomentLimits.scale H (p,t)) := by
      rw [hr]
      exact mul_le_mul hDC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcC hscale))
        (Real.exp_pos _).le (zero_le_one.trans (hD.trans hDC))

universe u

/-- Proposition 4.2 before supplying Nelson's critical Gaussian contraction.
The single constant is selected before the model, time, position and moment order. -/
theorem physicalRoughMomentProposition_of_standardMehler {H : ℝ}
    (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P),
      let u := physicalCandidateField W hlo hhi
      PhysicalChaosCondition H ⊤ ∧ IsSkorokhodSolutionOn ⊤ W W.divergence u ∧
        (∀ v : SquareIntegrableField P, IsSkorokhodSolutionOn ⊤ W W.divergence v → EqualOnHorizon ⊤ u v) ∧
        ∀ {p : ℝ}, 2 ≤ p → StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p) →
          ∀ (t : ℝ≥0) (x : ℝ), MemLp (u.sample t x) (ENNReal.ofReal p) P ∧
            lpNorm (u.sample t x) (ENNReal.ofReal p) P ≤ C * Real.exp (C * MomentLimits.scale H (p,t)) := by
  obtain ⟨B,hB,hsum⟩ := physicalChaosLp_majorant.{u} hlo hhi
  obtain ⟨C,hC,hbound⟩ := physicalChaos_majorant_exp hlo hB
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ W
  have hu := physicalCandidateField_global_solution_of_spectral_bound W hlo hhi
  refine ⟨physicalChaosCondition_of_above_threshold W hlo hhi ⊤, hu, fun _ hv => hu.equalOnHorizon hv, ?_⟩
  intro p hp hc t x
  exact ⟨physicalCandidateField_memLp W hlo hhi hp hc t x,
    (hsum W hp hc t x).trans (hbound p hp t)⟩

end WXZ
