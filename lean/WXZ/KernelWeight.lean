import WXZ.CumulativeFrequency
import WXZ.ResolventProduct

/-! The spatial integral on the right of (inner1), after the change to
cumulative frequencies. The constant is chosen before n and ω. -/

noncomputable section

open MeasureTheory Finset

namespace WXZ

def kernelWeight {n : ℕ} (a : ℝ) (η : Fin n → ℝ) : ℝ :=
  ∏ j, |η j - previousFrequency η j| ^ a

private def sheetPower {n : ℕ} (a : ℝ) (s : Finset (Fin n)) (k : Fin n) : ℝ :=
  a * FrequencySheets.multiplicity s k

private theorem power_difference_bound (a x y : ℝ) (ha : 0 ≤ a) :
    |x - y| ^ a ≤ (2 : ℝ) ^ a * (|x| ^ a + |y| ^ a) := by
  have h : |x - y| ≤ 2 * max |x| |y| := by
    have := abs_add_le x (-y)
    rw [abs_neg, ← sub_eq_add_neg] at this
    linarith [le_max_left |x| |y|, le_max_right |x| |y|]
  refine (Real.rpow_le_rpow (abs_nonneg _) h ha).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_max_of_le_left (abs_nonneg x))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [max_eq_left hyx]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

private theorem kernelWeight_le (a : ℝ) (ha : 0 < a) {n : ℕ} (η : Fin n → ℝ) :
    kernelWeight a η ≤ ((2 : ℝ) ^ a) ^ n *
      ∑ s : Finset (Fin n), ∏ k, |η k| ^ sheetPower a s k := by
  have h (j : Fin n) :
      |η j - previousFrequency η j| ^ a ≤ (2 : ℝ) ^ a *
        (|η j| ^ a + |η (FrequencySheets.predecessor j)| ^ a) := by
    apply (power_difference_bound a _ _ ha.le).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    by_cases hj : j.val = 0
    · simp [previousFrequency, hj, Real.zero_rpow ha.ne', Real.rpow_nonneg]
    · simp [previousFrequency, hj]
  calc
    _ ≤ ∏ j, ((2 : ℝ) ^ a * (|η j| ^ a + |η (FrequencySheets.predecessor j)| ^ a)) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => h j)
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [FrequencySheets.expand (fun k => |η k| ^ a)]
      simp only [sheetPower, Real.rpow_mul_natCast (abs_nonneg _)]

theorem spatial_resolvent_bound (H : ℝ) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ω : ℝ),
      Integrable (fun η : Fin n → ℝ => kernelWeight (1-2*H) η / ∏ j, resolventDenominator ω (η j)) ∧
      (∫ η : Fin n → ℝ, kernelWeight (1-2*H) η / ∏ j, resolventDenominator ω (η j))
        ≤ C ^ n * (1+ω^2)^(-(1+2*H)*n/2) := by
  classical
  let a := 1 - 2 * H
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨C, hC, hc⟩ := resolvent_sheet_sum_bound H hlo hhi
  refine ⟨2 * (2 : ℝ)^a * C, by positivity, ?_⟩
  intro n ω
  apply hc n (univ : Finset (Finset (Fin n))) (sheetPower a) ((2 : ℝ)^a) (kernelWeight a)
    (by positivity) _ (fun η => Finset.prod_nonneg (fun _ _ => by positivity)) (by simp) _ _
    (fun η => by simpa using kernelWeight_le a ha η) ω
  · unfold kernelWeight
    apply Finset.measurable_prod
    intro j _
    by_cases hj : j.val = 0 <;> simp [previousFrequency, hj] <;> fun_prop
  · intro s _ k
    have h := FrequencySheets.multiplicity_le_two s k
    have hcases : FrequencySheets.multiplicity s k = 0 ∨
        FrequencySheets.multiplicity s k = 1 ∨ FrequencySheets.multiplicity s k = 2 := by omega
    rcases hcases with hh | hh | hh <;> simp [sheetPower, hh, a, mul_comm]
  · intro s _
    simp only [sheetPower, ← Finset.mul_sum, ← Nat.cast_sum,
      FrequencySheets.multiplicity_sum, a, mul_comm]
end WXZ
