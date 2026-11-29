import WXZ.KernelWeight
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integration in the time-frequency variable on the right of WXZ equation
`inner1`. The nonnegative integral can be used directly in a Tonelli argument. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WXZ

/-- The normalized frequency-side integral after changing to cumulative
spatial frequencies. The `n` spatial Fourier factors and the time Plancherel
factor give the power `n + 1` of the reciprocal of `2π`. -/
def resolventTimeEnergy (H : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((2 * Real.pi)⁻¹)) ^ (n + 1) *
    ∫⁻ ω : ℝ, ENNReal.ofReal (1 / (1 + ω ^ 2)) *
      ∫⁻ η : Fin n → ℝ, ENNReal.ofReal
        (kernelWeight (1 - 2 * H) η / ∏ j, resolventDenominator ω (η j))

/-- A single constant controls every chaos order. The frequency-decay factor
in the spatial estimate is at most one, and the remaining Cauchy weight
has integral π. -/
theorem resolventTimeEnergy_bound (H : ℝ) (hlo : -(1 / 4 : ℝ) < H) (hhi : H < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, resolventTimeEnergy H n ≤ ENNReal.ofReal (C ^ n) := by
  obtain ⟨C, hC, hspace⟩ := spatial_resolvent_bound H hlo hhi
  refine ⟨C, hC, ?_⟩
  intro n
  let f (ω : ℝ) (η : Fin n → ℝ) := kernelWeight (1 - 2 * H) η /
    ∏ j, resolventDenominator ω (η j)
  have hinner (ω : ℝ) : (∫⁻ η, ENNReal.ofReal (f ω η)) ≤ ENNReal.ofReal (C ^ n) := by
    obtain ⟨hInt, hBound⟩ := hspace n ω
    have h0 (η : Fin n → ℝ) : 0 ≤ f ω η := by
      exact div_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall h0)]
    apply ENNReal.ofReal_le_ofReal
    refine hBound.trans ?_
    apply mul_le_of_le_one_right (pow_nonneg hC.le n)
    apply Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ω])
    have hH : 0 ≤ 1 + 2 * H := by linarith
    have := mul_nonneg hH (Nat.cast_nonneg (α := ℝ) n)
    linarith
  let w (ω : ℝ) := ENNReal.ofReal (1 / (1 + ω ^ 2))
  have hw : (∫⁻ ω, w ω) = ENNReal.ofReal Real.pi := by
    dsimp [w]
    simp only [one_div]
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (Filter.Eventually.of_forall fun x ↦ by positivity), integral_univ_inv_one_add_sq]
  have htime :
      (∫⁻ ω, w ω * ∫⁻ η, ENNReal.ofReal (f ω η)) ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal (C ^ n) := by
    calc
      _ ≤ ∫⁻ ω, w ω * ENNReal.ofReal (C ^ n) :=
        lintegral_mono fun ω ↦ mul_le_mul_right (hinner ω) _
      _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hw]
  let r : ℝ := (2 * Real.pi)⁻¹
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith [Real.two_le_pi]
  have hn : r ^ (n + 1) * Real.pi ≤ 1 := by
    have hnorm : r * Real.pi = 1 / 2 := by
      dsimp [r]
      field_simp
    rw [pow_succ, mul_assoc, hnorm]
    nlinarith [pow_le_one₀ hr0 hr1 (n := n)]
  have hnorm : ENNReal.ofReal r ^ (n + 1) * ENNReal.ofReal Real.pi ≤ 1 := by
    rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
    simpa using ENNReal.ofReal_le_ofReal hn
  change ENNReal.ofReal r ^ (n + 1) * _ ≤ _
  calc
    _ ≤ ENNReal.ofReal r ^ (n + 1) * (ENNReal.ofReal Real.pi * ENNReal.ofReal (C ^ n)) :=
      mul_le_mul_right htime _
    _ ≤ 1 * ENNReal.ofReal (C ^ n) := by
      rw [← mul_assoc]
      exact mul_le_mul_left hnorm _
    _ = _ := one_mul _

end WXZ
