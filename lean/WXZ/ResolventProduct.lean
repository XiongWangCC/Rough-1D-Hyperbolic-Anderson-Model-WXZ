import WXZ.ScalarResolvent
import Mathlib.MeasureTheory.Integral.Pi

/-! Integration of the finite monomial expansion following WXZ equation `inner1`. -/

noncomputable section

open MeasureTheory

namespace WXZ

def resolventDenominator (ω η : ℝ) : ℝ :=
  ‖(1 - Complex.I * (ω : ℂ)) ^ 2 + (η : ℂ) ^ 2‖ ^ 2

/-- Integrate an expansion in admissible frequency powers on ℝⁿ. The
constant C depends only on H. The numerator, its expansion, and the
frequency are all quantified after C. -/
theorem resolvent_sheet_sum_bound (H : ℝ) (hlo : -(1 / 4 : ℝ) < H) (hhi : H < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {ι : Type} (T : Finset ι)
      (α : ι → Fin n → ℝ) (D : ℝ) (g : (Fin n → ℝ) → ℝ),
      0 ≤ D → Measurable g → (∀ η, 0 ≤ g η) → T.card ≤ 2 ^ n →
      (∀ s ∈ T, ∀ j, α s j = 0 ∨ α s j = 1 - 2 * H ∨ α s j = 2 * (1 - 2 * H)) →
      (∀ s ∈ T, (∑ j, α s j) = n * (1 - 2 * H)) →
      (∀ η, g η ≤ D ^ n * ∑ s ∈ T, ∏ j, |η j| ^ α s j) →
      ∀ ω : ℝ,
        Integrable (fun η ↦ g η / ∏ j, resolventDenominator ω (η j)) ∧
        (∫ η, g η / ∏ j, resolventDenominator ω (η j)) ≤
          (2 * D * C) ^ n * (1 + ω ^ 2) ^ (-(1 + 2 * H) * n / 2) := by
  classical
  obtain ⟨C, hC, hprod⟩ := scalarResolvent_product_bound H hlo hhi
  refine ⟨C, hC, ?_⟩
  intro n ι T α D g hD hg hg0 hcard hexp hsum hgraph ω
  let W (η : Fin n → ℝ) := ∏ j, resolventDenominator ω (η j)
  let F (s : ι) (j : Fin n) (x : ℝ) := |x| ^ (α s j) / resolventDenominator ω x
  let P (s : ι) (η : Fin n → ℝ) := ∏ j, F s j (η j)
  let B := (1 + ω ^ 2) ^ (-(1 + 2 * H) * n / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW (η : Fin n → ℝ) : 0 ≤ W η := by
    apply Finset.prod_nonneg
    intro j _
    exact sq_nonneg _
  have hF (s : ι) (hs : s ∈ T) (j : Fin n) : Integrable (F s j) := by
    have hrange : 0 ≤ α s j ∧ α s j < 3 := by
      rcases hexp s hs j with h | h | h <;> constructor <;> linarith
    obtain ⟨_, _, hscalar⟩ := scalarResolvent_integral_bound (α s j) hrange.1 hrange.2
    exact (hscalar ω).1
  have hP (s : ι) (hs : s ∈ T) : Integrable (P s) :=
    Integrable.fintype_prod (hF s hs)
  have hPbound (s : ι) (hs : s ∈ T) : (∫ η, P s η) ≤ C ^ n * B := by
    change (∫ η : Fin n → ℝ, ∏ j, F s j (η j)) ≤ _
    rw [integral_fin_nat_prod_volume_eq_prod (F s)]
    exact hprod n (α s) (hexp s hs) (hsum s hs) ω
  have hmajor (η : Fin n → ℝ) : g η / W η ≤ D ^ n * ∑ s ∈ T, P s η := by
    calc
      g η / W η ≤ (D ^ n * ∑ s ∈ T, ∏ j, |η j| ^ α s j) / W η :=
        div_le_div_of_nonneg_right (hgraph η) (hW η)
      _ = _ := by
        simp only [P, F, Finset.prod_div_distrib, W, ← Finset.sum_div, mul_div_assoc]
  have hsumInt := (integrable_finsetSum T hP).const_mul (D ^ n)
  have hint : Integrable (fun η ↦ g η / W η) := by
    apply hsumInt.mono' (by
      apply Measurable.aestronglyMeasurable
      dsimp [W, resolventDenominator]
      fun_prop)
    filter_upwards [] with η
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hg0 η) (hW η))]
    exact hmajor η
  refine ⟨hint, (integral_mono hint hsumInt hmajor).trans ?_⟩
  change (∫ η, D ^ n * ∑ s ∈ T, P s η) ≤ _ * B
  rw [integral_const_mul, integral_finsetSum T hP]
  have hcard' : (T.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard
  calc
    _ ≤ D ^ n * ∑ _s ∈ T, C ^ n * B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPbound) (pow_nonneg hD n)
    _ = D ^ n * ((T.card : ℝ) * (C ^ n * B)) := by simp
    _ ≤ D ^ n * ((2 : ℝ) ^ n * (C ^ n * B)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard'
        (mul_nonneg (pow_nonneg hC.le _) hB)) (pow_nonneg hD _)
    _ = _ := by simp only [mul_pow]; ring

end WXZ
