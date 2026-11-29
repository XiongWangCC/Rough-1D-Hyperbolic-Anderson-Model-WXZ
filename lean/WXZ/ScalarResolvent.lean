import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar resolvent estimate in the proof of Lemma 4.1 of WXZ. -/

noncomputable section

open MeasureTheory

namespace WXZ

/-- The two real factors locate the resonances at the frequencies ±ω. -/
theorem scalarResolvent_factorization (η ω : ℝ) :
    ‖(1 - Complex.I * (ω : ℂ)) ^ 2 + (η : ℂ) ^ 2‖ ^ 2 =
      (1 + (η - ω) ^ 2) * (1 + (η + ω) ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- The farther resonance supplies the frequency scale; the nearer resonance
supplies an integrable translated majorant. -/
private theorem scalarResolvent_near (η ω α : ℝ) (hα : 0 ≤ α) (hsign : 0 ≤ η * ω) :
    |η| ^ α / ((1 + (η - ω) ^ 2) * (1 + (η + ω) ^ 2)) ≤
      (8 : ℝ) ^ max ((α - 2) / 2) 0 * (1 + ω ^ 2) ^ ((α - 2) / 2) *
        (1 + (η - ω) ^ 2) ^ (max ((α - 2) / 2) 0 - 1) := by
  let s := (α - 2) / 2
  let P := 1 + (η + ω) ^ 2
  let D := 1 + (η - ω) ^ 2
  let O := 1 + ω ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hO : 0 < O := by dsimp [O]; positivity
  have hOP : O ≤ P := by dsimp [O, P]; nlinarith [sq_nonneg η]
  have h8 : P ≤ 8 * O * D := by
    dsimp [P, D, O]
    nlinarith [sq_nonneg (η - 3 * ω), sq_nonneg (η - ω),
      mul_nonneg (sq_nonneg ω) (sq_nonneg (η - ω))]
  have hnum : |η| ^ α ≤ P ^ (α / 2) := by
    have hsq : |η| ^ (2 : ℝ) ≤ P := by
      rw [Real.rpow_two, sq_abs]
      dsimp [P]
      nlinarith [sq_nonneg ω]
    calc
      |η| ^ α = (|η| ^ (2 : ℝ)) ^ (α / 2) := by
        rw [← Real.rpow_mul (abs_nonneg _)]
        ring_nf
      _ ≤ P ^ (α / 2) := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hsq (by linarith)
  have hpows : P ^ s ≤ (8 : ℝ) ^ max s 0 * O ^ s * D ^ max s 0 := by
    rcases le_total s 0 with hs | hs
    · simpa [max_eq_right hs] using Real.rpow_le_rpow_of_nonpos hO hOP hs
    · rw [max_eq_left hs]
      simpa [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8 * O) hD.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hO.le] using
        Real.rpow_le_rpow hP.le h8 hs
  change |η| ^ α / (D * P) ≤ (8 : ℝ) ^ max s 0 * O ^ s * D ^ (max s 0 - 1)
  have hs : s = α / 2 - 1 := by dsimp [s]; ring
  calc
    |η| ^ α / (D * P) ≤ P ^ (α / 2) / (D * P) :=
      div_le_div_of_nonneg_right hnum (mul_nonneg hD.le hP.le)
    _ = P ^ s / D := by
      rw [hs, Real.rpow_sub_one hP.ne']
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ ((8 : ℝ) ^ max s 0 * O ^ s * D ^ max s 0) / D :=
      div_le_div_of_nonneg_right hpows hD.le
    _ = _ := by rw [Real.rpow_sub_one hD.ne']; ring

/-- A positive, ω-independent constant controls the integral in
`scalar_resolvent_bd`. Integrability is part of the conclusion. -/
theorem scalarResolvent_integral_bound (α : ℝ) (hα : 0 ≤ α) (hα3 : α < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : ℝ,
      Integrable (fun η : ℝ ↦ |η| ^ α / ‖(1 - Complex.I * (ω : ℂ)) ^ 2 + (η : ℂ) ^ 2‖ ^ 2) ∧
      (∫ η : ℝ, |η| ^ α / ‖(1 - Complex.I * (ω : ℂ)) ^ 2 + (η : ℂ) ^ 2‖ ^ 2) ≤
        C * (1 + ω ^ 2) ^ ((α - 2) / 2) := by
  let s := (α - 2) / 2
  let v := max s 0
  let K := fun x : ℝ ↦ (1 + x ^ 2) ^ (v - 1)
  have hv : v < 1 / 2 := by
    dsimp [v, s]
    exact max_lt (by linarith) (by norm_num)
  have hK : Integrable K := by
    have hh := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ))
      (r := 2 * (1 - v)) (by simp; linarith)
    have he : -(2 * (1 - v)) / 2 = v - 1 := by ring
    simpa only [K, Real.norm_eq_abs, sq_abs, he] using hh
  have hK0 (x : ℝ) : 0 ≤ K x := Real.rpow_nonneg (by positivity) _
  have hI0 : 0 ≤ ∫ x, K x := integral_nonneg hK0
  refine ⟨(8 : ℝ) ^ v * (2 * (∫ x, K x) + 1), by positivity, ?_⟩
  intro ω
  let A := (8 : ℝ) ^ v * (1 + ω ^ 2) ^ s
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let f := fun η : ℝ ↦ |η| ^ α / ‖(1 - Complex.I * (ω : ℂ)) ^ 2 + (η : ℂ) ^ 2‖ ^ 2
  have hmajor (η : ℝ) : f η ≤ A * (K (η - ω) + K (η + ω)) := by
    dsimp only [f]
    rw [scalarResolvent_factorization]
    by_cases hsign : 0 ≤ η * ω
    · exact (scalarResolvent_near η ω α hα hsign).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hK0 _)) hA)
    · have hn := scalarResolvent_near η (-ω) α hα (by linarith)
      simp only [sub_neg_eq_add, ← sub_eq_add_neg, neg_sq] at hn
      rw [mul_comm (1 + (η - ω) ^ 2)]
      exact hn.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hK0 _)) hA)
  have hkM : Integrable (fun η ↦ K (η - ω)) := by
    simpa [sub_eq_add_neg] using hK.comp_add_right (-ω)
  have hkP := hK.comp_add_right ω
  have hKM := (hkM.add hkP).const_mul A
  have hf : Integrable f := by
    apply hKM.mono' (by apply Measurable.aestronglyMeasurable; dsimp [f]; fun_prop)
    filter_upwards [] with η
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
    exact hmajor η
  refine ⟨hf, (integral_mono hf hKM hmajor).trans ?_⟩
  change (∫ η : ℝ, A * (K (η - ω) + K (η + ω))) ≤ _
  rw [integral_const_mul, integral_add hkM hkP, integral_sub_right_eq_self,
    integral_add_right_eq_self]
  change ((8 : ℝ) ^ v * (1 + ω ^ 2) ^ s) * _ ≤ _
  have h : 0 ≤ (8 : ℝ) ^ v * (1 + ω ^ 2) ^ s := hA
  dsimp only [s] at *
  linarith only [h]


/-- The one-dimensional integral `scalar_resolvent_bd` at spatial exponent α. -/
def scalarResolventIntegral (α ω : ℝ) : ℝ :=
  ∫ η : ℝ, |η| ^ α / ‖(1 - Complex.I * (ω : ℂ)) ^ 2 + (η : ℂ) ^ 2‖ ^ 2

/-- Product estimate after expanding the spatial weights in Lemma 4.1.
The three exponent choices and their sum are precisely the conditions in
`def_A-n`. The constant is selected before the order n and frequency ω. -/
theorem scalarResolvent_product_bound (H : ℝ) (hlo : -(1 / 4 : ℝ) < H)
    (hhi : H < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (α : Fin n → ℝ),
      (∀ j, α j = 0 ∨ α j = 1 - 2 * H ∨ α j = 2 * (1 - 2 * H)) →
      (∑ j, α j) = n * (1 - 2 * H) → ∀ ω : ℝ,
      (∏ j, scalarResolventIntegral (α j) ω) ≤
        C ^ n * (1 + ω ^ 2) ^ (-(1 + 2 * H) * n / 2) := by
  obtain ⟨C₀, hc₀, h₀⟩ := scalarResolvent_integral_bound 0 (by norm_num) (by norm_num)
  obtain ⟨C₁, _, h₁⟩ := scalarResolvent_integral_bound (1 - 2 * H) (by linarith) (by linarith)
  obtain ⟨C₂, _, h₂⟩ := scalarResolvent_integral_bound (2 * (1 - 2 * H)) (by linarith) (by linarith)
  let C := max C₀ (max C₁ C₂)
  have hc₀' : C₀ ≤ C := le_max_left _ _
  have hc₁' : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂' : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hc₀.trans_le hc₀', ?_⟩
  intro n α hexp hsum ω
  let B := 1 + ω ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have bound (j : Fin n) : scalarResolventIntegral (α j) ω ≤ C * B ^ ((α j - 2) / 2) := by
    rcases hexp j with h | h | h <;> rw [h]
    · exact (h₀ ω).2.trans (mul_le_mul_of_nonneg_right hc₀' (Real.rpow_nonneg hB.le _))
    · exact (h₁ ω).2.trans (mul_le_mul_of_nonneg_right hc₁' (Real.rpow_nonneg hB.le _))
    · exact (h₂ ω).2.trans (mul_le_mul_of_nonneg_right hc₂' (Real.rpow_nonneg hB.le _))
  have power : (∑ j, (α j - 2) / 2) = -(1 + 2 * H) * n / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc
    (∏ j, scalarResolventIntegral (α j) ω) ≤ ∏ j, C * B ^ ((α j - 2) / 2) := by
      apply Finset.prod_le_prod₀ _ fun j _ ↦ bound j
      intro j _
      apply integral_nonneg
      intro η
      positivity
    _ = C ^ n * B ^ (-(1 + 2 * H) * n / 2) := by
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hB, power]
      simp

end WXZ
