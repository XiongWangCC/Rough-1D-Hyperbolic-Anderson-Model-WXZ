import WXZ.VariationalConstant
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! WXZ, proof of `claim`, following `prop_exp`. Exponential integrability of the
square root gives a factorial-squared envelope for every absolute moment. The
random variable is arbitrary so the Brownian occupation estimate can be supplied
separately. -/

noncomputable section

open MeasureTheory

namespace WXZ

private theorem double_factorial_bound (n : ℕ) :
    ((2 * n).factorial : ℝ) ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by
  have h : (2 * n).factorial ≤ 4 ^ n * n.factorial ^ 2 := calc
    (2 * n).factorial = (2 * n).choose n * n.factorial ^ 2 := by
      simpa [two_mul, pow_two, Nat.mul_assoc] using
        (Nat.add_choose_mul_factorial_mul_factorial n n).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.choose_le_succ (2 * n) n).trans (Nat.choose_middle_le_pow n))
  exact_mod_cast h

/-- The order-`2n` term of the exponential bounds the order-`n` moment integrand. -/
theorem abs_pow_le_sqrt_exp (y lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    |y| ^ n ≤ ((4 / lam ^ 2) ^ n * (n.factorial : ℝ) ^ 2) *
      Real.exp (lam * Real.sqrt |y|) := by
  have hfac : (0 : ℝ) < (2 * n).factorial := by positivity
  have hterm := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (lam * Real.sqrt |y|) (mul_nonneg hlam.le (Real.sqrt_nonneg _)) (2 * n))
  rw [pow_mul, mul_pow, Real.sq_sqrt (abs_nonneg y), mul_pow] at hterm
  have hd : 0 < (lam ^ 2) ^ n := by positivity
  calc
    |y| ^ n = ((lam ^ 2) ^ n * |y| ^ n) / (lam ^ 2) ^ n := by field_simp
    _ ≤ (Real.exp (lam * Real.sqrt |y|) * ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)) /
        (lam ^ 2) ^ n := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact hterm.trans (mul_le_mul_of_nonneg_left (double_factorial_bound n) (Real.exp_pos _).le)
    _ = _ := by rw [div_pow]; ring

/-- Integrability and the explicit bound hold on the given measure space. -/
theorem absoluteMoment_bound_of_sqrt_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun ω => Real.exp (lam * Real.sqrt |Y ω|)) μ) (n : ℕ) :
    Integrable (fun ω => |Y ω| ^ n) μ ∧
    (∫ ω, |Y ω| ^ n ∂μ) ≤ ((4 / lam ^ 2) ^ n * (n.factorial : ℝ) ^ 2) *
      ∫ ω, Real.exp (lam * Real.sqrt |Y ω|) ∂μ := by
  let C : ℝ := (4 / lam ^ 2) ^ n * (n.factorial : ℝ) ^ 2
  have hmajor := hexp.const_mul C
  have hp (ω : Ω) : |Y ω| ^ n ≤ C * Real.exp (lam * Real.sqrt |Y ω|) :=
    abs_pow_le_sqrt_exp _ _ hlam n
  have hint : Integrable (fun ω => |Y ω| ^ n) μ :=
    hmajor.mono_nonneg ((continuous_abs.measurable.comp hY).pow_const n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => pow_nonneg (abs_nonneg (Y ω)) n)
      (Filter.Eventually.of_forall hp)
  refine ⟨hint, ?_⟩
  simpa only [integral_const_mul, C] using integral_mono hint hmajor hp

/-- Every rate strictly above `4 / lamstar²` bounds the normalized moments uniformly in
`n`, given WXZ's exponential integrability for each subcritical parameter. -/
theorem absoluteMoment_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {lamstar : ℝ} (hstar : 0 < lamstar)
    (hexp : ∀ lam : ℝ, 0 < lam → lam < lamstar →
      Integrable (fun ω => Real.exp (lam * Real.sqrt |Y ω|)) μ)
    {b : ℝ} (hb : 4 / lamstar ^ 2 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (∫ ω, |Y ω| ^ n ∂μ) ≤
      C * b ^ n * (n.factorial : ℝ) ^ 2 := by
  have hsquare : (0 : ℝ) < lamstar ^ 2 := sq_pos_of_pos hstar
  have hbpos : 0 < b := lt_trans (by positivity : 0 < 4 / lamstar ^ 2) hb
  have hs := Real.sqrt_pos.2 hbpos
  let lam := 2 / Real.sqrt b
  have hlam : 0 < lam := div_pos (by norm_num) hs
  have hlams : lam < lamstar := by
    apply (div_lt_iff₀ hs).2
    apply (sq_lt_sq₀ (by norm_num) (mul_nonneg hstar.le hs.le)).mp
    rw [mul_pow, Real.sq_sqrt hbpos.le]
    nlinarith [(div_lt_iff₀ hsquare).mp hb]
  have hrate : 4 / lam ^ 2 = b := by
    dsimp [lam]
    rw [div_pow, Real.sq_sqrt hbpos.le]
    field_simp
    ring
  let E := ∫ ω, Real.exp (lam * Real.sqrt |Y ω|) ∂μ
  refine ⟨max E 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
  have hn := (absoluteMoment_bound_of_sqrt_exp hY hlam (hexp lam hlam hlams) n).2
  rw [hrate] at hn
  calc
    _ ≤ (b ^ n * (n.factorial : ℝ) ^ 2) * E := hn
    _ ≤ (b ^ n * (n.factorial : ℝ) ^ 2) * max E 1 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    _ = _ := by ring

/-- The coefficient step in WXZ's `claim`. Here `f n` is the factorial-normalized
squared kernel norm, `D` is the base in `brown_bd`, and the last hypothesis is
the absolute-moment upper bound furnished by that lemma. The loss `n²` is absorbed
into an arbitrarily small increase of the exponential rate. -/
theorem kernel_envelope_of_brownian_moments {Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {lamstar : ℝ} (hstar : 0 < lamstar)
    (hexp : ∀ lam : ℝ, 0 < lam → lam < lamstar →
      Integrable (fun ω => Real.exp (lam * Real.sqrt |Y ω|)) μ)
    {D A : ℝ} (hD : 0 < D) (hA : 0 < A) {f : ℕ → ℝ}
    (hcoef : ∀ n : ℕ, 0 < n → f n ≤ A * (n : ℝ)^m * D ^ n *
      ((∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ) ^ 2))
    {r : ℝ} (hr : (4 / lamstar ^ 2) * D < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, f n ≤ K * r ^ n := by
  have hbase : 0 < 4 / lamstar ^ 2 := by positivity
  have hrpos := (mul_pos hbase hD).trans hr
  obtain ⟨b, hb, hbr⟩ := exists_between ((lt_div_iff₀ hD).2 hr)
  have hbpos := hbase.trans hb
  obtain ⟨C, hC, hmoment⟩ := absoluteMoment_envelope hY hstar hexp hb
  let q := b * D / r
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hbpos.le hD.le) hrpos.le
  have hq1 : q < 1 := by
    apply (div_lt_iff₀ hrpos).2
    simpa using (lt_div_iff₀ hD).mp hbr
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one m hq hq1).bddAbove_range
  let K := max (f 0) (A * C * max M 1)
  refine ⟨K, lt_of_lt_of_le (mul_pos (mul_pos hA hC)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) (le_max_right _ _), fun n => ?_⟩
  by_cases hzero : n = 0
  · subst n
    simp [K]
  have hn : 0 < n := Nat.pos_of_ne_zero hzero
  have hfac : 0 < (n.factorial : ℝ) ^ 2 := by positivity
  have hnMom := (div_le_iff₀ hfac).2 (hmoment n)
  have hg : (n : ℝ)^m * q ^ n ≤ max M 1 :=
    (hM (Set.mem_range_self n)).trans (le_max_left _ _)
  have hscale : q * r = b * D := div_mul_cancel₀ _ hrpos.ne'
  calc
    f n ≤ A * (n : ℝ)^m * D ^ n * (C * b ^ n) :=
      (hcoef n hn).trans (mul_le_mul_of_nonneg_left hnMom (by positivity))
    _ = (A * C) * ((n : ℝ)^m * q ^ n) * r ^ n := by
      calc
        _ = A * C * (n : ℝ)^m * (b * D) ^ n := by rw [mul_pow]; ring
        _ = _ := by rw [← hscale, mul_pow]; ring
    _ ≤ (A * C * max M 1) * r ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg (mul_pos hA hC).le) (pow_pos hrpos n).le
    _ ≤ K * r ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hrpos n).le

/-- Substitution of the Brownian threshold `ieq_exp` and the factor in `brown_bd`
in the rate of the preceding theorem. -/
theorem brownian_rate_identity {H G : ℝ} (hH : -1 < H) (hG : 0 < G) :
    4 / (((2 / G) ^ ((1 + H) / 2) : ℝ) ^ 2) *
        ((2 : ℝ) ^ (H - 1) / (1 + H) ^ (2 + 2 * H)) =
      G ^ (1 + H) / (1 + H) ^ (2 + 2 * H) := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have hb : 0 < 1 + H := by linarith
  have hl : (((2 / G) ^ ((1 + H) / 2) : ℝ) ^ 2) =
      (2 : ℝ) ^ (1 + H) / G ^ (1 + H) := by
    rw [← Real.rpow_mul_natCast (div_nonneg ht.le hG.le)]
    push_cast
    rw [show (1 + H) / 2 * 2 = 1 + H by ring, Real.div_rpow ht.le hG.le]
  have hfour : 4 * (2 : ℝ) ^ (H - 1) = (2 : ℝ) ^ (1 + H) := by
    calc
      _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (H - 1) := by norm_num
      _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring
  rw [hl]
  calc
    _ = (4 * (2 : ℝ) ^ (H - 1) / (2 : ℝ) ^ (1 + H)) *
        (G ^ (1 + H) / (1 + H) ^ (2 + 2 * H)) := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hG (1 + H)),
            ne_of_gt (Real.rpow_pos_of_pos ht (1 + H)),
            ne_of_gt (Real.rpow_pos_of_pos hb (2 + 2 * H))]
    _ = _ := by rw [hfour, div_self (ne_of_gt (Real.rpow_pos_of_pos ht _)), one_mul]

/-- Keep the exponential parameter free when converting signed Brownian
moments into an envelope for the squared physical kernels. -/
theorem coefficient_envelope_of_brownian_comparison {Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {H D A lamStar : ℝ}
    (hs : 0 < lamStar)
    (hexp : ∀ lam : ℝ, 0 < lam → lam < lamStar →
      Integrable (fun ω => Real.exp (lam * Real.sqrt |Y ω|)) μ)
    (hD : 0 < D) (hA : 0 < A) {raw : ℕ → ℝ}
    (hbrown : ∀ n : ℕ, 0 < n → raw n ≤
      A * (n : ℝ)^m / (n.factorial : ℝ)^(2*H+4) * D^n * ∫ ω, (Y ω)^n ∂μ)
    {r : ℝ} (hrate : (4 / lamStar^2) * D < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, raw n ≤ C / (n.factorial : ℝ)^(2*H+2) * r^n := by
  let f (n : ℕ) := raw n * (n.factorial : ℝ) ^ (2 * H + 2)
  have hcoef (n : ℕ) (hn : 0 < n) : f n ≤ A * (n : ℝ)^m * D ^ n *
      ((∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ) ^ 2) := by
    have hhalf : 0 < lamStar / 2 := by positivity
    have habs := (absoluteMoment_bound_of_sqrt_exp hY hhalf
      (hexp _ hhalf (by change lamStar / 2 < lamStar; linarith)) n).1
    have hsigned : Integrable (fun ω => (Y ω) ^ n) μ :=
      habs.mono' (hY.pow_const n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by simp [Real.norm_eq_abs])
    have hcmp := integral_mono hsigned habs fun ω => by
      simpa only [← abs_pow] using le_abs_self (Y ω ^ n)
    have hfac : 0 < (n.factorial : ℝ) := by positivity
    have hn' : raw n ≤ A * (n : ℝ)^m / (n.factorial : ℝ) ^ (2 * H + 4) *
        D ^ n * ∫ ω, |Y ω| ^ n ∂μ :=
      (hbrown n hn).trans (mul_le_mul_of_nonneg_left hcmp (by positivity))
    have hsplit : (n.factorial : ℝ) ^ (2 * H + 4) =
        (n.factorial : ℝ) ^ (2 * H + 2) * (n.factorial : ℝ) ^ 2 := by
      rw [show 2 * H + 4 = (2 * H + 2) + (2 : ℝ) by ring,
        Real.rpow_add hfac, Real.rpow_two]
    rw [hsplit] at hn'
    calc
      f n ≤ _ := mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hfac.le (2 * H + 2))
      _ = _ := by field_simp [hfac.ne', (Real.rpow_pos_of_pos hfac (2 * H + 2)).ne']
  obtain ⟨C, hC, hnorm⟩ := kernel_envelope_of_brownian_moments hY hs hexp hD hA hcoef hrate
  refine ⟨C, hC, fun n => ?_⟩
  have hfac : 0 < (n.factorial : ℝ) ^ (2 * H + 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hfac).2 (hnorm n)

/-- WXZ `claim` deduced from `prop_exp` and the signed-moment comparison
`brown_bd`. `raw n` represents the squared time-one symmetrized kernel norm.
The construction of that kernel and its comparison with the actual Brownian
occupation variable are separate hypotheses. -/
theorem coefficient_bound_of_brownian_comparison {Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {H G : ℝ}
    (hH : -(1 / 4 : ℝ) < H) (hG : 0 < G)
    (hexp : ∀ lam : ℝ, 0 < lam → lam < (2 / G) ^ ((1 + H) / 2) →
      Integrable (fun ω => Real.exp (lam * Real.sqrt |Y ω|)) μ)
    {A : ℝ} (hA : 0 < A) {raw : ℕ → ℝ}
    (hbrown : ∀ n : ℕ, 0 < n → raw n ≤
      A * (n : ℝ)^m / (n.factorial : ℝ) ^ (2 * H + 4) *
      ((2 : ℝ) ^ (H - 1) / (1 + H) ^ (2 + 2 * H)) ^ n * ∫ ω, (Y ω) ^ n ∂μ)
    {δ : ℝ} (hδ : 0 < δ) :
    let K := (1 + 2 * H) / 2 * VariationalConstant.optimizer H G
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, raw n ≤ C / (n.factorial : ℝ) ^ (2 * H + 2) *
      (2 * K / (1 + 2 * H) + δ) ^ ((1 + 2 * H) * (n : ℝ)) := by
  let K := (1 + 2 * H) / 2 * VariationalConstant.optimizer H G
  let lamStar : ℝ := (2 / G) ^ ((1 + H) / 2)
  let D : ℝ := (2 : ℝ) ^ (H - 1) / (1 + H) ^ (2 + 2 * H)
  have hb : 0 < 1 + H := by linarith
  have hd : 0 < 1 + 2 * H := by linarith
  have hs : 0 < lamStar := Real.rpow_pos_of_pos (div_pos (by norm_num) hG) _
  have hD : 0 < D := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hb _)
  have hK : 0 < K := by
    dsimp [K, VariationalConstant.optimizer]
    exact mul_pos (div_pos hd (by norm_num))
      (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.2 hG) hb) _)
  have hk := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hK) hd
  have hrate : (4 / lamStar ^ 2) * D < (2 * K / (1 + 2 * H) + δ) ^ (1 + 2 * H) := by
    rw [show 4 / lamStar ^ 2 * D = G ^ (1 + H) / (1 + H) ^ (2 + 2 * H) from
      brownian_rate_identity (by linarith) hG]
    rw [← VariationalConstant.sharpCoefficient_base hH hG]
    exact Real.rpow_lt_rpow hk.le (lt_add_of_pos_right _ hδ) hd
  obtain ⟨C,hC,hbound⟩ := coefficient_envelope_of_brownian_comparison hY hs hexp hD hA hbrown hrate
  refine ⟨C,hC,fun n => ?_⟩
  change raw n ≤ C / _ * (2*K/(1+2*H)+δ)^((1+2*H)*(n:ℝ))
  rw [Real.rpow_mul_natCast (add_pos hk hδ).le]
  exact hbound n

end WXZ
