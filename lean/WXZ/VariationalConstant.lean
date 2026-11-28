import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalar optimization in WXZ, Lemma `common_C`

After applying covariance duality and optimizing over the Sobolev profile on
each potential sphere, the remaining variable is κ = ‖V‖². This file maximizes
the resulting function of κ, including the coefficient in equation `KH2`.
-/

noncomputable section

namespace WXZ.VariationalConstant

/-- The objective after the supremum over a sphere of fixed positive radius squared. -/
def profile (H G κ : ℝ) : ℝ := Real.sqrt G * κ ^ (1 / (2 + 2 * H)) - κ / 2

/-- The maximizing squared radius in the proof of `common_C`. -/
def optimizer (H G : ℝ) : ℝ :=
  (Real.sqrt G / (1 + H)) ^ ((2 + 2 * H) / (1 + 2 * H))

/-- The exact maximum, in the equivalent form of equation `KH2`. -/
theorem isGreatest_profile {H G : ℝ} (hH : -(1 / 4 : ℝ) < H) (hG : 0 < G) :
    IsGreatest (profile H G '' Set.Ioi 0) (((1 + 2 * H) / 2) * optimizer H G) := by
  let a : ℝ := 1 / (2 + 2 * H)
  let q : ℝ := (2 + 2 * H) / (1 + 2 * H)
  let r : ℝ := Real.sqrt G / (1 + H)
  let k : ℝ := optimizer H G
  have hb : 0 < 1 + H := by linarith
  have hden : 0 < 2 + 2 * H := by linarith
  have hden' : 0 < 1 + 2 * H := by linarith
  have hr : 0 < r := div_pos (Real.sqrt_pos.2 hG) hb
  have hk : 0 < k := Real.rpow_pos_of_pos hr q
  have ha : 0 ≤ a := (div_pos zero_lt_one hden).le
  have ha' : a ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hab : (1 + H) * a = 1 / 2 := by
    dsimp [a]
    field_simp [hden.ne']
  have hq : q * a + 1 = q := by
    dsimp [q, a]
    field_simp [hden.ne', hden'.ne']
    ring
  have hkr : k ^ a * r = k := by
    change (r ^ q) ^ a * r = r ^ q
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add_one hr.ne', hq]
  have hbr : (1 + H) * r = Real.sqrt G := by
    dsimp [r]
    field_simp [hb.ne']
  have hcrit : Real.sqrt G * k ^ a = (1 + H) * k := calc
    Real.sqrt G * k ^ a = (1 + H) * (k ^ a * r) := by rw [← hbr]; ring
    _ = (1 + H) * k := by rw [hkr]
  constructor
  · refine ⟨k, hk, ?_⟩
    change Real.sqrt G * k ^ a - k / 2 = (1 + 2 * H) / 2 * k
    rw [hcrit]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    let z : ℝ := x / k
    have hz : 0 ≤ z := div_nonneg (le_of_lt hx) hk.le
    have hfac : k * z = x := by
      dsimp [z]
      field_simp [hk.ne']
    have tangent : z ^ a ≤ 1 + a * (z - 1) := by
      have h := rpow_one_add_le_one_add_mul_self
        (s := z - 1) (by linarith) ha ha'
      rwa [show 1 + (z - 1) = z by ring] at h
    have hxpow : Real.sqrt G * x ^ a = ((1 + H) * k) * z ^ a := by
      calc
        Real.sqrt G * x ^ a = Real.sqrt G * (k * z) ^ a := by rw [hfac]
        _ = ((1 + H) * k) * z ^ a := by rw [Real.mul_rpow hk.le hz, ← mul_assoc, hcrit]
    change Real.sqrt G * x ^ a - x / 2 ≤ (1 + 2 * H) / 2 * k
    calc
      Real.sqrt G * x ^ a - x / 2 ≤ ((1 + H) * k) * (1 + a * (z - 1)) - (k * z) / 2 := by
        rw [hxpow, hfac]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left tangent (mul_nonneg hb.le hk.le)) _
      _ = (1 + H) * k + ((1 + H) * a) * (k * z - k) - (k * z) / 2 := by ring
      _ = (1 + 2 * H) / 2 * k := by rw [hab]; ring

/-- The upper-bound coefficient in `claim` equals the power of the constant
determined by the lower-bound optimization, as in the calculation after `brown_bd`. -/
theorem sharpCoefficient_base {H G : ℝ} (hH : -(1 / 4 : ℝ) < H) (hG : 0 < G) :
    let K := (1 + 2 * H) / 2 * optimizer H G
    (2 * K / (1 + 2 * H)) ^ (1 + 2 * H) =
      G ^ (1 + H) / (1 + H) ^ (2 + 2 * H) := by
  have hb : 0 < 1 + H := by linarith
  have hd : 0 < 1 + 2 * H := by linarith
  have hcancel : 2 * ((1 + 2 * H) / 2 * optimizer H G) / (1 + 2 * H) = optimizer H G := by
    field_simp [hd.ne']
  dsimp only
  rw [hcancel, optimizer, ← Real.rpow_mul (div_nonneg (Real.sqrt_nonneg G) hb.le),
    div_mul_cancel₀ _ hd.ne', Real.div_rpow (Real.sqrt_nonneg G) hb.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hG.le]
  rw [show (1 / 2 : ℝ) * (2 + 2 * H) = 1 + H by ring]

/-- The two scale identities in `lem_prof` for the dilated potential test. -/
theorem testPotential_scaling {H p t : ℝ} (hH : -(1 / 4 : ℝ) < H) (hp : 2 ≤ p) (ht : 0 < t) :
    let lam := ((p - 1) * t) ^ (1 / (2 * H + 1))
    lam ^ (2 * H + 2) = (p - 1) * (lam * t) ∧
      lam * t = (p - 1) ^ (1 / (2 * H + 1)) * t ^ ((2 * H + 2) / (2 * H + 1)) := by
  let a := 1 / (2 * H + 1)
  let b := (p - 1) * t
  have hden : 0 < 2 * H + 1 := by linarith
  have hp' : 0 < p - 1 := by linarith
  have hb : 0 < b := mul_pos hp' ht
  have eqAdd : a * (2 * H + 2) = a + 1 := by
    dsimp [a]
    field_simp [hden.ne']
    ring
  have eqDiv : a + 1 = (2 * H + 2) / (2 * H + 1) := by
    dsimp [a]
    field_simp [hden.ne']
    ring
  constructor
  · change (b ^ a) ^ (2 * H + 2) = (p - 1) * (b ^ a * t)
    rw [← Real.rpow_mul hb.le, eqAdd, Real.rpow_add_one hb.ne']
    dsimp only [b]
    ring
  · change ((p - 1) * t) ^ a * t = (p - 1) ^ a * t ^ ((2 * H + 2) / (2 * H + 1))
    rw [Real.mul_rpow hp'.le ht.le, mul_assoc, ← Real.rpow_add_one ht.ne', eqDiv]

/-- The numerical optimization used when substituting the sphere identity into `common_C`. -/
theorem supremum_profile {H G : ℝ} (hH : -(1 / 4 : ℝ) < H) (hG : 0 < G) :
    sSup (profile H G '' Set.Ioi 0) =
      (1 + 2 * H) / 2 * (Real.sqrt G / (1 + H)) ^ ((2 + 2 * H) / (1 + 2 * H)) :=
  (isGreatest_profile hH hG).csSup_eq

end WXZ.VariationalConstant
