import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # From joint moment asymptotics to the large-time and high-order limits

At a fixed spatial point, `logMoment p t` stands for the log of the solution's
real-order Lᵖ norm. WXZ's Theorem `thm_mom` supplies the joint-limit hypothesis
and identifies `K`. This file also derives the joint limit from the uniform
two-sided bounds of `prop_mom`, and gives both consequences in `cor_mom`.
-/

noncomputable section

open Filter
open scoped Topology

namespace WXZ.MomentLimits

/-- The time and moment-order scale of equation `tpHK`, with the pair ordered as (p,t). -/
def scale (H : ℝ) (pt : ℝ × ℝ) : ℝ :=
  (pt.1 - 1) ^ (1 / (2 * H + 1)) * pt.2 ^ ((2 * H + 2) / (2 * H + 1))

/-- The paper requires the scale to diverge while p ≥ 2 and t > 0. -/
def jointFilter (H : ℝ) : Filter (ℝ × ℝ) :=
  comap (scale H) atTop ⊓ Filter.principal {pt | 2 ≤ pt.1 ∧ 0 < pt.2}

def JointLimit (H K : ℝ) (logMoment : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (fun pt : ℝ × ℝ => logMoment pt.1 pt.2 / scale H pt) (jointFilter H) (𝓝 K)

/-- Proposition `prop_mom` yields the joint logarithmic limit of `thm_mom`
at a fixed spatial point. The upper constant may depend on ε and H, uniformly
in p and t. The paper writes the lower bound with a factor of one half. -/
theorem jointLimit_of_exp_bounds {H K : ℝ} {momentNorm : ℝ → ℝ → ℝ}
    (bounds : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ p t : ℝ, 2 ≤ p → 0 ≤ t →
      Real.exp (K * scale H (p, t)) / 2 ≤ momentNorm p t ∧
      momentNorm p t ≤ C * Real.exp ((K + ε) * scale H (p, t))) :
    JointLimit H K (fun p t => Real.log (momentNorm p t)) := by
  have grow : Tendsto (scale H) (jointFilter H) atTop := tendsto_inf_left tendsto_comap
  have domain : ∀ᶠ pt in jointFilter H, 2 ≤ pt.1 ∧ 0 < pt.2 :=
    mem_inf_of_right (mem_principal_self _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, _, hb⟩ := bounds 1 zero_lt_one
    have gap : 0 < K - a := sub_pos.mpr ha
    filter_upwards [domain, grow.eventually_gt_atTop 0,
      grow.eventually_gt_atTop (Real.log 2 / (K - a))] with pt hd hs hlarge
    have lower := (hb pt.1 pt.2 hd.1 hd.2.le).1
    have logLower := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)) lower
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at logLower
    have gapBound := (div_lt_iff₀ gap).mp hlarge
    apply (lt_div_iff₀ hs).mpr
    linarith
  · intro b hb
    let ε := (b - K) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have gap : 0 < b - (K + ε) := by dsimp [ε]; linarith
    obtain ⟨C, hC, hbounds⟩ := bounds ε hε
    filter_upwards [domain, grow.eventually_gt_atTop 0,
      grow.eventually_gt_atTop (Real.log C / (b - (K + ε)))] with pt hd hs hlarge
    obtain ⟨lower, upper⟩ := hbounds pt.1 pt.2 hd.1 hd.2.le
    have normPos := lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)) lower
    have logUpper := Real.log_le_log normPos upper
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    rw [Real.log_mul hCpos.ne' (Real.exp_ne_zero _), Real.log_exp] at logUpper
    have gapBound := (div_lt_iff₀ gap).mp hlarge
    apply (div_lt_iff₀ hs).mpr
    linarith

/-- Corollary `cor_mom`, part 1. The order p is any fixed real number at least 2. -/
theorem fixedOrder {H K : ℝ} {logMoment : ℝ → ℝ → ℝ} (hH : -(1 / 4 : ℝ) < H)
    (joint : JointLimit H K logMoment) {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun t : ℝ => logMoment p t / t ^ ((2 * H + 2) / (2 * H + 1)))
      atTop (𝓝 (K * (p - 1) ^ (1 / (2 * H + 1)))) := by
  have hs : 0 < (p - 1) ^ (1 / (2 * H + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hb : 0 < (2 * H + 2) / (2 * H + 1) := div_pos (by linarith) (by linarith)
  have path : Tendsto (fun t : ℝ => (p, t)) atTop (jointFilter H) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · exact (tendsto_rpow_atTop hb).const_mul_atTop hs
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using ⟨hp, ht⟩
  have h := (Filter.Tendsto.comp joint path).mul_const ((p - 1) ^ (1 / (2 * H + 1)))
  apply h.congr
  intro t
  change logMoment p t / (_ * _) * _ = _
  rw [div_mul_eq_div_div_swap, div_mul_cancel₀ _ hs.ne']

/-- Corollary `cor_mom`, part 2. The fixed time must be strictly positive. -/
theorem fixedTime {H K : ℝ} {logMoment : ℝ → ℝ → ℝ} (hH : -(1 / 4 : ℝ) < H)
    (joint : JointLimit H K logMoment) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun p : ℝ => logMoment p t / (p - 1) ^ (1 / (2 * H + 1)))
      atTop (𝓝 (K * t ^ ((2 * H + 2) / (2 * H + 1)))) := by
  have hs : 0 < t ^ ((2 * H + 2) / (2 * H + 1)) := Real.rpow_pos_of_pos ht _
  have ha : 0 < 1 / (2 * H + 1) := div_pos zero_lt_one (by linarith)
  have shift : Tendsto (fun p : ℝ => p - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have path : Tendsto (fun p : ℝ => (p, t)) atTop (jointFilter H) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · exact ((tendsto_rpow_atTop ha).comp shift).atTop_mul_const hs
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp using ⟨hp, ht⟩
  have h := (Filter.Tendsto.comp joint path).mul_const (t ^ ((2 * H + 2) / (2 * H + 1)))
  apply h.congr
  intro p
  change logMoment p t / (_ * _) * _ = _
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ hs.ne']

end WXZ.MomentLimits
