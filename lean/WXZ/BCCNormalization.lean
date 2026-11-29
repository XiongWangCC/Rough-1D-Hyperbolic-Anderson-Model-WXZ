import WXZ.RieszCovariance

/-! The time parameter and leading constant in Balan–Chen–Chen (1.9),
with d = 1 and unit noise intensity in the angular Fourier convention. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace WXZ.BCC

def time (α : ℝ) (pt : ℝ × ℝ) := (pt.1-1)^(1/(4-α)) * pt.2

def rate (α M : ℝ) := (1/2:ℝ)^(α/(2*(3-α))) * ((3-α)/2) *
  (2*sqrt M/(4-α))^((4-α)/(3-α))

/-- The time normalization in (1.9), including the white case α = d = 1. -/
theorem scale_eq {H : ℝ} (hl : -(1/4:ℝ)<H) {pt : ℝ × ℝ} (hp : 2 ≤ pt.1) (ht : 0 ≤ pt.2) :
    time (2-2*H) pt ^ ((4-(2-2*H))/(3-(2-2*H))) = MomentLimits.scale H pt := by
  have hc : 0 < 2*H+2 := by linarith
  unfold time MomentLimits.scale
  rw [show 4-(2-2*H)=2*H+2 by ring,show 3-(2-2*H)=2*H+1 by ring,
    mul_rpow (rpow_nonneg (by linarith : 0 ≤ pt.1-1) _) ht,
    ← rpow_mul (by linarith : 0 ≤ pt.1-1)]
  rw [show 1/(2*H+2)*((2*H+2)/(2*H+1)) = 1/(2*H+1) by
    rw [← mul_div_assoc,one_div,inv_mul_cancel₀ hc.ne']]

/-- Both papers take the same joint limit on p ≥ 2 and t > 0. -/
theorem jointFilter_eq {H : ℝ} (hl : -(1/4:ℝ)<H) :
    comap (time (2-2*H)) atTop ⊓ principal {pt : ℝ × ℝ | 2 ≤ pt.1 ∧ 0 < pt.2} =
      MomentLimits.jointFilter H := by
  let α := 2-2*H
  let q := (4-α)/(3-α)
  have hq : 0<q := div_pos (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  let dom := {pt : ℝ × ℝ | 2 ≤ pt.1 ∧ 0 < pt.2}
  change comap (time α) atTop ⊓ principal dom = comap (MomentLimits.scale H) atTop ⊓ principal dom
  apply le_antisymm
  · refine le_inf ?_ inf_le_right
    apply tendsto_iff_comap.mp
    have h := (tendsto_rpow_atTop hq).comp (tendsto_inf_left (x₂ := principal dom)
      (tendsto_comap : Tendsto (time α) (comap (time α) atTop) atTop))
    apply h.congr'
    filter_upwards [mem_inf_of_right (mem_principal_self dom)] with pt hpt
    exact scale_eq hl hpt.1 hpt.2.le
  · refine le_inf ?_ inf_le_right
    apply tendsto_iff_comap.mp
    have h := (tendsto_rpow_atTop (inv_pos.mpr hq)).comp (tendsto_inf_left (x₂ := principal dom)
      (tendsto_comap : Tendsto (MomentLimits.scale H) (comap (MomentLimits.scale H) atTop) atTop))
    apply h.congr'
    filter_upwards [mem_inf_of_right (mem_principal_self dom)] with pt hpt
    change (MomentLimits.scale H pt)^q⁻¹ = time α pt
    have hp : 2 ≤ pt.1 := hpt.1
    have ht : 0 ≤ pt.2 := hpt.2.le
    have ht' : 0 ≤ time α pt := mul_nonneg (rpow_nonneg (by linarith) _) ht
    rw [← scale_eq hl hp ht]
    change ((time α pt)^q)^q⁻¹ = _
    rw [← rpow_mul ht',mul_inv_cancel₀ hq.ne',rpow_one]

/-- Substituting the physical half-gradient value into (1.9) produces the
WXZ coefficient exactly. The parameters and the base two are kept explicit. -/
theorem rate_eq {H G : ℝ} (hl : -(1/4:ℝ)<H) (hG : 0 < G) :
    rate (2-2*H) ((2:ℝ)^((1-H)/(1+H))*G) = leadingConstant H G := by
  let d := 1+H
  let b := 1+2*H
  let q := (2+2*H)/b
  let a := (1-H)/(1+H)
  have hd : 0<d := by dsimp [d]; linarith
  have hb : 0<b := by dsimp [b]; linarith
  have h2 : (0:ℝ)<2 := by norm_num
  have hc : a/2*q = (2-2*H)/(2*b) := by
    change ((1-H)/d)/2*((2+2*H)/b) = (2-2*H)/(2*b)
    rw [show 2+2*H = 2*d by dsimp [d]; ring]
    field_simp [hd.ne',hb.ne']
  have hs : sqrt ((2:ℝ)^a * G) = (2:ℝ)^(a/2)*sqrt G := by
    rw [sqrt_mul (rpow_nonneg h2.le _),sqrt_eq_rpow,← rpow_mul h2.le]
    congr 2; ring
  unfold rate leadingConstant VariationalConstant.optimizer
  rw [show 3-(2-2*H)=b by dsimp [b]; ring,show 4-(2-2*H)=2+2*H by ring]
  change (1/2:ℝ)^((2-2*H)/(2*b))*(b/2)*(2*sqrt (2^a*G)/(2+2*H))^q =
    b/2*(sqrt G/d)^q
  rw [hs,show 2*((2:ℝ)^(a/2)*sqrt G)/(2+2*H) = (2:ℝ)^(a/2)*(sqrt G/d) by
    rw [show 2+2*H=2*d by dsimp [d]; ring]; field_simp [hd.ne']]
  rw [mul_rpow (rpow_nonneg h2.le _) (div_nonneg (sqrt_nonneg _) hd.le),
    ← rpow_mul h2.le,hc,one_div,inv_rpow h2.le]
  field_simp [(rpow_pos_of_pos h2 ((2-2*H)/(2*b))).ne']

/-- BCC (1.9) and the WXZ joint-limit assertion have identical content for
any given logarithmic moment function, with the physical variational value. -/
theorem limit_iff {H G : ℝ} (hl : -(1/4:ℝ)<H) (hG : 0<G) (L : ℝ → ℝ → ℝ) :
    (Tendsto (fun pt : ℝ × ℝ => L pt.1 pt.2 / time (2-2*H) pt ^ ((4-(2-2*H))/(3-(2-2*H))))
      (comap (time (2-2*H)) atTop ⊓ principal {pt | 2 ≤ pt.1 ∧ 0 < pt.2})
      (𝓝 (rate (2-2*H) ((2:ℝ)^((1-H)/(1+H))*G)))) ↔
    MomentLimits.JointLimit H (leadingConstant H G) L := by
  rw [jointFilter_eq hl,rate_eq hl hG]
  apply tendsto_congr'
  filter_upwards [show ∀ᶠ pt in MomentLimits.jointFilter H, 2 ≤ pt.1 ∧ 0 < pt.2 from
    mem_inf_of_right (mem_principal_self _)] with pt hp
  rw [scale_eq hl hp.1 hp.2.le]

end WXZ.BCC
