import WXZ.Manuscript
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The positive L²-preserving dilation of the unit weak-Sobolev profiles in the
variational problem. -/

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff
namespace WXZ
namespace UnitProfile

private theorem volume_dilation {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (fun x : ℝ => a*x) volume (ENNReal.ofReal a⁻¹ • volume) := by
  exact ⟨measurable_const.mul measurable_id, by
    simpa only [abs_of_pos (inv_pos.mpr ha)] using Real.map_volume_mul_left ha.ne'⟩

private theorem dilation_quasi {a : ℝ} (ha : 0 < a) :
    QuasiMeasurePreserving (fun x : ℝ => a*x) volume volume := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  rw [(volume_dilation ha).map_eq]
  exact Measure.smul_absolutelyContinuous

private theorem dilated_memLp {a : ℝ} (ha : 0 < a) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun x => Real.sqrt a * u (a*x)) 2 volume :=
  (((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (volume_dilation ha)).const_mul _

private def dilatedL2 {a : ℝ} (ha : 0 < a) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) := (dilated_memLp ha u).toLp _

private theorem dilatedL2_ae {a : ℝ} (ha : 0 < a) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(dilatedL2 ha u) =ᵐ[volume] fun x => Real.sqrt a * u (a*x) :=
  (dilated_memLp ha u).coeFn_toLp

private theorem norm_sq_eq_integral (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖u‖^2 = ∫ x, (u x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

private theorem dilatedL2_norm {a : ℝ} (ha : 0 < a) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖dilatedL2 ha u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  calc
    _ = ∫ x, a * (u (a*x))^2 := by
      apply integral_congr_ae
      filter_upwards [dilatedL2_ae ha u] with x hx
      rw [hx, mul_pow, Real.sq_sqrt ha.le]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => (u x)^2) a,
        abs_of_pos (inv_pos.mpr ha), smul_eq_mul, mul_inv_cancel_left₀ ha.ne']

private theorem dilated_dg_ae {a : ℝ} (ha : 0 < a) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(a • dilatedL2 ha u) =ᵐ[volume] fun x => a * Real.sqrt a * u (a*x) := by
  filter_upwards [Lp.coeFn_smul a (dilatedL2 ha u), dilatedL2_ae ha u] with x hx h
  simp only [hx, Pi.smul_apply, h, smul_eq_mul, mul_assoc]

private theorem integral_dilated_mul {a : ℝ} (ha : 0 < a) (f h : ℝ → ℝ) :
    (∫ x, f (a*x) * h x) = a⁻¹ * ∫ y, f y * h (a⁻¹*y) := by
  simpa only [inv_mul_cancel_left₀ ha.ne', abs_of_pos (inv_pos.mpr ha), smul_eq_mul] using
    Measure.integral_comp_mul_left (fun y => f y * h (a⁻¹*y)) a

/-- The unitary change of spatial scale in the one-dimensional variational problem. -/
def dilate (g : UnitProfile) {a : ℝ} (ha : 0 < a) : UnitProfile where
  g := dilatedL2 ha g.g
  dg := a • dilatedL2 ha g.dg
  normalized := (dilatedL2_norm ha _).trans g.normalized
  weak_derivative := by
    intro φ hφ hc
    let ψ := fun y : ℝ => φ (a⁻¹*y)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.mul contDiff_id)
    have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne'))
    have hψ' (y : ℝ) : deriv ψ y = deriv φ (a⁻¹*y) * a⁻¹ := by
      have hlin : HasDerivAt (fun z : ℝ => a⁻¹*z) a⁻¹ y := by
        simpa using (hasDerivAt_id y).const_mul a⁻¹
      exact ((hφ.differentiable (by simp) (a⁻¹*y)).hasDerivAt.comp y hlin).deriv
    have hweak := g.weak_derivative ψ hψ hψc
    have htest : (fun y => g.g y * deriv ψ y) =
        fun y => a⁻¹ * (g.g y * deriv φ (a⁻¹*y)) := by funext y; rw [hψ']; ring
    rw [htest, integral_const_mul] at hweak
    change a⁻¹ * (∫ y, g.g y * deriv φ (a⁻¹*y)) = -(∫ y, g.dg y * φ (a⁻¹*y)) at hweak
    have hleft : (∫ x, dilatedL2 ha g.g x * deriv φ x) =
        Real.sqrt a * ∫ x, g.g (a*x) * deriv φ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [dilatedL2_ae ha g.g] with x hx
      simp only [hx, mul_assoc]
    have hright : (∫ x, (a • dilatedL2 ha g.dg : Lp ℝ 2 volume) x * φ x) =
        (a * Real.sqrt a) * ∫ x, g.dg (a*x) * φ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [dilated_dg_ae ha g.dg] with x hx
      simp only [hx, mul_assoc]
    rw [hleft, hright, integral_dilated_mul ha, integral_dilated_mul ha, hweak]
    field_simp

theorem dilate_g_ae (g : UnitProfile) {a : ℝ} (ha : 0 < a) :
    ⇑(g.dilate ha).g =ᵐ[volume] fun x => Real.sqrt a * g.g (a*x) := dilatedL2_ae ha _

theorem dilate_dg_ae (g : UnitProfile) {a : ℝ} (ha : 0 < a) :
    ⇑(g.dilate ha).dg =ᵐ[volume] fun x => a * Real.sqrt a * g.dg (a*x) := dilated_dg_ae ha _

theorem dilate_dg_norm (g : UnitProfile) {a : ℝ} (ha : 0 < a) : ‖(g.dilate ha).dg‖ = a * ‖g.dg‖ := by
  change ‖a • dilatedL2 ha g.dg‖ = _
  rw [norm_smul, Real.norm_of_nonneg ha.le, dilatedL2_norm]

theorem dilate_dg_norm_sq (g : UnitProfile) {a : ℝ} (ha : 0 < a) :
    ‖(g.dilate ha).dg‖^2 = a^2 * ‖g.dg‖^2 := by rw [dilate_dg_norm, mul_pow]

private theorem eq_of_components {g k : UnitProfile} (hg : g.g = k.g) (hd : g.dg = k.dg) : g = k := by
  cases g
  cases k
  congr

/-- Changing back to the reciprocal spatial scale restores both equivalence classes. -/
theorem dilate_inv (g : UnitProfile) {a : ℝ} (ha : 0 < a) :
    (g.dilate ha).dilate (inv_pos.mpr ha) = g := by
  have hi := inv_pos.mpr ha
  have hs := (Real.sqrt_pos.mpr ha).ne'
  apply eq_of_components
  · apply Lp.ext
    filter_upwards [(g.dilate ha).dilate_g_ae hi, (dilation_quasi hi).ae (g.dilate_g_ae ha)]
      with x hx h
    rw [hx, h, mul_inv_cancel_left₀ ha.ne', Real.sqrt_inv, inv_mul_cancel_left₀ hs]
  · apply Lp.ext
    filter_upwards [(g.dilate ha).dilate_dg_ae hi, (dilation_quasi hi).ae (g.dilate_dg_ae ha)]
      with x hx h
    rw [hx, h, mul_inv_cancel_left₀ ha.ne', Real.sqrt_inv]
    field_simp

/-- The admissible set in the variational supremum is invariant under every positive dilation. -/
theorem dilate_surjective {a : ℝ} (ha : 0 < a) :
    Function.Surjective (fun g : UnitProfile => g.dilate ha) := by
  intro g
  refine ⟨g.dilate (inv_pos.mpr ha), ?_⟩
  simpa only [inv_inv] using g.dilate_inv (inv_pos.mpr ha)

end UnitProfile
end WXZ
