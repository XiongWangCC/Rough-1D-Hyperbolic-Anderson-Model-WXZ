import WXZ.PotentialSphereData
import WXZ.SquaredProfilePairing
import WXZ.VariationalWitness

/-! Dense Schwartz potentials realize the support function of each dual sphere. -/

noncomputable section

open MeasureTheory Set

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

private theorem dense_schwartz_potential_reps {H : ℝ} (hH : H < cap) :
    Dense {v : dualSpectralSpace H | ∃ V, SchwartzPotentialRep V v} := by
  apply Subtype.dense_iff.mpr
  intro v hv
  rw [← closure_dualAwayFourierTests hH] at hv
  apply closure_mono _ hv
  intro u hu
  have hmem : u ∈ dualSpectralSpace H := by
    rw [← SetLike.mem_coe, ← closure_dualAwayFourierTests hH]
    exact subset_closure hu
  obtain ⟨V, _, _, hV⟩ := hu
  exact ⟨⟨u,hmem⟩,⟨V,hV⟩,rfl⟩

private theorem potential_functional_norm_bound {H : ℝ} (v : dualSpectralSpace H)
    (f : spectralSpace H) : dualSpectralToFunctional H v f ≤ ‖v‖ * ‖f‖ := by
  have h := (dualSpectralToFunctional H v).le_opNorm f
  rw [(dualSpectralToFunctional H).norm_map v] at h
  exact (le_abs_self _).trans h

/-- Equation dual_id for all admissible real Schwartz potentials on the exact
dual sphere. The approximants can be obtained from tests supported away from zero. -/
theorem potentialSpherePairings_isLUB {H : ℝ} (hH : H < cap) (κ : ℝ) (hκ : 0 < κ)
    (g : UnitProfile) (f : spectralSpace H) (hf : RepresentsSquaredProfile H g f) :
    IsLUB (potentialSpherePairings H κ g) (Real.sqrt κ * ‖f‖) := by
  let r := Real.sqrt κ
  have hr : 0 < r := Real.sqrt_pos.mpr hκ
  have hr2 : r^2 = κ := Real.sq_sqrt hκ.le
  constructor
  · rintro _ ⟨V,v,hv,hn,rfl⟩
    rw [← dualSpectralToFunctional_squaredProfile H v V hv hf]
    have hvnorm : ‖v‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr.le).mp (hn.trans hr2.symm)
    exact (potential_functional_norm_bound v f).trans_eq (congrArg (· * ‖f‖) hvnorm)
  · intro b hb
    let L := dualSpectralToFunctional H
    let A : Set (dualSpectralSpace H) := {v | r * L v f ≤ b * ‖v‖}
    have hA : IsClosed A := by
      have hcont : Continuous (fun v : dualSpectralSpace H => L v f) := by
        exact (ContinuousLinearMap.apply ℝ ℝ f).continuous.comp L.continuous
      exact isClosed_le (continuous_const.mul hcont) (continuous_const.mul continuous_norm)
    have htest : {v : dualSpectralSpace H | ∃ V, SchwartzPotentialRep V v} ⊆ A := by
      rintro v ⟨V,hv⟩
      change r * L v f ≤ b * ‖v‖
      by_cases hz : v = 0
      · rw [hz, L.map_zero]
        simp
      have hn := norm_pos_iff.mpr hz
      let c := r / ‖v‖
      have hc : 0 < c := div_pos hr hn
      have hcn : c * ‖v‖ = r := div_mul_cancel₀ r hn.ne'
      have hscaled : L (c • v) f ∈ potentialSpherePairings H κ g := by
        refine ⟨c • V,c • v,hv.smul c,?_,?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hcn, hr2]
        · exact dualSpectralToFunctional_squaredProfile H _ _ (hv.smul c) hf
      have hle := hb hscaled
      change L (c • v) f ≤ b at hle
      rw [map_smul, smul_apply, smul_eq_mul] at hle
      calc
        r * L v f = (c * L v f) * ‖v‖ := by rw [← hcn]; ring
        _ ≤ b * ‖v‖ := mul_le_mul_of_nonneg_right hle hn.le
    have hall : ∀ v, v ∈ A := fun v =>
      (closure_minimal htest hA) (dense_schwartz_potential_reps hH v)
    let w := (dualSpectralToNoise H).symm f
    have he : L w f = ‖f‖ ^ 2 := by
      change inner ℝ ((dualSpectralToNoise H) ((dualSpectralToNoise H).symm f)) f = _
      rw [LinearIsometryEquiv.apply_symm_apply, real_inner_self_eq_norm_sq]
    have hn : ‖w‖ = ‖f‖ := (dualSpectralToNoise H).symm.norm_map f
    have h := hall w
    change r * L w f ≤ b * ‖w‖ at h
    rw [he, hn, pow_two, ← mul_assoc] at h
    exact (le_of_mul_le_mul_right h hf.norm_pos)

end WXZ
