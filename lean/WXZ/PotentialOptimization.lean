import WXZ.PotentialSphere
import WXZ.PotentialSpectralValue
import WXZ.SquaredProfilePairing
import WXZ.SmoothVariational

/-! Optimize the physical Schrödinger variational value first on a fixed
dual-norm sphere of real Schwartz potentials, then over its squared radius. -/

noncomputable section
open MeasureTheory Set

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- The values Λ(V) on a sphere of squared dual norm κ. -/
def potentialSphereValues (H κ : ℝ) : Set ℝ :=
  {r | ∃ (V : SchwartzMap ℝ ℝ) (v : dualSpectralSpace H),
    SchwartzPotentialRep V v ∧ ‖v‖^2 = κ ∧ r = potentialSpectralValue V}

/-- The physical potential objective in Lemma 5.3, restricted to positive Λ(V). -/
def positivePotentialValues (H : ℝ) : Set ℝ :=
  {r | ∃ (V : SchwartzMap ℝ ℝ) (v : dualSpectralSpace H),
    SchwartzPotentialRep V v ∧ 0 < potentialSpectralValue V ∧
    r = Real.sqrt (potentialSpectralValue V) - ‖v‖^2/2}

private theorem schwartzValue_lub (V : SchwartzMap ℝ ℝ) :
    IsLUB (range (potentialProfileValue V)) (potentialSpectralValue V) :=
  potentialSpectralValue_isLUB V.continuous.aestronglyMeasurable (.of_forall fun x =>
    SchwartzMap.norm_le_seminorm ℝ V x)

private theorem sphereProfile_lub {H κ : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (hκ : 0 < κ) :
    IsLUB (variationalPayoffs H (Real.sqrt κ)) (κ^(1/(1+H)) * variationalSupremum H 1) := by
  obtain ⟨_,hG,_⟩ := variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)
  have h₁ : IsLUB (variationalPayoffs H 1) (variationalSupremum H 1) := by
    simpa only [variationalPayoffs, one_mul] using hG.2
  have he : (Real.sqrt κ)^(2/(1+H)) = κ^(1/(1+H)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hκ.le]
    congr 1
    ring
  rw [variationalPayoffs_eq_image_of_rep hlo (Real.sqrt_pos.mpr hκ) hG.1, ← he]
  exact h₁.mul_left (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- Exchange the least upper bounds over physical potentials and unit Sobolev
profiles, using the exact norm of the physical pairing on each dual sphere. -/
theorem potentialSphereValues_isLUB_of_pairings {H κ : ℝ} (hlo : -(1/4 : ℝ) < H)
    (hhi : H < cap) (hκ : 0 < κ)
    (hpair : ∀ (g : UnitProfile) (f : spectralSpace H), RepresentsSquaredProfile H g f →
      IsLUB (potentialSpherePairings H κ g) (Real.sqrt κ * ‖f‖)) :
    IsLUB (potentialSphereValues H κ) (κ^(1/(1+H)) * variationalSupremum H 1) := by
  obtain ⟨_,hG,_⟩ := variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)
  have hP := sphereProfile_lub hlo hhi hκ
  constructor
  · rintro _ ⟨V,v,hv,hn,rfl⟩
    apply (schwartzValue_lub V).2
    rintro _ ⟨g,rfl⟩
    obtain ⟨f,hf⟩ := hG.1 g
    exact (sub_le_sub_right ((hpair g f hf).1 ⟨V,v,hv,hn,rfl⟩) _).trans
      (hP.1 ⟨g,f,hf,rfl⟩)
  · intro b hb
    apply hP.2
    rintro _ ⟨g,f,hf,rfl⟩
    apply sub_le_iff_le_add.mpr
    apply (hpair g f hf).2
    rintro _ ⟨V,v,hv,hn,rfl⟩
    exact sub_le_iff_le_add.mp (((schwartzValue_lub V).1 ⟨g,rfl⟩).trans (hb ⟨V,v,hv,hn,rfl⟩))

private theorem radius_pos_of_value_pos {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v)
    (hpos : 0 < potentialSpectralValue V) : 0 < ‖v‖^2 := by
  apply sq_pos_of_pos (norm_pos_iff.mpr ?_)
  rintro rfl
  apply hpos.not_ge
  apply (schwartzValue_lub V).2
  rintro _ ⟨g,rfl⟩
  obtain ⟨f,hf⟩ := (variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)).2.1.1 g
  have hz := dualSpectralToFunctional_squaredProfile H 0 V hv hf
  have hzero : dualSpectralToFunctional H 0 f = 0 := by
    change (dualSpectralToFunctional H).toLinearEquiv 0 f = 0
    rw [(dualSpectralToFunctional H).toLinearEquiv.map_zero]
    rfl
  change (∫ x, V x * (g.g x)^2) - ‖g.dg‖^2 ≤ 0
  rw [← hz, hzero]
  linarith [sq_nonneg ‖g.dg‖]

private theorem sqrt_sphereValue {H κ G : ℝ} (hκ : 0 < κ) :
    Real.sqrt (κ^(1/(1+H))*G) - κ/2 = VariationalConstant.profile H G κ := by
  rw [VariationalConstant.profile, Real.sqrt_mul (Real.rpow_nonneg hκ.le _),
    Real.sqrt_eq_rpow (κ^_), ← Real.rpow_mul hκ.le, mul_comm _ (Real.sqrt G)]
  congr 3
  rw [show 2 + 2*H = 2*(1+H) by ring]
  simp only [one_div, mul_inv_rev]

/-- At a positive spectral supremum, the square-root objective can be
approximated using only the positive spectral values allowed by the paper. -/
private theorem radiusProfile_le {H κ A b : ℝ} (hA : 0 < A)
    (h : IsLUB (potentialSphereValues H κ) A) (hb : b ∈ upperBounds (positivePotentialValues H)) :
    Real.sqrt A - κ / 2 ≤ b := by
  obtain ⟨z,⟨V,v,hv,hn,rfl⟩,hz⟩ := (lt_isLUB_iff h).mp hA
  have hbound := hb (show Real.sqrt (potentialSpectralValue V) - ‖v‖^2/2 ∈ positivePotentialValues H
    from ⟨V,v,hv,hz,rfl⟩)
  rw [hn] at hbound
  have hb₀ : 0 ≤ b+κ/2 := (Real.sqrt_nonneg _).trans (sub_le_iff_le_add.mp hbound)
  apply sub_le_iff_le_add.mpr
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hb₀,h.2 ?_⟩
  rintro _ ⟨V',v',hv',hn',rfl⟩
  by_cases hz' : 0 < potentialSpectralValue V'
  · have hbound' := hb (show Real.sqrt (potentialSpectralValue V') - ‖v'‖^2/2 ∈ positivePotentialValues H
      from ⟨V',v',hv',hz',rfl⟩)
    rw [hn'] at hbound'
    exact (Real.sqrt_le_iff.mp (sub_le_iff_le_add.mp hbound')).2
  · exact (not_lt.mp hz').trans (sq_nonneg _)

/-- The global potential optimization from the fixed-radius spectral suprema;
the upper envelope reaches its maximum at a strictly positive squared radius. -/
theorem positivePotentialValues_isLUB_of_spheres {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (hs : ∀ κ : ℝ, 0 < κ → IsLUB (potentialSphereValues H κ)
      (κ^(1/(1+H))*variationalSupremum H 1)) :
    IsLUB (positivePotentialValues H) (leadingConstant H (variationalSupremum H 1)) := by
  let G := variationalSupremum H 1
  have hG : 0 < G := (variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)).1
  have hm := VariationalConstant.isGreatest_profile hlo hG
  constructor
  · rintro _ ⟨V,v,hv,hz,rfl⟩
    let κ := ‖v‖^2
    have hκ : 0 < κ := radius_pos_of_value_pos hlo hhi hv hz
    have hv' := (hs κ hκ).1 (show potentialSpectralValue V ∈ potentialSphereValues H κ from ⟨V,v,hv,rfl,rfl⟩)
    exact (sub_le_sub_right (Real.sqrt_le_sqrt hv') (κ/2)).trans
      ((sqrt_sphereValue (H := H) (G := G) hκ).le.trans (hm.2 ⟨κ,hκ,rfl⟩))
  · intro b hb
    obtain ⟨κ,hκ,he⟩ := hm.1
    change (1 + 2*H)/2 * VariationalConstant.optimizer H G ≤ b
    rw [← he, ← sqrt_sphereValue (G := G) hκ]
    exact radiusProfile_le (mul_pos (Real.rpow_pos_of_pos hκ _) hG) (hs κ hκ) hb

/-- On each positive squared dual-norm sphere the physical spectral values have
the sharp supremum κ^(1/(1+H)) G_H. -/
theorem potentialSphereValues_isLUB {H κ : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (hκ : 0 < κ) :
    IsLUB (potentialSphereValues H κ) (κ^(1/(1+H)) * variationalSupremum H 1) :=
  potentialSphereValues_isLUB_of_pairings hlo hhi hκ (potentialSpherePairings_isLUB hhi κ hκ)

/-- Lemma 5.3 for the physical Schwartz potentials and the manuscript variational constant. -/
theorem common_C {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    sSup (positivePotentialValues H) = leadingConstant H (variationalSupremum H 1) := by
  have h := positivePotentialValues_isLUB_of_spheres hlo hhi (fun _ => potentialSphereValues_isLUB hlo hhi)
  exact h.csSup_eq h.nonempty

end WXZ
