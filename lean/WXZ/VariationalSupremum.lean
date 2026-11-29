import WXZ.VariationalWitness
import WXZ.UnitTestProfile
import WXZ.VariationalDilation
import WXZ.SquaredProfileDilation

/-! The supremum of realized profile payoffs, including its positivity and exact scaling. -/

noncomputable section
open Set MeasureTheory
namespace WXZ

/-- The realized values in the variational formula with noise coefficient κ. -/
def variationalPayoffs (H κ : ℝ) : Set ℝ :=
  {r | ∃ (g : UnitProfile) (f : spectralSpace H), RepresentsSquaredProfile H g f ∧
    r = κ * ‖f‖ - ‖g.dg‖^2}

/-- The paper's variational supremum at coefficient κ. -/
def variationalSupremum (H κ : ℝ) : ℝ := sSup (variationalPayoffs H κ)

private theorem rpow_root {b q : ℝ} (hb : 0 ≤ b) (hq : q ≠ 0) :
    (b ^ (1/q)) ^ q = b := by rw [← Real.rpow_mul hb, one_div_mul_cancel hq, Real.rpow_one]

private theorem rpow_complement {z q : ℝ} (hz : 0 < z) :
    z ^ q * z ^ (2-q) = z^2 := by
  rw [← Real.rpow_add hz, show q + (2-q) = 2 by ring, Real.rpow_two]

/-- Coercivity of the scalar envelope from the profile interpolation bound. -/
private theorem bounded_subquadratic {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, 0 ≤ z → C * z^q - z^2 ≤ M := by
  let R := max 1 (C ^ (1 / (2-q)))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C * R^q, mul_nonneg hC (Real.rpow_nonneg hR.le _), ?_⟩
  intro z hz
  by_cases hzR : z ≤ R
  · exact (sub_le_self _ (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hzR hq) hC)
  · have hRz : R < z := lt_of_not_ge hzR
    have hr : C ≤ z^(2-q) := by
      rw [← rpow_root hC (by linarith : 2-q ≠ 0)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hC _)
        ((le_max_right _ _).trans hRz.le) (sub_nonneg.mpr hq'.le)
    have hz' := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hz q)
    rw [mul_comm (z^(2-q)), rpow_complement (hR.trans hRz)] at hz'
    exact (sub_nonpos.mpr hz').trans (mul_nonneg hC (Real.rpow_nonneg hR.le _))

/-- A strictly positive profile norm wins over its derivative cost at a small scale. -/
private theorem exists_positive_dilation {A B q : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hq : q < 2) :
    ∃ a : ℝ, 0 < a ∧ 0 < a^q * A - a^2 * B := by
  let a := (A / (B+1)) ^ (1/(2-q))
  have hB' : 0 < B+1 := by linarith
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hA hB') _
  have he : a^(2-q) = A/(B+1) := rpow_root (div_nonneg hA.le hB'.le) (by linarith)
  have hlt : a^(2-q)*B < A := by
    rw [he, div_mul_eq_mul_div, div_lt_iff₀ hB']
    nlinarith
  refine ⟨a,ha,?_⟩
  rw [← rpow_complement (q := q) ha, mul_assoc, ← mul_sub]
  exact mul_pos (Real.rpow_pos_of_pos ha _) (sub_pos.mpr hlt)

private theorem dilation_coefficients {κ H : ℝ} (hκ : 0 < κ) (hH : 0 < 1+H) :
    let a := κ ^ (1/(1+H))
    κ * a^(1-H) = κ^(2/(1+H)) ∧ a^2 = κ^(2/(1+H)) := by
  dsimp
  have he : 1 + (1/(1+H)) * (1-H) = 2/(1+H) := by field_simp [hH.ne']; ring
  have he' : (1/(1+H)) * 2 = 2/(1+H) := by ring
  constructor
  · rw [← Real.rpow_mul hκ.le]
    -- Combine the powers at positive base.
    simpa only [Real.rpow_one] using
      (Real.rpow_add hκ 1 ((1 / (1+H)) * (1-H))).symm.trans (congrArg (κ ^ ·) he)
  · rw [← Real.rpow_two, ← Real.rpow_mul hκ.le, he']

private theorem variationalPayoffs_nonempty {H : ℝ}
    (hrep : ∀ g : UnitProfile, ∃ f, RepresentsSquaredProfile H g f) (κ : ℝ) :
    (variationalPayoffs H κ).Nonempty := by
  obtain ⟨g⟩ := unitProfile_nonempty
  obtain ⟨f,hf⟩ := hrep g
  exact ⟨_,g,f,hf,rfl⟩

/-- Lemma `g-scale` identifies the full set of realized payoffs as a positive scalar image. -/
theorem variationalPayoffs_eq_image_of_rep {H κ : ℝ} (hlo : -(1/4 : ℝ) < H)
    (hκ : 0 < κ) (hrep : ∀ g : UnitProfile, ∃ f, RepresentsSquaredProfile H g f) :
    variationalPayoffs H κ = (fun r : ℝ => κ ^ (2/(1+H)) * r) '' variationalPayoffs H 1 := by
  let a := κ ^ (1/(1+H))
  have ha : 0 < a := Real.rpow_pos_of_pos hκ _
  obtain ⟨hc,hd⟩ := dilation_coefficients hκ (by linarith : 0 < 1+H)
  have hvalue (g : UnitProfile) {f v : spectralSpace H}
      (hf : RepresentsSquaredProfile H g f) (hv : RepresentsSquaredProfile H (g.dilate ha) v) :
      κ * ‖v‖ - ‖(g.dilate ha).dg‖^2 =
        κ ^ (2/(1+H)) * (1 * ‖f‖ - ‖g.dg‖^2) := by
    rw [RepresentsSquaredProfile.norm_eq_of_positive_dilate ha (g.dilate_g_ae ha) hf hv,
      g.dilate_dg_norm ha, mul_pow, ← mul_assoc]
    change κ * a^(1-H) * ‖f‖ - a^2 * ‖g.dg‖^2 = _
    rw [hc,hd]
    ring
  ext r
  constructor
  · rintro ⟨k,v,hv,rfl⟩
    obtain ⟨g,rfl⟩ := UnitProfile.dilate_surjective ha k
    obtain ⟨f,hf⟩ := hrep g
    exact ⟨_,⟨g,f,hf,rfl⟩,(hvalue g hf hv).symm⟩
  · rintro ⟨_,⟨g,f,hf,rfl⟩,rfl⟩
    obtain ⟨v,hv⟩ := hrep (g.dilate ha)
    exact ⟨g.dilate ha,v,hv,(hvalue g hf hv).symm⟩

/-- Lemma `g-scale` identifies the full set of realized payoffs as a positive scalar image. -/
theorem variationalPayoffs_eq_image {H κ : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (hκ : 0 < κ) (hrep : ∀ g : UnitProfile, ∃ f, RepresentsSquaredProfile H g f) :
    variationalPayoffs H κ = (fun r : ℝ => κ ^ (2/(1+H)) * r) '' variationalPayoffs H 1 :=
  variationalPayoffs_eq_image_of_rep hlo hκ hrep

/-- A finite unit-coupling supremum on all unit profiles determines a positive
variational constant and all other positive couplings by dilation. -/
theorem variationalSupremum_of_lub {H : ℝ} (hlo : -(1/4:ℝ)<H)
    (hrep : ∀ g : UnitProfile, ∃ f, RepresentsSquaredProfile H g f)
    (hlub : IsLUB (variationalPayoffs H 1) (variationalSupremum H 1)) :
    0 < variationalSupremum H 1 ∧ IsVariationalConstant H (variationalSupremum H 1) ∧
    ∀ κ : ℝ, 0 < κ → variationalSupremum H κ = κ^(2/(1+H)) * variationalSupremum H 1 := by
  refine ⟨?_, ⟨hrep,?_⟩, ?_⟩
  · obtain ⟨g⟩ := unitProfile_nonempty
    obtain ⟨f,hf⟩ := hrep g
    obtain ⟨a,ha,hpos⟩ := exists_positive_dilation hf.norm_pos (sq_nonneg ‖g.dg‖)
      (by linarith : 1-H < 2)
    obtain ⟨v,hv⟩ := hrep (g.dilate ha)
    have hmem : 1 * ‖v‖ - ‖(g.dilate ha).dg‖^2 ∈ variationalPayoffs H 1 :=
      ⟨_,_,hv,rfl⟩
    apply lt_of_lt_of_le _ (hlub.1 hmem)
    rwa [one_mul, RepresentsSquaredProfile.norm_eq_of_positive_dilate ha (g.dilate_g_ae ha) hf hv,
      g.dilate_dg_norm ha, mul_pow]
  · simpa only [variationalPayoffs, one_mul] using hlub
  · intro κ hκ
    have hs : IsLUB (variationalPayoffs H κ) (κ ^ (2/(1+H)) * variationalSupremum H 1) := by
      rw [variationalPayoffs_eq_image_of_rep hlo hκ hrep]
      exact hlub.mul_left (Real.rpow_nonneg hκ.le _)
    exact hs.csSup_eq (variationalPayoffs_nonempty hrep κ)

/-- A representation with the Sobolev interpolation bound gives a finite positive
variational constant and the exact family of coefficient-dependent suprema. -/
theorem variationalSupremum_of_profile_estimate {H C : ℝ}
    (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) (hC : 0 ≤ C)
    (hprod : ∀ g : UnitProfile, ∃ f, RepresentsSquaredProfile H g f ∧
      ‖f‖ ≤ C * ‖g.dg‖^(1-H)) :
    0 < variationalSupremum H 1 ∧ IsVariationalConstant H (variationalSupremum H 1) ∧
    ∀ κ : ℝ, 0 < κ → variationalSupremum H κ = κ^(2/(1+H)) * variationalSupremum H 1 := by
  have hrep (g : UnitProfile) : ∃ f, RepresentsSquaredProfile H g f := by
    obtain ⟨f,hf,_⟩ := hprod g
    exact ⟨f,hf⟩
  obtain ⟨M,_,hM⟩ := bounded_subquadratic hC (by linarith : 0 ≤ 1-H) (by linarith : 1-H < 2)
  have hbdd : BddAbove (variationalPayoffs H 1) := by
    refine ⟨M,?_⟩
    rintro _ ⟨g,f,hf,rfl⟩
    obtain ⟨v,hv,hb⟩ := hprod g
    rw [hf.unique hv, one_mul]
    exact (sub_le_sub_right hb _).trans (hM _ (norm_nonneg _))
  have hlub : IsLUB (variationalPayoffs H 1) (variationalSupremum H 1) :=
    isLUB_csSup (variationalPayoffs_nonempty hrep 1) hbdd
  exact variationalSupremum_of_lub hlo hrep hlub

end WXZ
