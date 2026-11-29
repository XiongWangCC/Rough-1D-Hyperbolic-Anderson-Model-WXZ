import WXZ.SmoothVariational
import WXZ.CutoffSpatialKernel
import WXZ.VariationalProfileTheorem

/-! The countable interaction and the variational bound of Lemma 3.4.
Families are indexed before taking the quotient by translations and permutations.
An empty index type represents the empty configuration. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- Square root of the sum of the within-orbit energies. -/
def configurationFunctional {ι : Type*} (H R : ℝ) (η : ι → Measure ℝ) : ℝ :=
  Real.sqrt (∑' i, bandEnergy H R (η i))

theorem configurationFunctional_orbit_invariance {ι κ : Type*} (H R : ℝ)
    (η : ι → Measure ℝ) (e : κ ≃ ι) (y : κ → ℝ) :
    configurationFunctional H R (fun j => (η (e j)).map (· + y j)) =
      configurationFunctional H R η := by
  simp only [configurationFunctional, bandEnergy_translate, e.tsum_eq (fun j => bandEnergy H R (η j))]

/-- The mass constraint makes the interaction series summable and uniformly bounded.
This applies also to repeated orbits. -/
theorem configuration_energy_bound {ι : Type*} {H : ℝ} (hH : H < cap) (R : ℝ)
    (η : ι → Measure ℝ) [∀ i, IsFiniteMeasure (η i)]
    (hs : Summable fun i => (η i).real univ) (hm : ∑' i, (η i).real univ ≤ 1) :
    Summable (fun i => bandEnergy H R (η i)) ∧
    configurationFunctional H R η ≤ Real.sqrt (((spectralMeasure H).restrict (Ioc (-R) R)).real univ) := by
  let B := ((spectralMeasure H).restrict (Ioc (-R) R)).real univ
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hbound (i : ι) : bandEnergy H R (η i) ≤ B * (η i).real univ := by
    have h1 := (hs.le_tsum i (fun _ _ => ENNReal.toReal_nonneg)).trans hm
    have h0 : 0 ≤ (η i).real univ := ENNReal.toReal_nonneg
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    exact (bandEnergy_le_mass_sq hH R (η i)).trans (mul_le_mul_of_nonneg_left (by simpa [sq] using h2) hB)
  have h := Summable.of_nonneg_of_le (fun _ => bandEnergy_nonneg _ _ _) hbound (hs.mul_left B)
  refine ⟨h, Real.sqrt_le_sqrt ?_⟩
  exact (h.tsum_le_tsum hbound (hs.mul_left B)).trans (by
    rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left hm hB).trans_eq (mul_one _))

/-- The physical measure belonging to a normalized Sobolev profile with mass m. -/
def profileMeasure (m : ℝ) (g : UnitProfile) : Measure ℝ :=
  ENNReal.ofReal m • volume.withDensity (fun x => ENNReal.ofReal (g.g x ^ 2))

theorem profile_charFun {m : ℝ} (hm : 0 ≤ m) (g : UnitProfile) (ξ : ℝ) :
    charFun (profileMeasure m g) ξ =
      (m : ℂ) * fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) ξ := by
  rw [charFun_apply_real, profileMeasure, integral_smul_measure, ENNReal.toReal_ofReal hm,
    Complex.real_smul, integral_withDensity_eq_integral_toReal_smul
      ((Lp.stronglyMeasurable g.g).measurable.pow_const 2).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]
  simp

private theorem profile_band_le {m H R : ℝ} (hm : 0 ≤ m) {g : UnitProfile}
    {f : spectralSpace H} (hf : RepresentsSquaredProfile H g f) :
    bandEnergy H R (profileMeasure m g) ≤ (m * ‖f‖)^2 := by
  unfold bandEnergy
  simp_rw [profile_charFun hm g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm, mul_pow]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg m)
  have hEq : ∀ᵐ ξ ∂spectralMeasure H,
      ‖fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) ξ‖ ^ 2 = ‖f.val ξ‖ ^ 2 := by
    filter_upwards [hf] with ξ hξ
    rw [hξ]
  rw [integral_congr_ae (ae_restrict_of_ae hEq)]
  calc
    _ ≤ ∫ ξ, ‖f.val ξ‖ ^ 2 ∂spectralMeasure H := integral_mono_measure Measure.restrict_le_self
      (.of_forall fun _ => sq_nonneg _) ((memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable f.val).aestronglyMeasurable).mp (Lp.memLp f.val))
    _ = ‖f‖ ^ 2 := by
      change _ = ‖f.val‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]

private theorem profile_payoff_le {H a : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) (ha : 0 < a)
    {g : UnitProfile} {f : spectralSpace H} (hf : RepresentsSquaredProfile H g f) :
    a * ‖f‖ - ‖g.dg‖ ^ 2 ≤ a ^ (2/(1+H)) * variationalSupremum H 1 := by
  obtain ⟨_,hG,_⟩ := variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)
  have hmem : a * ‖f‖ - ‖g.dg‖ ^ 2 ∈ variationalPayoffs H a := ⟨g,f,hf,rfl⟩
  rw [variationalPayoffs_eq_image_of_rep hlo ha hG.1] at hmem
  obtain ⟨r,hr,he⟩ := hmem
  obtain ⟨u,v,hv,hr⟩ := hr
  rw [← he, hr, one_mul]
  exact mul_le_mul_of_nonneg_left (hG.profile_le hv) (Real.rpow_nonneg ha.le _)

/-- The finite-rate variational inequality with the paper's exact Laplace coefficient.
The masses scale both the squared-profile measures and their Dirichlet costs. -/
theorem configuration_variational_bound {ι : Type*} {H a : ℝ} (hlo : -(1/4:ℝ) < H)
    (hhi : H < cap) (ha : 0 < a) (R : ℝ) (m : ι → ℝ) (g : ι → UnitProfile)
    (hm : ∀ i, 0 ≤ m i) (hs : Summable m) (hM : ∑' i, m i ≤ 1)
    (hd : Summable fun i => m i * ‖(g i).dg‖ ^ 2) :
    a * configurationFunctional H R (fun i => profileMeasure (m i) (g i)) -
        (∑' i, m i * ‖(g i).dg‖ ^ 2)/2 ≤
      (2:ℝ)^((1-H)/(1+H)) * a^(2/(1+H)) * variationalSupremum H 1 := by
  obtain ⟨hG,hrep,_⟩ := variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)
  choose v hv using fun i => hrep.1 (g i)
  let G := (2*a)^(2/(1+H)) * variationalSupremum H 1
  let cost := fun i => m i * ‖(g i).dg‖^2
  let u := fun i => m i * ‖v i‖
  have hG0 : 0 ≤ G := mul_nonneg (Real.rpow_nonneg (by positivity) _) hG.le
  have hu (i) : 0 ≤ u i := mul_nonneg (hm i) (norm_nonneg _)
  have hmajor (i) : (2*a)*u i ≤ cost i + G*m i := by
    have h := mul_le_mul_of_nonneg_left (profile_payoff_le hlo hhi (show 0 < 2*a by positivity) (hv i)) (hm i)
    dsimp [u, cost, G] at *
    linarith only [h]
  have hdom := hd.add (hs.mul_left G)
  have haa : 0 < 2*a := by positivity
  have hsau := Summable.of_nonneg_of_le (fun i => mul_nonneg haa.le (hu i)) hmajor hdom
  have hsu : Summable u := by
    simpa only [← mul_assoc, inv_mul_cancel₀ haa.ne', one_mul] using hsau.mul_left (2*a)⁻¹
  let S := ∑' i, u i
  have hS : 0 ≤ S := tsum_nonneg hu
  have heb (i) : bandEnergy H R (profileMeasure (m i) (g i)) ≤ S * u i := by
    exact (profile_band_le (hm i) (hv i)).trans (by
      simpa only [sq] using mul_le_mul_of_nonneg_right (hsu.le_tsum i (fun j _ => hu j)) (hu i))
  have hE := Summable.of_nonneg_of_le (fun _ => bandEnergy_nonneg _ _ _) heb (hsu.mul_left S)
  have hF : configurationFunctional H R (fun i => profileMeasure (m i) (g i)) ≤ S := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hS,(hE.tsum_le_tsum heb (hsu.mul_left S)).trans_eq (by rw [tsum_mul_left, sq])⟩
  have hsum := hsau.tsum_le_tsum hmajor hdom
  rw [tsum_mul_left, hd.tsum_add (hs.mul_left G), tsum_mul_left] at hsum
  have hfinal : a * configurationFunctional H R (fun i => profileMeasure (m i) (g i)) -
      (∑' i, cost i)/2 ≤ G/2 := by
    linarith only [mul_le_mul_of_nonneg_left hF ha.le, hsum, mul_le_mul_of_nonneg_left hM hG0]
  apply hfinal.trans_eq
  dsimp [G]
  have hden : 1+H ≠ 0 := by linarith
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha.le,
    show (1-H)/(1+H) = 2/(1+H)-1 by field_simp; ring,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  ring

end WXZ
