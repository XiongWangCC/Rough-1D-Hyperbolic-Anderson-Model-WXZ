import WXZ.VariationalWitness
import WXZ.SpectralDilation

/-! Dilation of the Fourier transform and covariance norm of a squared unit profile. -/

noncomputable section

open MeasureTheory

namespace WXZ

/-- The mass-preserving physical dilation evaluates the angular Fourier transform at ξ/a. -/
theorem fourierPositive_mass_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    fourierPositive (fun x => (a : ℂ) * f (a * x)) ξ =
      fourierPositive f (a⁻¹ * ξ) := by
  let F (y : ℝ) := Complex.exp (((a⁻¹ * ξ * y : ℝ) : ℂ) * Complex.I) * f y
  calc
    _ = (a : ℂ) * ∫ x : ℝ, F (a * x) := by
      rw [fourierPositive, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [F]
      rw [show a⁻¹ * ξ * (a * x) = ξ * x by field_simp]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), Complex.real_smul,
        ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
      rfl

/-- The physical dilation of a unit profile induces the frequency dilation on its square. -/
theorem UnitProfile.fourier_square_eq_of_dilate {a : ℝ} (ha : 0 < a) {g k : UnitProfile}
    (hkg : ⇑k.g =ᵐ[volume] fun x => Real.sqrt a * g.g (a*x)) (ξ : ℝ) :
    fourierPositive (fun x => ((k.g x ^ 2 : ℝ) : ℂ)) ξ =
      fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) (a⁻¹ * ξ) := by
  rw [← fourierPositive_mass_dilate _ ha]
  unfold fourierPositive
  apply integral_congr_ae
  filter_upwards [hkg] with x hx
  rw [hx, mul_pow, Real.sq_sqrt ha.le]
  simp only [Complex.ofReal_mul]

theorem RepresentsSquaredProfile.norm_sq_integral {H : ℝ} {g : UnitProfile}
    {f : spectralSpace H} (hf : RepresentsSquaredProfile H g f) :
    ‖f‖ ^ 2 = ∫ ξ, ‖fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) ξ‖ ^ 2 ∂spectralMeasure H := by
  change ‖f.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with ξ h
  rw [h, real_inner_self_eq_norm_sq]

/-- Dilation multiplies the spectral norm of a squared unit profile by a^(1−H). -/
theorem RepresentsSquaredProfile.norm_eq_of_positive_dilate {H a : ℝ} (ha : 0 < a)
    {g k : UnitProfile} (hkg : ⇑k.g =ᵐ[volume] fun x => Real.sqrt a * g.g (a*x))
    {f v : spectralSpace H} (hf : RepresentsSquaredProfile H g f)
    (hv : RepresentsSquaredProfile H k v) : ‖v‖ = a ^ (1-H) * ‖f‖ := by
  let F (ξ : ℝ) := ‖fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) ξ‖ ^ 2
  have emb : MeasurableEmbedding (fun ξ : ℝ => a⁻¹ * ξ) :=
    measurableEmbedding_const_smul₀ (inv_ne_zero ha.ne')
  have he := emb.integral_map (μ := spectralMeasure H) F
  rw [spectralMeasure_map_mul_pos (inv_pos.mpr ha), integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.mpr ha.le) _), smul_eq_mul] at he
  have he' : ‖v‖ ^ 2 = (a ^ (1-H) * ‖f‖)^2 := by
    rw [hv.norm_sq_integral, mul_pow, hf.norm_sq_integral]
    simp_rw [UnitProfile.fourier_square_eq_of_dilate ha hkg]
    change (∫ ξ, F (a⁻¹ * ξ) ∂spectralMeasure H) = _ * ∫ ξ, F ξ ∂spectralMeasure H
    rw [← he, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_mul_natCast ha.le]
    congr 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg v) (mul_nonneg (Real.rpow_nonneg ha.le _) (norm_nonneg f))).mp he'

theorem RepresentsSquaredProfile.norm_eq_of_dilate {H a : ℝ} (hH : H < 1/2) (ha : 0 < a)
    {g k : UnitProfile} (hkg : ⇑k.g =ᵐ[volume] fun x => Real.sqrt a * g.g (a*x))
    {f v : spectralSpace H} (hf : RepresentsSquaredProfile H g f)
    (hv : RepresentsSquaredProfile H k v) : ‖v‖ = a ^ (1-H) * ‖f‖ :=
  hf.norm_eq_of_positive_dilate ha hkg hv

end WXZ
