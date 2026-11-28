import WXZ.ProfileFrequencyInterpolation
import WXZ.WeakProfileSquare

/-! The Sobolev product bound from frequency interpolation, a pointwise
Sobolev estimate, and the angular Fourier derivative formula for the square. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WXZ

private theorem integral_sq_eq_lpNorm_sq {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    (∫ x, |u x|^2) = (lpNorm u 2 volume)^2 := by
  let U := hu.toLp u
  have hU : ‖U‖ = lpNorm u 2 volume := by rw [Lp.norm_toLp, toReal_eLpNorm]
  rw [← hU, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  change |u x|^2 = U x * U x
  rw [show U x = u x from hx, sq_abs, sq]

/-- Homogeneity of the product bound, also at either zero norm. -/
private theorem product_energy_powers {H G D : ℝ} (hlo : -(1/2 : ℝ) ≤ H) (hhi : H ≤ 1/2)
    (hG : 0 ≤ G) (hD : 0 ≤ D) :
    (16 * G^3 * D)^(1/2+H) * (16 * G * D^3)^(1/2-H) =
      (4 * G^(1+H) * D^(1-H))^2 := by
  let a := 1/2+H
  let b := 1/2-H
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  change (16*G^3*D)^a * (16*G*D^3)^b = _
  have hc : (16:ℝ)^a * 16^b = 16 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<16), show a+b=1 by dsimp [a,b]; ring,
      Real.rpow_one]
  have hgp : (G^3)^a * G^b = (G^(1+H))^2 := by
    rw [← Real.rpow_natCast_mul hG, ← Real.rpow_add_of_nonneg hG (by positivity) hb,
      ← Real.rpow_mul_natCast hG]
    congr 1
    dsimp [a,b]
    ring
  have hdp : D^a * (D^3)^b = (D^(1-H))^2 := by
    rw [← Real.rpow_natCast_mul hD, ← Real.rpow_add_of_nonneg hD ha (by positivity),
      ← Real.rpow_mul_natCast hD]
    congr 1
    dsimp [a,b]
    ring
  calc
    _ = ((16:ℝ)^a * 16^b) * ((G^3)^a * G^b) * (D^a * (D^3)^b) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 16*G^3) hD,
        Real.mul_rpow (by norm_num : 0 ≤ (16:ℝ)) (pow_nonneg hG 3),
        Real.mul_rpow (by positivity : 0 ≤ 16*G) (pow_nonneg hD 3),
        Real.mul_rpow (by norm_num : 0 ≤ (16:ℝ)) hG]
      ring
    _ = _ := by rw [hc, hgp, hdp]; ring

/-- The physical square of g has a spectral representative satisfying the product estimate
of Lemma 2.1 whenever the squared pointwise Sobolev bound and the Fourier derivative
identity for 2 g d hold. The constant 4 works throughout the displayed H range. -/
theorem exists_squaredProfile_norm_le {H : ℝ} (hlo : -(1/2 : ℝ) ≤ H) (hhi : H < 1/2)
    (g d : Lp ℝ 2 (volume : Measure ℝ))
    (hsup : ∀ᵐ x, |g x|^2 ≤ 2 * ‖g‖ * ‖d‖)
    (hder : ∀ᵐ ξ : ℝ, fourierPositive (fun x => ((2 * g x * d x : ℝ) : ℂ)) ξ =
      -(Complex.I * (ξ : ℂ)) * fourierPositive (fun x => ((g x ^ 2 : ℝ) : ℂ)) ξ) :
    ∃ v : spectralSpace H, ⇑v.val =ᵐ[spectralMeasure H] fourierPositive (fun x => ((g x ^ 2 : ℝ) : ℂ)) ∧
      ‖v‖ ≤ 4 * ‖g‖^(1+H) * ‖d‖^(1-H) := by
  obtain ⟨hf₁, hd₁, hf₂, hd₂, hfBound, hdBound⟩ := profileSquare_integrability g d hsup
  obtain ⟨v, hr, hv⟩ := exists_spectralProfile_interpolation hlo hhi
    (Complex.ofRealCLM.integrable_comp hf₁) (Complex.ofRealCLM.comp_memLp' hf₂)
    (Complex.ofRealCLM.integrable_comp hd₁) (Complex.ofRealCLM.comp_memLp' hd₂) hder
  refine ⟨v, hr, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hv.trans ?_)⟩
  have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2*‖g‖*‖d‖)
  have hf : (∫ x, |(g x)^2|^2) ≤ 16 * ‖g‖^3 * ‖d‖ := by
    rw [integral_sq_eq_lpNorm_sq hf₂]
    apply ((sq_le_sq₀ lpNorm_nonneg (by positivity)).mpr hfBound).trans
    rw [mul_pow, hsqrt]
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg g) 3) (norm_nonneg d)]
  have hd : (∫ x, |2 * g x * d x|^2) ≤ 16 * ‖g‖ * ‖d‖^3 := by
    rw [integral_sq_eq_lpNorm_sq hd₂]
    apply ((sq_le_sq₀ lpNorm_nonneg (by positivity)).mpr hdBound).trans
    rw [mul_pow, mul_pow, hsqrt]
    nlinarith [mul_nonneg (norm_nonneg g) (pow_nonneg (norm_nonneg d) 3)]
  rw [← product_energy_powers hlo hhi.le (norm_nonneg g) (norm_nonneg d)]
  exact mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hf (by linarith))
    (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hd (by linarith)) (by positivity) (by positivity)

end WXZ
