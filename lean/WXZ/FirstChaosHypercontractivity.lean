import WXZ.SpectralWienerItoLowOrder
import Mathlib.MeasureTheory.Integral.Gamma

/-! The order-one Nelson bound for every finite real exponent. The proof uses
the centered Gaussian absolute-moment recurrence and monotonicity of probability-space Lᵖ norms. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace WXZ

private theorem gaussian_abs_moment {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ} (hq : -1 < q) :
    (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 v) =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * ((2*(v : ℝ))⁻¹)^(-(q+1)/2) * Real.Gamma ((q+1)/2) := by
  have hpos : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let b : ℝ := (2 * (v : ℝ))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  rw [integral_gaussianReal_eq_integral_smul hv]
  calc
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ * ∫ x : ℝ, |x|^q * Real.exp (-b * |x|^(2:ℝ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae (.of_forall ?_)
      intro x
      simp only [gaussianPDFReal, sub_zero, smul_eq_mul, Real.rpow_two, sq_abs]
      dsimp [b]
      simp only [div_eq_mul_inv]
      ring_nf
    _ = _ := by
      rw [integral_comp_abs (f := fun x : ℝ => x^q * Real.exp (-b*x^(2:ℝ))),
        integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2) hq hb]
      dsimp [b]
      ring

/-- Gaussian absolute moments obey the Stein recurrence at real, possibly nonintegral exponents. -/
theorem integral_abs_rpow_centeredGaussian {v : ℝ≥0} {p : ℝ} (hp : 2 ≤ p) :
    (∫ x : ℝ, |x|^p ∂gaussianReal 0 v) = (p-1)*(v : ℝ) * ∫ x : ℝ, |x|^(p-2) ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · subst v
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  rw [gaussian_abs_moment hv (by linarith), gaussian_abs_moment hv (by linarith)]
  have ha : 0 < (2*(v:ℝ))⁻¹ := by
    have : 0 < (v:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
    positivity
  rw [show (p+1)/2 = (p-2+1)/2 + 1 by ring, Real.Gamma_add_one (by linarith),
    show -(p+1)/2 = -(p-2+1)/2 + (-1) by ring, Real.rpow_add ha, Real.rpow_neg_one, inv_inv]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

private theorem gaussian_sample_moment (h : spectralSpace H) (q : ℝ≥0) :
    (∫ ω, |W.sample h ω|^(q:ℝ) ∂P) = lpNorm (W.sample h) q P ^ (q : ℝ) := by
  by_cases hq : q = 0
  · simp [hq]
  rw [lpNorm_nnreal_eq_integral_norm_rpow hq (W.measurable h).aestronglyMeasurable,
    ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ (show (q:ℝ) ≠ 0 by exact_mod_cast hq), Real.rpow_one]
  rfl

theorem SpatialGaussianField.sample_lpNorm_le (h : spectralSpace H) (p : ℝ≥0) (hp : 2 ≤ (p : ℝ)) :
    lpNorm (W.sample h) p P ≤ Real.sqrt ((p : ℝ)-1) * ‖h‖ := by
  let q : ℝ≥0 := ⟨(p:ℝ)-2, by linarith⟩
  let M := lpNorm (W.sample h) p P
  have hM : 0 ≤ M := lpNorm_nonneg
  have hqle : lpNorm (W.sample h) q P ≤ M := by
    apply ENNReal.toReal_mono ((W.gaussian.hasGaussianLaw_eval h).memLp (p := (p : ℝ≥0∞)) (by simp)).eLpNorm_ne_top
    exact eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast (show q ≤ p from (by change (p : ℝ)-2 ≤ p; linarith)))
  have heq (s : ℝ≥0) : (∫ ω, |W.sample h ω|^(s:ℝ) ∂P) =
      ∫ x : ℝ, |x|^(s:ℝ) ∂gaussianReal 0 (‖h‖₊^2) :=
    (W.hasLaw_component h).integral_comp (f := fun x : ℝ => |x|^(s:ℝ)) (by fun_prop)
  have ht := integral_abs_rpow_centeredGaussian (v := ‖h‖₊^2) hp
  rw [← heq p, show (p:ℝ)-2 = (q:ℝ) from rfl, ← heq q, gaussian_sample_moment W h p,
    gaussian_sample_moment W h q] at ht
  change M ^ (p:ℝ) = ((p:ℝ)-1)*‖h‖^2 * lpNorm (W.sample h) q P ^ (q:ℝ) at ht
  rcases hM.eq_or_lt with hzero | hpos
  · change M ≤ _
    rw [← hzero]
    positivity
  have hpow := (Real.rpow_le_rpow lpNorm_nonneg hqle q.coe_nonneg)
  have hMpow : M^(q:ℝ) * M^2 ≤ ((p:ℝ)-1)*‖h‖^2 * M^(q:ℝ) := by
    rw [← Real.rpow_two M, ← Real.rpow_add hpos, show (q:ℝ)+2 = (p:ℝ) by change (p:ℝ)-2+2 = p; ring, ht]
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith) (sq_nonneg _))
  rw [mul_comm (M^(q:ℝ))] at hMpow
  have hs := le_of_mul_le_mul_right hMpow (Real.rpow_pos_of_pos hpos (q:ℝ))
  have hsq := Real.sq_sqrt (show 0 ≤ (p:ℝ)-1 by linarith)
  change M ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow, hsq]

/-- The Nelson estimate on the entire first Wiener–Itô chaos of the prescribed noise. -/
theorem spectralWienerIto_one_lpNorm_le (hH : H < 1/2) (f : symmetricSpectralPower H 1)
    (p : ℝ≥0) (hp : 2 ≤ (p : ℝ)) :
    lpNorm (spectralWienerIto W hH 1 f) p P ≤ Real.sqrt ((p:ℝ)-1)*‖f‖ := by
  obtain ⟨e, _, he⟩ := spectralWienerIto_one_equiv W hH
  rw [he, ← toReal_eLpNorm, ← eLpNorm_congr_ae (W.realizes (e f)), toReal_eLpNorm]
  simpa using W.sample_lpNorm_le (e f) p hp

/-- Extended-norm form, recording finite p-moments along with the order-one estimate. -/
theorem spectralWienerIto_one_eLpNorm_le (hH : H < 1/2) (f : symmetricSpectralPower H 1)
    (p : ℝ≥0) (hp : 2 ≤ (p : ℝ)) :
    eLpNorm (spectralWienerIto W hH 1 f) p P ≤ ENNReal.ofReal (Real.sqrt ((p:ℝ)-1)*‖f‖) := by
  have hm : MemLp (spectralWienerIto W hH 1 f) p P := by
    obtain ⟨e, _, he⟩ := spectralWienerIto_one_equiv W hH
    rw [he]
    exact ((W.gaussian.hasGaussianLaw_eval (e f)).memLp (by simp)).ae_eq (W.realizes (e f))
  rw [← ofReal_lpNorm hm]
  exact ENNReal.ofReal_le_ofReal (spectralWienerIto_one_lpNorm_le W hH f p hp)

end WXZ
