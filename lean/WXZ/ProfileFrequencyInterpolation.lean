import WXZ.HermitianSpectralSpace
import WXZ.Plancherel

/-! The frequency interpolation in the proof of the bound for the square
of a Sobolev profile. Angular frequencies use the positive Fourier transform
and the spectral density includes the factor (2π)⁻¹. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal FourierTransform
namespace WXZ

/-- Interpolate the zero and second frequency moments of any nonnegative
integrable density. Both endpoints, including a vanishing density, are allowed. -/
theorem frequencyDensity_interpolation {ρ : ℝ → ℝ} (hn : 0 ≤ᵐ[volume] ρ)
    (h₀ : Integrable ρ) (h₂ : Integrable (fun ξ : ℝ => |ξ|^2 * ρ ξ))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Integrable (fun ξ : ℝ => |ξ|^(2*s) * ρ ξ) ∧
    (∫ ξ : ℝ, |ξ|^(2*s) * ρ ξ) ≤
      (∫ ξ, ρ ξ)^(1-s) * (∫ ξ : ℝ, |ξ|^2 * ρ ξ)^s := by
  have hq : 0 ≤ 1-s := by linarith
  have hsum : 1-s+s = 1 := by ring
  have h₂n : 0 ≤ᵐ[volume] fun ξ : ℝ => |ξ|^2 * ρ ξ :=
    hn.mono fun ξ h => mul_nonneg (sq_nonneg _) h
  have hw : 0 ≤ᵐ[volume] fun ξ : ℝ => |ξ|^(2*s) * ρ ξ :=
    hn.mono fun ξ h => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) h
  have hb := ENNReal.lintegral_mul_norm_pow_le
    h₀.aemeasurable.ennreal_ofReal h₂.aemeasurable.ennreal_ofReal hq hs hsum
  have he : (fun ξ : ℝ => ENNReal.ofReal (ρ ξ)^(1-s) * ENNReal.ofReal (|ξ|^2 * ρ ξ)^s)
      =ᵐ[volume] fun ξ : ℝ => ENNReal.ofReal (|ξ|^(2*s) * ρ ξ) := by
    filter_upwards [hn] with ξ h
    change 0 ≤ ρ ξ at h
    rw [ENNReal.ofReal_rpow_of_nonneg h hq, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg _) h) hs,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h _), Real.mul_rpow (sq_nonneg _) h,
      mul_left_comm, ← Real.rpow_add_of_nonneg h hq hs, hsum, Real.rpow_one,
      ← Real.rpow_natCast_mul (abs_nonneg ξ) 2 s]
    norm_num
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal h₀ hn,
    ← ofReal_integral_eq_lintegral_ofReal h₂ h₂n,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae hn) hq,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae h₂n) hs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg_of_ae hn) _)] at hb
  have hm : AEStronglyMeasurable (fun ξ : ℝ => |ξ|^(2*s) * ρ ξ) volume :=
    ((Real.continuous_rpow_const (mul_nonneg (by norm_num) hs)).comp continuous_abs).aestronglyMeasurable.mul
      h₀.aestronglyMeasurable
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hw).mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hw] at hb
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (integral_nonneg_of_ae hn) _) (Real.rpow_nonneg (integral_nonneg_of_ae h₂n) _))).mp hb⟩

/-- The same inequality in the normalization of WXZ, with the two endpoint
energies also measured in angular frequency. -/
theorem spectralDensity_interpolation {H : ℝ} (hlo : -(1/2 : ℝ) ≤ H) (hhi : H ≤ 1/2)
    {ρ : ℝ → ℝ} (hn : 0 ≤ᵐ[volume] ρ) (h₀ : Integrable ρ)
    (h₂ : Integrable (fun ξ : ℝ => |ξ|^2 * ρ ξ)) :
    Integrable (fun ξ => spectralDensity H ξ * ρ ξ) ∧
    (∫ ξ, spectralDensity H ξ * ρ ξ) ≤
      ((2*Real.pi)⁻¹ * ∫ ξ, ρ ξ)^(1/2+H) *
      ((2*Real.pi)⁻¹ * ∫ ξ : ℝ, |ξ|^2 * ρ ξ)^(1/2-H) := by
  let s := 1/2-H
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hs' : s ≤ 1 := by dsimp [s]; linarith
  obtain ⟨hi,h⟩ := frequencyDensity_interpolation hn h₀ h₂ hs hs'
  let c := (2*Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hd (ξ : ℝ) : spectralDensity H ξ * ρ ξ = c * (|ξ|^(2*s) * ρ ξ) := by
    rw [spectralDensity, show 1-2*H = 2*s by dsimp [s]; ring]
    dsimp [c]
    ring
  simp_rw [hd]
  refine ⟨hi.const_mul c,?_⟩
  rw [integral_const_mul, show 1/2+H = 1-s by dsimp [s]; ring]
  change _ ≤ (c * _)^(1-s) * (c * _)^s
  rw [Real.mul_rpow hc.le (integral_nonneg_of_ae hn), Real.mul_rpow hc.le
    (integral_nonneg_of_ae (hn.mono fun _ hx => mul_nonneg (sq_nonneg _) hx))]
  calc
    _ ≤ c * ((∫ ξ, ρ ξ)^(1-s) * (∫ ξ : ℝ, |ξ|^2 * ρ ξ)^s) := mul_le_mul_of_nonneg_left h hc.le
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]

/-- The angular Fourier transform of an L¹∩L² input has finite unweighted
square energy. The proof also handles the zero input. -/
theorem integrable_fourierPositive_sq {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    Integrable (fun ξ : ℝ => ‖fourierPositive f ξ‖^2) := by
  by_contra h
  have he := fourierPositive_plancherel hf hf₂
  rw [integral_undef h, mul_zero] at he
  have hfn := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf₂)).mp he
  have hz (ξ : ℝ) : fourierPositive f ξ = 0 := by
    unfold fourierPositive
    apply integral_eq_zero_of_ae
    filter_upwards [hfn] with x hx
    change ‖f x‖^2 = 0 at hx
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hx), mul_zero]
    rfl
  simp [hz] at h

private theorem fourierPositive_real_hermitian (f : ℝ → ℝ) (ξ : ℝ) :
    fourierPositive (fun x => (f x : ℂ)) (-ξ) = starRingEnd ℂ (fourierPositive (fun x => (f x : ℂ)) ξ) := by
  simp only [fourierPositive, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [← Complex.exp_conj]

/-- An integrable input has a continuous positive-sign angular Fourier transform. -/
theorem continuous_fourierPositive {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fourierPositive f) := by
  unfold fourierPositive
  apply continuous_of_dominated (bound := fun x => ‖f x‖)
  · intro ξ
    apply AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
    exact (show Continuous (fun x : ℝ => Complex.exp ((ξ*x : ℝ) * Complex.I)) by fun_prop).aestronglyMeasurable
  · intro ξ
    filter_upwards with x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · exact hf.norm
  · filter_upwards with x
    fun_prop

/-- With the positive-sign derivative multiplier, interpolate between the two
physical L² energies and produce an element of the completed real spectral
space. The intended inputs are f = g² and d = 2gg′. -/
theorem exists_spectralProfile_interpolation {H : ℝ} (hlo : -(1/2 : ℝ) ≤ H) (hhi : H < 1/2)
    {f d : ℝ → ℝ} (hf : Integrable (fun x => (f x : ℂ)))
    (hf₂ : MemLp (fun x => (f x : ℂ)) 2) (hd : Integrable (fun x => (d x : ℂ)))
    (hd₂ : MemLp (fun x => (d x : ℂ)) 2)
    (hder : ∀ᵐ ξ : ℝ, fourierPositive (fun x => (d x : ℂ)) ξ =
      -(Complex.I * (ξ : ℂ)) * fourierPositive (fun x => (f x : ℂ)) ξ) :
    ∃ v : spectralSpace H,
      ⇑v.val =ᵐ[spectralMeasure H] fourierPositive (fun x => (f x : ℂ)) ∧
      ‖v‖^2 ≤ (∫ x, |f x|^2)^(1/2+H) * (∫ x, |d x|^2)^(1/2-H) := by
  let F := fourierPositive (fun x => (f x : ℂ))
  let D := fourierPositive (fun x => (d x : ℂ))
  have he : (fun ξ : ℝ => |ξ|^2 * ‖F ξ‖^2) =ᵐ[volume] fun ξ => ‖D ξ‖^2 := by
    filter_upwards [hder] with ξ hξ
    change |ξ|^2 * ‖F ξ‖^2 = ‖fourierPositive (fun x => (d x : ℂ)) ξ‖^2
    rw [hξ]
    simp [F, mul_pow, Real.norm_eq_abs]
  have h₂ := (integrable_fourierPositive_sq hd hd₂).congr he.symm
  obtain ⟨hi,hb⟩ := spectralDensity_interpolation hlo hhi.le (.of_forall fun ξ => sq_nonneg (‖F ξ‖))
    (integrable_fourierPositive_sq hf hf₂) h₂
  have hm : MemLp F 2 (spectralMeasure H) := by
    rw [memLp_two_iff_integrable_sq_norm (continuous_fourierPositive hf).aestronglyMeasurable,
      spectralMeasure, integrable_withDensity_iff_integrable_smul₀'
        (by unfold spectralDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul] using hi
  let v := hm.toLp F
  have hmem : v ∈ spectralSpace H := by
    apply (mem_spectralSpace_iff_hermitian hhi _).mpr
    filter_upwards [hm.coeFn_toLp, hm.coeFn_toLp.comp_tendsto
      (spectral_neg_preserving H).quasiMeasurePreserving.tendsto_ae] with ξ h₁ h₂
    exact h₂.trans ((fourierPositive_real_hermitian f ξ).trans (congrArg (starRingEnd ℂ) h₁.symm))
  refine ⟨⟨v,hmem⟩,hm.coeFn_toLp,?_⟩
  rw [spectralSpace_norm_sq hhi]
  have hI := (spectral_ae_eq_iff hhi).mp hm.coeFn_toLp
  have hr : (∫ ξ, spectralDensity H ξ * ‖v ξ‖^2) = ∫ ξ, spectralDensity H ξ * ‖F ξ‖^2 :=
    integral_congr_ae (hI.mono fun ξ h => congrArg (fun z : ℂ => spectralDensity H ξ * ‖z‖^2) h)
  rw [hr]
  apply hb.trans_eq
  rw [integral_congr_ae he, ← fourierPositive_plancherel hf hf₂, ← fourierPositive_plancherel hd hd₂]
  simp [Complex.norm_real, Real.norm_eq_abs]

end WXZ
