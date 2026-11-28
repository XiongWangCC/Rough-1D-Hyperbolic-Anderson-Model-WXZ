import WXZ.WaveFourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Time Plancherel in the Fourier convention of (inner1). The comparison
on L¹∩L² adapts the compact-test argument of RoughSheSwe/FourierL1L2.lean,
revision 1966ec294520a4cc9446f575107b314080e66cc5 (Apache-2.0). -/

noncomputable section

open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap

namespace WXZ

/-- The Bochner Fourier integral coincides with the Hilbert-space transform
in Mathlib's cycle convention. -/
private theorem cycles_fourier_ae {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] (𝓕 f : ℝ → ℂ) := by
  let F := 𝓕 (h₂.toLp f)
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    (e := Real.fourierChar) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp F).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hgc
  let φ : 𝓢(ℝ, ℂ) :=
    (hgc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap (by fun_prop)
  have he := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  calc
    (∫ x : ℝ, g x • F x) = ∫ x : ℝ, φ x * F x := by rfl
    _ = ∫ x : ℝ, (𝓕 φ) x * h₂.toLp f x := by simpa only [smul_eq_mul] using he.symm
    _ = ∫ x : ℝ, (𝓕 (φ : ℝ → ℂ)) x * f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx, SchwartzMap.fourier_coe]
    _ = ∫ x : ℝ, φ x * (𝓕 f) x := by
      simpa [smul_eq_mul] using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner φ.integrable h₁
    _ = ∫ x : ℝ, g x • (𝓕 f) x := by rfl
  rfl

private theorem angular_eq_cycles (f : ℝ → ℂ) (ξ : ℝ) :
    fourierPositive f ξ = (𝓕 f) (ξ / (-2 * Real.pi)) := by
  rw [fourierPositive, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -2 * Real.pi * x * (ξ / (-2 * Real.pi)) = ξ * x by
    field_simp [Real.pi_ne_zero], smul_eq_mul]

/-- On L¹ ∩ L² the ordinary positive angular Fourier transform agrees almost
everywhere with the Hilbert-space transform evaluated at the reflected cycle frequency. -/
theorem fourierPositive_ae_fourierLp {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    fourierPositive f =ᵐ[volume]
      fun ξ => (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ((-2 * Real.pi)⁻¹ * ξ) := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (r := (-2 * Real.pi)⁻¹) (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))).ae_eq_comp
      (cycles_fourier_ae h₁ h₂).symm
  filter_upwards [h] with ξ hξ
  rw [angular_eq_cycles, div_eq_inv_mul]
  exact hξ

private theorem norm_sq_eq_mass (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖u‖^2 = ∫ x : ℝ, ‖u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The positive-sign, angular-frequency Plancherel identity, including
the normalization 1/(2π). -/
theorem fourierPositive_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (∫ x : ℝ, ‖f x‖^2) = (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖fourierPositive f ξ‖^2 := by
  let c := -2 * Real.pi
  have hc : c < 0 := by dsimp [c]; linarith [Real.pi_pos]
  have hcycle : (∫ x : ℝ, ‖f x‖^2) = ∫ y : ℝ, ‖(𝓕 f) y‖^2 := by
    calc
      _ = ∫ x : ℝ, ‖h₂.toLp f x‖^2 := integral_congr_ae (h₂.coeFn_toLp.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h.symm)
      _ = ‖h₂.toLp f‖^2 := (norm_sq_eq_mass _).symm
      _ = ‖𝓕 (h₂.toLp f)‖^2 := by rw [Lp.norm_fourier_eq]
      _ = _ := (norm_sq_eq_mass _).trans (integral_congr_ae
        ((cycles_fourier_ae h₁ h₂).mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))
  have h := Measure.integral_comp_mul_left (fun y : ℝ => ‖(𝓕 f) y‖^2) c⁻¹
  simp only [inv_inv, smul_eq_mul, abs_of_neg hc] at h
  simp_rw [angular_eq_cycles, div_eq_inv_mul]
  change _ = _ * ∫ ξ : ℝ, ‖(𝓕 f) (c⁻¹ * ξ)‖^2
  rw [h, hcycle]
  dsimp [c]
  field_simp [Real.pi_ne_zero]
end WXZ
