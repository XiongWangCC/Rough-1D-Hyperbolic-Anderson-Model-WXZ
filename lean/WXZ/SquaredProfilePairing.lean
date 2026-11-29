import WXZ.WeakProfileSquare
import WXZ.WeightedSpectralDuality
import WXZ.Manuscript

/-! Physical pairing of a real Schwartz potential with a squared Sobolev profile. -/
noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform
namespace WXZ

/-- The Hilbert-space angular transform of an ordinary integrable L² function
is represented by its positive-sign Fourier integral. -/
theorem physicalL2Fourier_toLp {u : ℝ → ℂ} (h₁ : Integrable u) (h₂ : MemLp u 2) :
    physicalL2Fourier (h₂.toLp u) =ᵐ[volume] fourierPositive u := by
  filter_upwards [(fourierPositive_ae_fourierLp h₁ h₂).symm] with ξ hξ
  simpa only [physicalL2Fourier, angularFrequencyChange, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul] using hξ

/-- The action of a dual Schwartz potential on a squared unit profile is the
physical integral, including profiles with only a weak L² derivative. -/
theorem dualSpectralToFunctional_squaredProfile (H : ℝ) (v : dualSpectralSpace H)
    {g : UnitProfile} {f : spectralSpace H} (V : SchwartzMap ℝ ℝ)
    (hv : ⇑v.val =ᵐ[volume] angularSchwartz V) (hf : RepresentsSquaredProfile H g f) :
    dualSpectralToFunctional H v f = ∫ x, V x * (g.g x)^2 := by
  have hb := ae_sq_le_of_weakDerivative g.g g.dg g.weak_derivative
  obtain ⟨h₁, _, h₂, _⟩ := profileSquare_integrability g.g g.dg hb
  let u := h₂.toLp (fun x => g.g x ^ 2)
  let U := fun x => ((g.g x ^ 2 : ℝ) : ℂ)
  have hU : MemLp U 2 volume := h₂.continuousLinearMap_comp Complex.ofRealCLM
  have eu : Complex.ofRealCLM.compLp u = hU.toLp U := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u, h₂.coeFn_toLp, hU.coeFn_toLp] with x hx ha hb
    rw [hx, hb, show u x = g.g x ^ 2 from ha]
    rfl
  have hu : physicalL2Fourier (Complex.ofRealCLM.compLp u) =ᵐ[volume] fourierPositive U := by
    rw [eu]
    exact physicalL2Fourier_toLp (Complex.ofRealCLM.integrable_comp h₁) hU
  have hpos : ∀ᵐ ξ : ℝ ∂volume, ENNReal.ofReal (spectralDensity H ξ) ≠ 0 := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with ξ hξ
    exact (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hξ) _)
      (mul_pos (by norm_num) Real.pi_pos))).ne'
  have hfv : ⇑f.val =ᵐ[volume] fourierPositive U :=
    (withDensity_ae_eq (by unfold spectralDensity; fun_prop) hpos).mp hf
  rw [dualSpectralToFunctional_physical H v f V u hv (hfv.trans hu.symm)]
  exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg (V x * ·) hx)

end WXZ
