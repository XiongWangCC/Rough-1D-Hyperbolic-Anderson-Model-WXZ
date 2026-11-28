import WXZ.WaveSpectralTests

/-! Real physical tests realize every Hermitian Schwartz function in angular frequency. -/
noncomputable section
open scoped FourierTransform
namespace WXZ

private theorem complex_angular_decomposition (g : SchwartzMap ℝ ℂ) :
    ∃ φ ψ : SchwartzMap ℝ ℝ, ∀ a, g a = angularSchwartz φ a + Complex.I * angularSchwartz ψ a := by
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularFrequencyChange.symm g
  let f : SchwartzMap ℝ ℂ := 𝓕⁻ h
  let φ := f.postcompCLM Complex.reCLM
  let ψ := f.postcompCLM Complex.imCLM
  have hf : f = φ.postcompCLM Complex.ofRealCLM + Complex.I • ψ.postcompCLM Complex.ofRealCLM := by
    ext a
    change f a = ((f a).re : ℂ) + Complex.I * ((f a).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have hh : 𝓕 f = h := FourierTransform.fourier_fourierInv_eq h
  refine ⟨φ, ψ, fun a => ?_⟩
  have he := congrArg (fun q : SchwartzMap ℝ ℂ => q (angularFrequencyChange a)) hh.symm
  rw [hf, FourierTransform.fourier_add, FourierTransform.fourier_smul] at he
  simpa [h, angularSchwartz, smul_eq_mul] using he

theorem exists_angularSchwartz_of_hermitian (g : SchwartzMap ℝ ℂ)
    (hg : ∀ a, g (-a) = starRingEnd ℂ (g a)) :
    ∃ φ : SchwartzMap ℝ ℝ, ∀ a, angularSchwartz φ a = g a := by
  obtain ⟨φ, ψ, he⟩ := complex_angular_decomposition g
  refine ⟨φ, fun a => ?_⟩
  have h := congrArg (starRingEnd ℂ) (he (-a))
  simp only [hg, angularSchwartz_neg, map_add, map_mul, Complex.conj_I, starRingEnd_self_apply] at h
  linear_combination (norm := ring) -(1/2 : ℂ) * he a - (1/2 : ℂ) * h

end WXZ
