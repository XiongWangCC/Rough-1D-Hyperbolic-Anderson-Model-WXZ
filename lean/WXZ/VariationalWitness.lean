import WXZ.Manuscript
import WXZ.ProfileFrequencyInterpolation

/-! Spectral representatives of squared unit profiles and their variational values. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ

/-- The Fourier transform at zero is fixed by the unit L² normalization. -/
theorem UnitProfile.fourier_sq_zero (g : UnitProfile) :
    fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) 0 = 1 := by
  have he : (∫ x, (g.g x)^2) = ‖g.g‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, sq]
  simp only [fourierPositive, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul,
    integral_complex_ofReal, he, g.normalized, one_pow, Complex.ofReal_one]

/-- Equality of squared-profile spectral representatives is equality in the noise Hilbert space. -/
theorem RepresentsSquaredProfile.unique {H : ℝ} {g : UnitProfile} {f k : spectralSpace H}
    (hf : RepresentsSquaredProfile H g f) (hk : RepresentsSquaredProfile H g k) : f = k :=
  Subtype.ext (Lp.ext (Filter.EventuallyEq.trans hf (Filter.EventuallyEq.symm hk)))

/-- No unit profile with a spectral representative can have vanishing spectral norm. -/
theorem RepresentsSquaredProfile.norm_pos {H : ℝ} {g : UnitProfile} {f : spectralSpace H}
    (hf : RepresentsSquaredProfile H g f) : 0 < ‖f‖ := by
  apply norm_pos_iff.mpr
  rintro rfl
  let F := fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ))
  have hzero : F =ᵐ[spectralMeasure H] fun _ => (0:ℂ) :=
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hf) (Lp.coeFn_zero ℂ 2 (spectralMeasure H))
  have hd : ∀ᵐ ξ : ℝ ∂volume, ENNReal.ofReal (spectralDensity H ξ) ≠ 0 := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with ξ hξ
    exact (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hξ) _)
      (mul_pos (by norm_num) Real.pi_pos))).ne'
  have hv : F =ᵐ[volume] fun _ => (0:ℂ) :=
    (withDensity_ae_eq (by unfold spectralDensity; fun_prop) hd).mp hzero
  have hi : Integrable (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (Lp.memLp g.g).integrable_sq
  have hall : F = fun _ => (0 : ℂ) :=
    Measure.eq_of_ae_eq hv (continuous_fourierPositive hi) continuous_const
  have hn := congrFun hall 0
  simp only [F, g.fourier_sq_zero, one_ne_zero] at hn

/-- Under the manuscript's all-profiles condition the representing spectral vector is unique. -/
theorem IsVariationalConstant.existsUnique_rep {H G : ℝ} (hG : IsVariationalConstant H G)
    (g : UnitProfile) : ∃! f : spectralSpace H, RepresentsSquaredProfile H g f := by
  obtain ⟨f,hf⟩ := hG.1 g
  exact ⟨f,hf,fun k hk => hk.unique hf⟩

/-- Every realized value is at most the variational constant. -/
theorem IsVariationalConstant.profile_le {H G : ℝ} (hG : IsVariationalConstant H G)
    {g : UnitProfile} {f : spectralSpace H} (hf : RepresentsSquaredProfile H g f) :
    ‖f‖ - ‖g.dg‖^2 ≤ G := hG.2.1 ⟨g, f, hf, rfl⟩

/-- The manuscript's variational predicate specifies at most one real number. -/
theorem IsVariationalConstant.unique {H G G' : ℝ} (hG : IsVariationalConstant H G)
    (hG' : IsVariationalConstant H G') : G = G' := hG.2.unique hG'.2

end WXZ
