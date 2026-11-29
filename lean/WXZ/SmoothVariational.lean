import WXZ.SmoothSpectrum
import WXZ.VariationalProfileTheorem

/-! The one-dimensional variational normalization on the smooth side of
the paper, expressed in its angular-frequency Hilbert space. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace WXZ

/-- Every unit H¹ profile has its squared Fourier transform in the completed
real noise space. A constant plus a linear gradient cost bounds its energy. -/
theorem smooth_unit_profile_energy {H : ℝ} (hlo : 1/2 ≤ H) (hhi : H < 1) (g : UnitProfile) :
    ∃ f : spectralSpace H, RepresentsSquaredProfile H g f ∧
      ‖f‖^2 ≤ 2 * (∫ ξ : ℝ, |ξ|^(1-2*H)/(1+ξ^2)) + 2*‖g.dg‖ := by
  let F := fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ))
  obtain ⟨φ,hφ,hg,hd⟩ := weakH1_testApprox_real g.g g.dg g.weak_derivative
  have hsup := ae_sq_le_of_profile_approx g.g g.dg φ hφ hg hd
  obtain ⟨hf₁,_,hf₂,_,_,_⟩ := profileSquare_integrability g.g g.dg hsup
  have h₁ := Complex.ofRealCLM.integrable_comp hf₁
  have h₂ := Complex.ofRealCLM.comp_memLp' hf₂
  have hsq : Integrable (fun ξ => ‖F ξ‖^2) := integrable_fourierPositive_sq h₁ h₂
  have hmass : (∫ x, (g.g x)^2) = 1 := by
    rw [← show ‖g.g‖^2 = ∫ x, (g.g x)^2 by rw [← real_inner_self_eq_norm_sq,L2.inner_def]; simp [sq],
      g.normalized,one_pow]
  have hF (ξ : ℝ) : ‖F ξ‖ ≤ 1 := by
    apply (norm_integral_le_integral_norm _).trans_eq
    rw [← hmass]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g.g x))]
  let d := (2*π)⁻¹
  obtain ⟨hm,hest⟩ := smooth_bounded_multiplier_energy hlo hhi (continuous_fourierPositive h₁).measurable hF hsq
  let := spectralMeasure_temperate_lt_one hhi
  let := spectralMeasure_finiteOnCompacts_lt_one hhi
  have hmem : hm.toLp F ∈ spectralSpace H := by
    apply mem_spectralSpace_of_hermitian
    filter_upwards [hm.coeFn_toLp,hm.coeFn_toLp.comp_tendsto
      (spectral_neg_preserving H).quasiMeasurePreserving.tendsto_ae] with ξ hx hy
    exact hy.trans ((fourierPositive_real_hermitian _ ξ).trans (congrArg (starRingEnd ℂ) hx.symm))
  let f : spectralSpace H := ⟨_,hmem⟩
  have hrep : RepresentsSquaredProfile H g f := hm.coeFn_toLp
  refine ⟨f,hrep,?_⟩
  rw [hrep.norm_sq_integral]
  apply hest.trans (add_le_add_right _ _)
  have hpl := fourierPositive_plancherel h₁ h₂
  change (∫ x, ‖((g.g x^2:ℝ):ℂ)‖^2) = d*∫ ξ, ‖F ξ‖^2 at hpl
  change d*(∫ ξ, ‖F ξ‖^2) ≤ 2*‖g.dg‖
  rw [← hpl]
  have hs := integral_mono_ae hf₂.integrable_sq (hf₁.const_mul (2*‖g.dg‖))
    (hsup.mono fun x hx => by
      rw [g.normalized,mul_one,sq_abs] at hx
      dsimp; nlinarith [mul_nonneg (sq_nonneg (g.g x)) (sub_nonneg.mpr hx)])
  simpa [Real.norm_eq_abs,integral_const_mul,hmass] using hs


/-- The spectral variational functional with the half-gradient cost of
BCC22 (1.7). The optimization is over every unit weak H¹ profile. -/
def halfGradientSpectralValues (H : ℝ) : Set ℝ :=
  Set.range fun g : UnitProfile =>
    sqrt (∫ ξ, ‖fourierPositive (fun x => ((g.g x^2:ℝ):ℂ)) ξ‖^2 ∂spectralMeasure H) - ‖g.dg‖^2/2

private theorem smooth_variational_lub {H : ℝ} (hl : 1/2 ≤ H) (hu : H<1) :
    IsLUB (variationalPayoffs H 1) (variationalSupremum H 1) := by
  obtain ⟨g⟩ := unitProfile_nonempty
  obtain ⟨f,hf,_⟩ := smooth_unit_profile_energy hl hu g
  refine isLUB_csSup (show (variationalPayoffs H 1).Nonempty from ⟨_,g,f,hf,rfl⟩) ?_
  refine ⟨2+∫ ξ, lowWeight H ξ,?_⟩
  rintro _ ⟨k,v,hv,rfl⟩
  obtain ⟨w,hw,hb⟩ := smooth_unit_profile_energy hl hu k
  rw [hv.unique hw,one_mul]
  change ‖w‖^2 ≤ 2*(∫ ξ, lowWeight H ξ)+2*‖k.dg‖ at hb
  nlinarith [sq_nonneg (‖w‖-1),sq_nonneg (‖k.dg‖-1/2)]

/-- The same positive variational constant controls every positive coupling
on both sides of the white-noise endpoint. -/
theorem variationalConstant_positive_scaling_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1) :
    0 < variationalSupremum H 1 ∧ IsVariationalConstant H (variationalSupremum H 1) ∧
    ∀ κ : ℝ, 0 < κ → variationalSupremum H κ = κ^(2/(1+H)) * variationalSupremum H 1 := by
  rcases lt_or_ge H (1/2) with h | h
  · exact variationalConstant_positive_scaling hl h
  apply variationalSupremum_of_lub hl _ (smooth_variational_lub h hu)
  intro g
  obtain ⟨f,hf,_⟩ := smooth_unit_profile_energy h hu g
  exact ⟨f,hf⟩

/-- Spatial dilation converts the half-gradient cost into the WXZ cost on
the smooth side, with the exact power of two and no representation premise. -/
theorem smooth_half_gradient_normalization {H : ℝ} (hl : 1/2 ≤ H) (hu : H<1) :
    sSup (halfGradientSpectralValues H) = (2:ℝ)^((1-H)/(1+H))*variationalSupremum H 1 := by
  let s := (2:ℝ)^(1/(1+H))
  let b := (2:ℝ)^((1-H)/(1+H))
  have hs : 0<s := rpow_pos_of_pos (by norm_num) _
  have hb : 0<b := rpow_pos_of_pos (by norm_num) _
  have hs₁ : s^(1-H) = b := by dsimp [s,b]; rw [←rpow_mul (by norm_num : (0:ℝ)≤2)]; congr 1; ring
  have hden : 1+H ≠ 0 := by linarith
  have hs₂ : s^2 = 2*b := by
    dsimp [s,b]; rw [← rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      show 1/(1+H)*(2:ℕ) = (1-H)/(1+H)+1 by push_cast; field_simp; ring,
      rpow_add_one (by norm_num : (2:ℝ)≠0),mul_comm]
  have hdil (g : UnitProfile) {f : spectralSpace H} (hf : RepresentsSquaredProfile H g f) :
      sqrt (∫ ξ, ‖fourierPositive (fun x => ((((g.dilate hs).g x)^2:ℝ):ℂ)) ξ‖^2 ∂spectralMeasure H)
        - ‖(g.dilate hs).dg‖^2/2 = b*(1*‖f‖-‖g.dg‖^2) := by
    obtain ⟨v,hv,_⟩ := smooth_unit_profile_energy hl hu (g.dilate hs)
    rw [← hv.norm_sq_integral,sqrt_sq (norm_nonneg _),hf.norm_eq_of_positive_dilate hs
      (g.dilate_g_ae hs) hv,g.dilate_dg_norm_sq hs,hs₁,hs₂]; ring
  have hset : halfGradientSpectralValues H = (fun y : ℝ => b*y) '' variationalPayoffs H 1 := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨g,rfl⟩ := UnitProfile.dilate_surjective hs k
      obtain ⟨f,hf,_⟩ := smooth_unit_profile_energy hl hu g
      exact ⟨_,⟨g,f,hf,rfl⟩,(hdil g hf).symm⟩
    · rintro ⟨_,⟨g,f,hf,rfl⟩,rfl⟩
      exact ⟨g.dilate hs,hdil g hf⟩
  rw [hset]
  have h := (smooth_variational_lub hl hu).mul_left hb.le
  exact h.csSup_eq h.nonempty

/-- At H=1/2 the covariance energy of the squared weak profile is exactly
its physical fourth-power integral, in the manuscript Fourier convention. -/
theorem white_profile_energy (g : UnitProfile) :
    (∫ ξ, ‖fourierPositive (fun x => ((g.g x^2:ℝ):ℂ)) ξ‖^2 ∂spectralMeasure (1/2)) =
      ∫ x, (g.g x)^4 := by
  obtain ⟨φ,hφ,hg,hd⟩ := weakH1_testApprox_real g.g g.dg g.weak_derivative
  obtain ⟨hf₁,_,hf₂,_,_,_⟩ := profileSquare_integrability g.g g.dg
    (ae_sq_le_of_profile_approx g.g g.dg φ hφ hg hd)
  have h := fourierPositive_plancherel (Complex.ofRealCLM.integrable_comp hf₁)
    (Complex.ofRealCLM.comp_memLp' hf₂)
  rw [spectralMeasure_white,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,one_div]
  refine h.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  change ‖((g.g x^2:ℝ):ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,←pow_mul]

theorem white_half_gradient_normalization :
    sSup (Set.range fun g : UnitProfile => sqrt (∫ x, (g.g x)^4)-‖g.dg‖^2/2) =
      (2:ℝ)^(1/3:ℝ)*variationalSupremum (1/2) 1 := by
  have h := smooth_half_gradient_normalization (H := 1/2) le_rfl (by norm_num)
  simpa only [halfGradientSpectralValues,white_profile_energy,
    show (1-(1/2:ℝ))/(1+1/2) = 1/3 by norm_num] using h

end WXZ
