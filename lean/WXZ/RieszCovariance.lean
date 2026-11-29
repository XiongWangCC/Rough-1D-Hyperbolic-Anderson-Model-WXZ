import WXZ.SmoothVariational
import WXZ.BandConfiguration

/-! The positive physical Riesz covariance in the WXZ angular-frequency
convention. We mix centered Gaussian measures of variance 2s with the
Mellin weight s^(a-1), a = 1-H. All mixture interchanges use Tonelli. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
namespace WXZ
namespace Riesz

private abbrev halfLine : Measure ℝ := volume.restrict (Ioi 0)

private theorem lintegral_of_positive_integral {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : (∫ s in Ioi 0, f s) = c) (hp : ∀ s : ℝ, 0 < s → 0 ≤ f s) :
    ∫⁻ s, ENNReal.ofReal (f s) ∂halfLine = ENNReal.ofReal c := by
  have hf : Integrable f halfLine := by
    by_contra hh
    exact hc.ne' (h.symm.trans (integral_undef hh))
  exact (ofReal_integral_eq_lintegral_ofReal hf
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => hp s hs)).symm.trans (congrArg _ h)

private theorem gamma_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ s, ENNReal.ofReal (s^(a-1) * exp (-(b*s))) ∂halfLine) =
      ENNReal.ofReal ((1/b)^a * Gamma a) :=
  lintegral_of_positive_integral (by positivity) (integral_rpow_mul_exp_neg_mul_Ioi ha hb)
    fun s hs => by positivity

private theorem inverse_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Ioi (0:ℝ), s^(-a-1)*exp (-b/s)) = (1/b)^a * Gamma a := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hb,
    ← integral_comp_rpow_Ioi (fun u : ℝ => u^(a-1)*exp (-(b*u))) (by norm_num : (-1:ℝ)≠0)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [smul_eq_mul,abs_neg,abs_one,one_mul,rpow_neg_one,inv_rpow hs.le]
  rw [← rpow_neg hs.le,← mul_assoc,← rpow_add hs]
  congr 1
  · congr 1; ring
  · congr 1; ring

private def spectralFactor (a : ℝ) := 4^(1/2-a)*Gamma (1/2-a)/(2*sqrt π)

private def gaussianWeight (s ξ : ℝ) :=
  (2*sqrt π)⁻¹*s^(-(1/2):ℝ)*exp (-(ξ^2/4)/s)

private theorem gaussianWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (ξ : ℝ) :
    0 ≤ gaussianWeight s ξ := by unfold gaussianWeight; positivity

private theorem physical_mix {a z : ℝ} (ha : 0 < a) (hz : z ≠ 0) :
    (∫⁻ s, ENNReal.ofReal (s^(a-1) * exp (-(s*z^2))) ∂halfLine) =
      ENNReal.ofReal (Gamma a * |z|^(-2*a)) := by
  simp_rw [mul_comm _ (z^2)]
  rw [gamma_mix ha (sq_pos_of_ne_zero hz)]
  congr 1
  rw [one_div,inv_rpow (sq_nonneg _),← rpow_neg (sq_nonneg _),← sq_abs z,
    ← rpow_natCast_mul (abs_nonneg z)]
  push_cast
  ring_nf

private theorem spectral_mix {a ξ : ℝ} (ha : a < 1/2) (hξ : ξ ≠ 0) :
    (∫⁻ s, ENNReal.ofReal (s^(a-1)*gaussianWeight s ξ) ∂halfLine) =
      ENNReal.ofReal (spectralFactor a * |ξ|^(2*a-1)) := by
  have hb : 0 < ξ^2/4 := by positivity
  have hd : 0 < 1/2-a := by linarith
  apply lintegral_of_positive_integral (by unfold spectralFactor; positivity) _
    (fun s hs => mul_nonneg (rpow_nonneg hs.le _) (gaussianWeight_nonneg hs.le _))
  calc
    _ = (2*sqrt π)⁻¹*∫ s in Ioi (0:ℝ), s^(-(1/2-a)-1)*exp (-(ξ^2/4)/s) := by
      rw [← integral_const_mul]; apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have he : s^(a-1)*s^(-(1/2):ℝ) = s^(-(1/2-a)-1) := by rw [← rpow_add hs]; congr 1; ring
      unfold gaussianWeight; dsimp only; rw [← he]; ring
    _ = _ := by
      rw [inverse_gamma hd hb,one_div_div,div_rpow (by norm_num : (0:ℝ)≤4) (sq_nonneg _),
        ← sq_abs ξ,← rpow_natCast_mul (abs_nonneg ξ)]
      have he : 2*a-1 = -(2*(1/2-a)) := by ring
      unfold spectralFactor
      rw [he, rpow_neg (abs_nonneg ξ)]
      push_cast
      ring

private theorem gaussian_energy (η : Measure ℝ) [IsFiniteMeasure η] {s : ℝ} (hs : 0 < s) :
    (∫⁻ ξ, ENNReal.ofReal (gaussianWeight s ξ) * ENNReal.ofReal (‖charFun η ξ‖^2)) =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (exp (-(s*(z.1-z.2)^2))) ∂η.prod η := by
  let v : ℝ≥0 := ⟨2*s,by positivity⟩
  let ν := gaussianReal 0 v
  have hcoe : (v:ℝ) = 2*s := rfl
  have hv : v ≠ 0 := fun he => (by positivity : 2*s ≠ 0) (hcoe.symm.trans (by simp [he]))
  have density (ξ : ℝ) : gaussianPDFReal 0 v ξ = gaussianWeight s ξ := by
    have hroot : sqrt (2*π*(2*s)) = 2*sqrt π*sqrt s := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt pi_pos.le,sq_sqrt hs.le]; ring
    simp only [gaussianPDFReal,hcoe,gaussianWeight,sub_zero,hroot,rpow_neg hs.le,← sqrt_eq_rpow]
    rw [mul_inv_rev]; congr 1
    · ring
    · congr 1; ring
  have hg := charFun_energy_eq_pair ν η
  have eqr : (∫ ξ, ‖charFun η ξ‖^2 ∂ν) =
      ∫ z : ℝ × ℝ, exp (-(s*(z.1-z.2)^2)) ∂η.prod η := by
    apply Complex.ofReal_injective
    rw [hg,← integral_complex_ofReal]
    apply integral_congr_ae (.of_forall fun z => ?_)
    change charFun (gaussianReal 0 v) _ = ((exp _ : ℝ) : ℂ)
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    norm_cast
    push_cast
    simp [hcoe]
    ring
  have hν : Integrable (fun ξ => ‖charFun η ξ‖^2) ν :=
    (integrable_const (η.real univ ^ 2)).mono_nonneg (by fun_prop)
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun ξ => pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)
  have hη : Integrable (fun z : ℝ × ℝ => exp (-(s*(z.1-z.2)^2))) (η.prod η) :=
    (integrable_const 1).mono_nonneg (by fun_prop) (.of_forall fun _ => (exp_pos _).le)
      (.of_forall fun _ => exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (sq_nonneg _))))
  have eqn := congrArg ENNReal.ofReal eqr
  rw [ofReal_integral_eq_lintegral_ofReal hν (.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hη (.of_forall fun _ => (exp_pos _).le)] at eqn
  rw [← eqn]
  dsimp only [ν]
  rw [gaussianReal_of_var_ne_zero _ hv,lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop) (by fun_prop)]
  simp only [gaussianPDF,density,Pi.mul_apply]


private theorem mixed_energy {a : ℝ} (ha : 0 < a) (hb : a < 1/2)
    (η : Measure ℝ) [IsFiniteMeasure η] [NullSingletonClass η] :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (spectralFactor a * |ξ|^(2*a-1)) *
      ENNReal.ofReal (‖charFun η ξ‖^2)) =
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Gamma a * |z.1-z.2|^(-2*a)) ∂η.prod η := by
  let w := fun s : ℝ => ENNReal.ofReal (s^(a-1))
  let B := fun s ξ : ℝ => ENNReal.ofReal (gaussianWeight s ξ)
  let E := fun ξ : ℝ => ENNReal.ofReal (‖charFun η ξ‖^2)
  let k := fun (s : ℝ) (z : ℝ × ℝ) => ENNReal.ofReal (exp (-(s*(z.1-z.2)^2)))
  have hs : ∀ᵐ s ∂halfLine, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hdiag : ∀ᵐ z : ℝ × ℝ ∂η.prod η, z.1-z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst.sub measurable_snd) (measurableSet_singleton (0:ℝ)).compl)).mpr
    exact .of_forall fun x => (η.ae_ne x).mono fun y hy => sub_ne_zero.mpr hy.symm
  calc
    _ = ∫⁻ ξ : ℝ, ∫⁻ s, w s * (B s ξ * E ξ) ∂halfLine := by
      apply lintegral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with ξ hξ
      rw [← spectral_mix hb hξ,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae (hs.mono (fun s hs => ?_))
      dsimp only [w,B,E]
      rw [ENNReal.ofReal_mul (rpow_nonneg hs.le _), mul_assoc]
    _ = ∫⁻ s, w s * ∫⁻ ξ : ℝ, B s ξ * E ξ ∂volume ∂halfLine := by
      rw [lintegral_lintegral_swap (f := fun ξ s => w s * (B s ξ * E ξ)) (by
        dsimp [w,B,E,gaussianWeight,Function.uncurry]; fun_prop)]
      exact lintegral_congr fun s => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ s, w s * ∫⁻ z, k s z ∂η.prod η ∂halfLine := by
      apply lintegral_congr_ae
      exact hs.mono fun s h => congrArg (w s * ·) (gaussian_energy η h)
    _ = ∫⁻ z : ℝ × ℝ, ∫⁻ s, w s * k s z ∂halfLine ∂η.prod η := by
      have hswap := lintegral_lintegral_swap (μ := halfLine) (ν := η.prod η) (f := fun s z => w s * k s z) (by
        dsimp [w,k,Function.uncurry]; fun_prop)
      rw [← hswap]
      exact lintegral_congr fun s => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hdiag] with z hz
      rw [← physical_mix ha hz]
      apply lintegral_congr_ae (hs.mono (fun s hs => ?_))
      exact (ENNReal.ofReal_mul (rpow_nonneg hs.le _)).symm

/-- Physical covariance coefficient for the spectral density
|ξ|^(1-2H)/(2π), using angular frequencies. -/
def covarianceConstant (H : ℝ) :=
  Gamma (1-H) / (2^(2*H-1) * sqrt π * Gamma (H-1/2))

theorem covarianceConstant_pos {H : ℝ} (hl : 1/2 < H) (hu : H < 1) :
    0 < covarianceConstant H := by unfold covarianceConstant; positivity

private theorem constant_eq {a H : ℝ} (ha : a = 1-H) (hl : 1/2 < H) (hu : H < 1) :
    (spectralFactor a*(2*π))*covarianceConstant H = Gamma a := by
  subst a
  unfold spectralFactor covarianceConstant
  rw [show (1/2:ℝ)-(1-H) = H-1/2 by ring,
    show (4:ℝ)^(H-1/2) = 2^(2*H-1) by
      rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, ← rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ))]
      congr 1; push_cast; ring]
  have hs := sq_sqrt pi_pos.le
  have hg := Gamma_pos_of_pos (show 0 < H-1/2 by linarith)
  have hb : 0 < (2:ℝ)^(2*H-1) := by positivity
  generalize (2:ℝ)^(2*H-1) = b at hb ⊢
  generalize Gamma (H-1/2) = c at hg ⊢
  field_simp [hb.ne',hg.ne',(sqrt_pos.mpr pi_pos).ne']
  nlinarith [hs]

/-- Energy identity in extended nonnegative reals, including the possibility of
infinite energy for a diffuse finite measure. -/
theorem measure_energy {H : ℝ} (hl : 1/2 < H) (hu : H < 1)
    (η : Measure ℝ) [IsFiniteMeasure η] [NullSingletonClass η] :
    (∫⁻ ξ, ENNReal.ofReal (‖charFun η ξ‖^2) ∂spectralMeasure H) =
    ENNReal.ofReal (covarianceConstant H) *
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (|z.1-z.2|^(2*H-2)) ∂η.prod η := by
  let a := 1-H
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : a < 1/2 := by dsimp [a]; linarith
  have hD : 0 < spectralFactor a := by unfold spectralFactor; positivity
  let L := spectralFactor a * (2*π)
  have hL : 0 < L := by dsimp [L]; positivity
  have hd (ξ : ℝ) : spectralFactor a*|ξ|^(2*a-1) = L*spectralDensity H ξ := by
    dsimp [L,a,spectralDensity]
    rw [show 2*(1-H)-1 = 1-2*H by ring]
    field_simp
  have hg := mixed_energy ha hb η
  simp_rw [hd,ENNReal.ofReal_mul hL.le,mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hg
  have he : -2*a = 2*H-2 := by dsimp [a]; ring
  simp_rw [he, ENNReal.ofReal_mul (Gamma_pos_of_pos ha).le,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hg
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc, ← ENNReal.ofReal_mul hL.le, constant_eq (a := a) rfl hl hu]
  rw [spectralMeasure,lintegral_withDensity_eq_lintegral_mul₀ (by unfold spectralDensity; fun_prop) (by fun_prop)]
  exact hg

/-- Nonnegative physical Riesz interaction density for a unit H¹ profile. -/
def profileInteraction (H : ℝ) (g : UnitProfile) (z : ℝ × ℝ) :=
  (g.g z.1)^2 * (g.g z.2)^2 * |z.1-z.2|^(2*H-2)

/-- All weak unit H¹ profiles have finite physical Riesz energy, equal to
the weighted spectral energy with its explicit covariance coefficient. -/
theorem profile_energy {H : ℝ} (hl : 1/2 < H) (hu : H < 1) (g : UnitProfile) :
    Integrable (profileInteraction H g) ∧
    (∫ ξ, ‖fourierPositive (fun x => ((g.g x^2:ℝ):ℂ)) ξ‖^2 ∂spectralMeasure H) =
      covarianceConstant H * ∫ z, profileInteraction H g z := by
  let d := fun x : ℝ => ENNReal.ofReal (g.g x^2)
  have hd : Measurable d := ((Lp.stronglyMeasurable g.g).measurable.pow_const 2).ennreal_ofReal
  let η := profileMeasure 1 g
  have hη : η = volume.withDensity d := by simp [η,profileMeasure,d]
  haveI : IsFiniteMeasure η := by
    constructor
    rw [hη,withDensity_apply d MeasurableSet.univ,Measure.restrict_univ]
    have h := (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg (g.g x))).mp
      (Lp.memLp g.g).integrable_sq.hasFiniteIntegral
    exact h
  haveI : NullSingletonClass η := by rw [hη]; infer_instance
  let F := fourierPositive (fun x => ((g.g x^2:ℝ):ℂ))
  obtain ⟨f,hf,_⟩ := smooth_unit_profile_energy hl.le hu g
  have hF : Integrable (fun ξ => ‖F ξ‖^2) (spectralMeasure H) :=
    ((Lp.memLp f.val).integrable_norm_pow (by decide)).congr (hf.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
  have hχ (ξ : ℝ) : charFun η ξ = F ξ := by simp [η,profile_charFun zero_le_one,F]
  have he := measure_energy hl hu η
  simp_rw [hχ] at he
  have hphys :
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (|z.1-z.2|^(2*H-2)) ∂η.prod η) =
        ∫⁻ z, ENNReal.ofReal (profileInteraction H g z) := by
    rw [hη,prod_withDensity hd hd,lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
    apply lintegral_congr; intro z
    simp only [profileInteraction,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_mul (sq_nonneg _),d,Pi.mul_apply]
  rw [hphys,← ofReal_integral_eq_lintegral_ofReal hF (.of_forall fun _ => sq_nonneg _)] at he
  have hpos := covarianceConstant_pos hl hu
  have hfin : (∫⁻ z, ENNReal.ofReal (profileInteraction H g z)) < ∞ := by
    by_contra! hb
    rw [top_le_iff.mp hb, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at he
    exact ENNReal.ofReal_ne_top he
  have hnn (z : ℝ × ℝ) : 0 ≤ profileInteraction H g z := by unfold profileInteraction; positivity
  have hint : Integrable (profileInteraction H g) :=
    ⟨(show Measurable (profileInteraction H g) by unfold profileInteraction; fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).mpr hfin⟩
  refine ⟨hint,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),← ENNReal.ofReal_mul hpos.le] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hpos.le (integral_nonneg hnn))).mp he

/-- BCC22's physical half-gradient variational problem on the Riesz branch,
with the same unit profiles and the WXZ angular-frequency constant. -/
theorem half_gradient_normalization {H : ℝ} (hl : 1/2 < H) (hu : H < 1) :
    sSup (Set.range fun g : UnitProfile =>
      sqrt (covarianceConstant H * ∫ z, profileInteraction H g z) - ‖g.dg‖^2/2) =
      (2:ℝ)^((1-H)/(1+H))*variationalSupremum H 1 := by
  have h := smooth_half_gradient_normalization hl.le hu
  unfold halfGradientSpectralValues at h
  simpa only [(profile_energy hl hu _).2] using h

end Riesz
end WXZ
