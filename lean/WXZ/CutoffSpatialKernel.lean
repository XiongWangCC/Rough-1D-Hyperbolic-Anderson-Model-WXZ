import WXZ.ProfileFrequencyInterpolation
import WXZ.StoppedSelfEnergy
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Finite-band occupation energy in physical and spectral variables (Lemma 3.4). -/
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform ComplexConjugate ENNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
def finiteBandDensity (H R : ℝ) : ℝ → ℂ :=
  (Icc (-R) R).indicator fun ξ => (spectralDensity H ξ : ℂ)
def finiteBandKernel (H R : ℝ) := fourierPositive (finiteBandDensity H R)

theorem finiteBandDensity_integrable {H : ℝ} (hH : H < cap) (R : ℝ) : Integrable (finiteBandDensity H R) := by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact (spectralDensity_integrableOn_Icc (hH.trans_le Fact.out) (-R) R).ofReal

theorem finiteBandKernel_continuous {H : ℝ} (hH : H < cap) (R : ℝ) : Continuous (finiteBandKernel H R) :=
  continuous_fourierPositive (finiteBandDensity_integrable hH R)

theorem finiteBandKernel_zero_at_infty (H R : ℝ) : Tendsto (finiteBandKernel H R) (cocompact ℝ) (𝓝 0) := by
  let c : ℝ := (-2*Real.pi)⁻¹
  let e := Homeomorph.mulLeft₀ c (show c ≠ 0 by dsimp [c]; positivity)
  have h : Tendsto e (cocompact ℝ) (cocompact ℝ) := e.map_cocompact.le
  refine ((Real.zero_at_infty_fourier (finiteBandDensity H R)).comp h).congr (fun x => ?_)
  change 𝓕 (finiteBandDensity H R) (c*x) = fourierPositive _ x
  rw [fourierPositive, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [show -2*Real.pi*y*(c*x)=x*y by dsimp [c]; field_simp [Real.pi_ne_zero],smul_eq_mul]

private theorem finiteBandDensity_neg (H R ξ : ℝ) : finiteBandDensity H R (-ξ) = finiteBandDensity H R ξ := by
  have hh : -ξ ∈ Icc (-R) R ↔ ξ ∈ Icc (-R) R := by simp [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  by_cases h : ξ ∈ Icc (-R) R <;> simp [finiteBandDensity,h,hh,spectralDensity]

private theorem finiteBandDensity_conj (H R ξ : ℝ) : starRingEnd ℂ (finiteBandDensity H R ξ) = finiteBandDensity H R ξ := by
  by_cases h : ξ ∈ Icc (-R) R <;> simp [finiteBandDensity,h]

theorem finiteBandKernel_real (H R x : ℝ) : (finiteBandKernel H R x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold finiteBandKernel fourierPositive
  rw [← integral_conj]
  let f := fun ξ : ℝ => Complex.exp ((x*ξ:ℝ)*Complex.I) * finiteBandDensity H R ξ
  change _ = ∫ ξ, f ξ
  rw [← integral_neg_eq_self f volume]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [f,finiteBandDensity_neg,finiteBandDensity_conj,← Complex.exp_conj]

theorem finiteBandKernel_eq_phase_integral {H : ℝ} (hH : H < cap) (R x : ℝ) :
    finiteBandKernel H R x = ∫ ξ in Ioc (-R) R, angularPhase ξ x ∂spectralMeasure H := by
  rw [spectralMeasure, restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul
      (spectralDensity_measurable H).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold finiteBandKernel fourierPositive finiteBandDensity
  simp_rw [← Set.indicator_mul_right (Icc (-R) R)
    (fun ξ : ℝ => Complex.exp ((x * ξ : ℝ) * Complex.I)) (fun ξ => (spectralDensity H ξ : ℂ))]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), Complex.real_smul]
  simp only [angularPhase, mul_comm x ξ, mul_comm (Complex.exp _) (spectralDensity H ξ : ℂ)]

/-- Energy of one finite measure before passing to its translation orbit. -/
def bandEnergy (H R : ℝ) (η : Measure ℝ) : ℝ :=
  ∫ ξ in Ioc (-R) R, ‖charFun η ξ‖ ^ 2 ∂spectralMeasure H

theorem bandEnergy_nonneg (H R : ℝ) (η : Measure ℝ) : 0 ≤ bandEnergy H R η :=
  integral_nonneg fun _ => sq_nonneg _

theorem bandEnergy_translate (H R : ℝ) (η : Measure ℝ) (y : ℝ) :
    bandEnergy H R (η.map (· + y)) = bandEnergy H R η := by
  unfold bandEnergy
  simp_rw [charFun_map_add_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem bandEnergy_le_mass_sq {H : ℝ} (hH : H < cap) (R : ℝ) (η : Measure ℝ) :
    bandEnergy H R η ≤ ((spectralMeasure H).restrict (Ioc (-R) R)).real univ * η.real univ ^ 2 := by
  let ν := (spectralMeasure H).restrict (Ioc (-R) R)
  have : IsFiniteMeasure ν := BrownianModel.finite_spectral_restriction hH measurableSet_Ioc Ioc_subset_Icc_self
  change (∫ ξ, ‖charFun η ξ‖ ^ 2 ∂ν) ≤ _
  calc
    _ ≤ ∫ _, η.real univ ^ 2 ∂ν := integral_mono_of_nonneg
      (.of_forall fun _ => sq_nonneg _) (integrable_const _) (.of_forall fun ξ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) _)
    _ = _ := by simp [ν, smul_eq_mul]

private theorem phase_difference (ξ x y : ℝ) :
    angularPhase ξ (x - y) = angularPhase ξ x * conj (angularPhase ξ y) := by
  unfold angularPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

private theorem charFun_eq_integral_phase (η : Measure ℝ) (ξ : ℝ) :
    charFun η ξ = ∫ x, angularPhase ξ x ∂η := by simp [charFun_apply_real, angularPhase]

/-- Fourier energy against a finite spectral measure is the pair interaction
of its characteristic function. Both measures may be non-normalized. -/
theorem charFun_energy_eq_pair (ν η : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    ((∫ ξ, ‖charFun η ξ‖^2 ∂ν : ℝ) : ℂ) =
      ∫ z : ℝ × ℝ, charFun ν (z.1-z.2) ∂η.prod η := by
  let f := fun (ξ : ℝ) (z : ℝ × ℝ) => angularPhase ξ (z.1-z.2)
  have hf : Integrable (Function.uncurry f) (ν.prod (η.prod η)) := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold f Function.uncurry angularPhase
      fun_prop
    · exact .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have pair (ξ : ℝ) : (∫ z, f ξ z ∂η.prod η) = ((‖charFun η ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [f, phase_difference]
    rw [integral_prod_mul (angularPhase ξ) (fun y => conj (angularPhase ξ y)), integral_conj,
      ← charFun_eq_integral_phase, RCLike.mul_conj]
    push_cast
    rfl
  rw [← integral_complex_ofReal]
  simp_rw [← pair]
  rw [integral_integral_swap hf]
  apply integral_congr_ae (.of_forall fun z => ?_)
  simp only [f,charFun_eq_integral_phase,angularPhase,mul_comm]

/-- The quadratic interaction on the orbit uses the real-valued finite-band kernel. -/
theorem bandEnergy_eq_spatial {H : ℝ} (hH : H < cap) (R : ℝ) (η : Measure ℝ) [IsFiniteMeasure η] :
    (bandEnergy H R η : ℂ) = ∫ z : ℝ × ℝ, finiteBandKernel H R (z.1-z.2) ∂η.prod η := by
  let ν := (spectralMeasure H).restrict (Ioc (-R) R)
  have : IsFiniteMeasure ν := BrownianModel.finite_spectral_restriction hH measurableSet_Ioc Ioc_subset_Icc_self
  change ((∫ ξ, ‖charFun η ξ‖^2 ∂ν : ℝ) : ℂ) = _
  rw [charFun_energy_eq_pair]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [finiteBandKernel_eq_phase_integral hH R, charFun_eq_integral_phase]
  simp only [ν,angularPhase,mul_comm]

namespace Occupation

/-- The empirical occupation measure of a path, normalized by elapsed time. -/
def normalizedMeasure (p : ℝ → ℝ) (t : ℝ) := ENNReal.ofReal t⁻¹ • occupationMeasure p t

theorem normalizedMeasure_probability {p : ℝ → ℝ} (hp : Measurable p) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (normalizedMeasure p t) := by
  constructor
  simp [normalizedMeasure, occupationMeasure, Measure.map_apply hp MeasurableSet.univ,
    Measure.restrict_apply, Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ht.ne']

theorem charFun_normalizedMeasure {p : ℝ → ℝ} (hp : Measurable p) {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    charFun (normalizedMeasure p t) ξ = (t⁻¹ : ℝ) • multiplier p t ξ := by
  rw [charFun_eq_integral_phase, normalizedMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), multiplier_eq_fourier hp ht.le]
  rfl

end Occupation

/-- Equation (FRXR) for the prescribed Brownian path at every positive time. -/
theorem BrownianModel.normalizedOccupation_sqrt_energy {H R t : ℝ} (hH : H < cap)
    (hR : 0 ≤ R) (ht : 0 < t) (i : Fin 2) (ω : BrownianModel.Sample) :
    Real.sqrt (bandEnergy H R (Occupation.normalizedMeasure (BrownianModel.realPath i ω) t)) =
      t⁻¹ * Real.sqrt (BrownianModel.selfCutoff H R t i ω) := by
  have hp : Measurable (BrownianModel.realPath i ω) :=
    ((ProbabilityTheory.continuous_brownian (ω (.inl i))).comp continuous_real_toNNReal).measurable
  rw [bandEnergy, BrownianModel.selfCutoff_eq_band_norm hH hR]
  simp_rw [Occupation.charFun_normalizedMeasure hp ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht), mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ht.le)]

end WXZ
