import WXZ.RandomField
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! WXZ equation (exp_norm) on the prescribed Gaussian probability space. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {H : ℝ}

theorem SpatialGaussianField.hasLaw_component (W : SpatialGaussianField H P)
    (h : spectralSpace H) :
    HasLaw (W.sample h) (gaussianReal 0 (‖h‖₊ ^ 2)) P := by
  refine ⟨(W.measurable h).aemeasurable, ?_⟩
  rw [(W.gaussian.hasGaussianLaw_eval h).map_eq_gaussianReal, W.centered,
    variance_of_integral_eq_zero (W.measurable h).aemeasurable (W.centered h)]
  have hv : (∫ ω, W.sample h ω ^ 2 ∂P) = ‖h‖ ^ 2 := by
    simpa [pow_two, real_inner_self_eq_norm_sq] using W.secondMoment h h
  rw [hv]
  congr 1
  ext
  simp

def wickExponential (W : SpatialGaussianField H P) (h : spectralSpace H) (ω : Ω) : ℝ :=
  exp (W.sample h ω - ‖h‖ ^ 2 / 2)

theorem wickExponential_moment (W : SpatialGaussianField H P) (h : spectralSpace H) (q : ℝ) :
    (∫ ω, wickExponential W h ω ^ q ∂P) = exp (q * (q - 1) * ‖h‖ ^ 2 / 2) := by
  have hpoint ω : wickExponential W h ω ^ q =
      exp (q * W.sample h ω) * exp (-q * ‖h‖ ^ 2 / 2) := by
    rw [wickExponential, ← exp_mul, ← exp_add]
    congr 1
    ring
  simp_rw [hpoint]
  rw [integral_mul_const]
  change mgf (W.sample h) P q * _ = _
  rw [mgf_gaussianReal (W.hasLaw_component h), ← exp_add]
  congr 1
  push_cast
  ring

theorem wickExponential_lpNorm (W : SpatialGaussianField H P) (h : spectralSpace H)
    {q : ℝ≥0} (hq : 0 < q) :
    lpNorm (wickExponential W h) q P = exp (((q : ℝ) - 1) * ‖h‖ ^ 2 / 2) := by
  have hm : Measurable (wickExponential W h) :=
    (Real.measurable_exp.comp ((W.measurable h).sub measurable_const))
  rw [lpNorm_nnreal_eq_integral_norm_rpow hq.ne' hm.aestronglyMeasurable]
  have hnorm (ω : Ω) : ‖wickExponential W h ω‖ = wickExponential W h ω :=
    Real.norm_of_nonneg (exp_pos _).le
  simp_rw [hnorm]
  rw [wickExponential_moment, ← exp_mul]
  congr 1
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
end WXZ
