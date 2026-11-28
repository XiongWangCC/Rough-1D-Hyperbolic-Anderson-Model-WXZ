import WXZ.MehlerChaosHypercontractivity
import MarkovSemigroups.Instances.WorkInProgress.EuclideanHypercontractive

/-! Nelson's critical Mehler contraction on the standard Gaussian product and
its transfer to Wiener–Itô integrals of the given spatial isonormal field. -/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace WXZ

/-- Nelson's critical Mehler contraction, in all finite dimensions and for every real
exponent `p ≥ 2`. The endpoint is the identity operator. -/
theorem standardMehlerL2Bound_critical {p : ℝ} (hp : 2 ≤ p) :
    StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p) := by
  obtain rfl | hp' := eq_or_lt_of_le hp
  · intro d f _ _
    have he : standardCoordinateMehler d (Real.sqrt ((2:ℝ)-1))⁻¹ f = f := by
      funext x
      rw [show (Real.sqrt ((2:ℝ)-1))⁻¹ = 1 by norm_num]
      simp [standardCoordinateMehler]
    rw [he]
    norm_num
  · let t := Real.log (Real.sqrt (p-1))
    have hu : 1 < Real.sqrt (p-1) := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (1:ℝ)) (by linarith : 1 < p-1)
    have ht : 0 < t := Real.log_pos hu
    have hpos : 0 < Real.sqrt (p-1) := zero_lt_one.trans hu
    have he : Real.exp t = Real.sqrt (p-1) := Real.exp_log hpos
    have hneg : Real.exp (-t) = (Real.sqrt (p-1))⁻¹ := by rw [Real.exp_neg, he]
    have he2 : Real.exp (2*t) = p-1 := by
      rw [two_mul, Real.exp_add, he, Real.mul_self_sqrt (by linarith)]
    have hs : Real.exp (-2*t) = ((Real.sqrt (p-1))⁻¹)^2 := by
      rw [show -2*t = (-t)+(-t) by ring, Real.exp_add, hneg, pow_two]
    intro d F _ hF
    let f : Lp ℝ 2 (GaussianFin.γFin d) := hF.toLp F
    have hrep : (f : (Fin d → ℝ) → ℝ) =ᵐ[GaussianFin.γFin d] F := hF.coeFn_toLp
    have hF₂ : MemLp (f : (Fin d → ℝ) → ℝ) (ENNReal.ofReal 2) (GaussianFin.γFin d) := by
      rw [show ENNReal.ofReal 2 = (2:ℝ≥0∞) by norm_num]
      exact Lp.memLp f
    have hb := (GaussianFin.stdGaussianFin_isHypercontractive d).2
      2 p t (by norm_num) hp'.le ht
      (by rw [show (2:ℝ)*1*t = 2*t by ring, he2]; linarith) f hF₂
    change eLpNorm (GaussianFin.ouSemigroupFinLp t f : (Fin d → ℝ) → ℝ) (ENNReal.ofReal p) (GaussianFin.γFin d) ≤
      eLpNorm (f : (Fin d → ℝ) → ℝ) (ENNReal.ofReal 2) (GaussianFin.γFin d) at hb
    have hout := (GaussianFin.ouSemigroupFinLp_coeFn_ae (n := d) t ht.le f).trans
      (GaussianFin.ouSemigroupFin_ae_eq_of_aeEq t ht.le hrep)
    have heq : GaussianFin.ouSemigroupFin t F = standardCoordinateMehler d (Real.sqrt (p-1))⁻¹ F := by
      funext x
      change (∫ y, F (fun i => Real.exp (-t) * x i + Real.sqrt (1-Real.exp (-2*t))*y i)
        ∂standardCoordinateLaw d) = _
      rw [hneg, hs]
      rfl
    rw [eLpNorm_congr_ae hout, heq, eLpNorm_congr_ae hrep] at hb
    simpa only [show ENNReal.ofReal 2 = (2:ℝ≥0∞) by norm_num] using! hb

/-- The sharp real-exponent hypercontractive estimate for every Wiener–Itô integral of
the spatial field, including order zero. -/
theorem spectralWienerIto_hypercontractivity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ} (W : SpatialGaussianField H P)
    (hhi : H < 1/2) {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (f : symmetricSpectralPower H n) :
    MemLp (spectralWienerIto W hhi n f : Ω → ℝ) (ENNReal.ofReal p) P ∧
      lpNorm (spectralWienerIto W hhi n f : Ω → ℝ) (ENNReal.ofReal p) P ≤
        (p-1)^((n:ℝ)/2) * Real.sqrt n.factorial * ‖f‖ :=
  spectralWienerIto_hypercontractivity_of_standardMehler W hhi hp (standardMehlerL2Bound_critical hp) n f

end WXZ
