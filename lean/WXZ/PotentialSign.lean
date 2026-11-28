import WXZ.PotentialSphereData

/-! Mean zero and both signs for admissible real Schwartz potentials at nonpositive H. -/

noncomputable section
open MeasureTheory
namespace WXZ

/-- At nonpositive H the singular reciprocal weight forces every admissible potential
to have zero spatial mean. -/
theorem SchwartzPotentialRep.integral_eq_zero_of_nonpos {H : ℝ} (hH : H ≤ 0)
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) :
    (∫ x, V x) = 0 := by
  have hm : MemLp (angularSchwartz V) 2 (spectralMeasure (1-H)) :=
    (Lp.memLp v.val).ae_eq ((equivalent_spectral_ae _).mpr hv)
  have h := dual_memLp_zero_of_nonpos hH (angularSchwartz V).continuous hm
  simpa only [angularSchwartz_apply, fourierPositive, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, integral_complex_ofReal, Complex.ofReal_eq_zero] using h

/-- A nonzero admissible real Schwartz potential takes both positive and negative values
when H ≤ 0. -/
theorem SchwartzPotentialRep.takes_both_signs {H : ℝ} (hH : H ≤ 0)
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) (hne : V ≠ 0) :
    (∃ x, 0 < V x) ∧ (∃ y, V y < 0) := by
  have hm := hv.integral_eq_zero_of_nonpos hH
  have ha {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f) (hz : (∫ x, f x) = 0)
      (hn : ∀ x, 0 ≤ f x) : f = 0 :=
    Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hn hi).mp hz) hc continuous_const
  constructor
  · by_contra! h
    have hz : (fun x => -V x) = 0 := ha V.continuous.neg V.integrable.neg (by rw [integral_neg, hm, neg_zero])
      (fun x => neg_nonneg.mpr (h x))
    apply hne
    ext x
    simpa using congrFun hz x
  · by_contra! h
    have hz := ha V.continuous V.integrable hm h
    apply hne
    ext x
    exact congrFun hz x

end WXZ
