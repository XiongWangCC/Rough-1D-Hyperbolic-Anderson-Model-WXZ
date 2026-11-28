import WXZ.WaveSpectralTests

/-! The deterministic obstruction in the product measure of the noise, including the endpoint. -/
noncomputable section
open MeasureTheory
namespace WXZ.SecondChaos

theorem continuous_symmetricCoefficient (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => symmetricCoefficient t p.1 p.2) := by
  unfold symmetricCoefficient orderedKernel
  fun_prop

theorem spectral_energy_eq_top {H t : ℝ} (ht : 0 < t) (hH : H ≤ -(1/4 : ℝ)) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (symmetricCoefficient t p.1 p.2 ^ 2)
      ∂(spectralMeasure H).prod (spectralMeasure H)) = ⊤ := by
  have hf : Measurable (fun a => ENNReal.ofReal (spectralDensity H a)) :=
    (ENNReal.continuous_ofReal.comp (continuous_spectralDensity (by linarith : H < 1/2))).measurable
  have hg : Continuous (fun p : ℝ × ℝ => ENNReal.ofReal (symmetricCoefficient t p.1 p.2 ^ 2)) := ENNReal.continuous_ofReal.comp ((continuous_symmetricCoefficient t).pow 2)
  have hd : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (spectralDensity H z.1) * ENNReal.ofReal (spectralDensity H z.2)) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [spectralMeasure, prod_withDensity hf hf,
    lintegral_withDensity_eq_lintegral_mul _ hd hg.measurable,
    ← symmetricCoefficient_energy_eq_top ht hH]
  apply lintegral_congr
  intro p
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (spectralDensity_nonneg _ _),
    ← ENNReal.ofReal_mul (mul_nonneg (spectralDensity_nonneg _ _) (spectralDensity_nonneg _ _))]
  congr 1
  unfold spectralDensity
  ring

theorem not_memLp_symmetricCoefficient {H t : ℝ} (ht : 0 < t) (hH : H ≤ -(1/4 : ℝ)) :
    ¬MemLp (fun p : ℝ × ℝ => symmetricCoefficient t p.1 p.2) 2
      ((spectralMeasure H).prod (spectralMeasure H)) := by
  intro hm
  have hfin := hm.integrable_sq.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hfin
  simp only [Real.enorm_eq_ofReal (sq_nonneg _), spectral_energy_eq_top ht hH] at hfin
  exact (lt_irrefl _ hfin)

end WXZ.SecondChaos

namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
  {T : ENNReal} {u : SquareIntegrableField P}

/-- Only one positive interior time and an a.e. identification with any
square-integrable representative are needed for the contradiction. -/
theorem no_solution_of_second_spectral_identification (hH : H ≤ -(1/4 : ℝ))
    (hT : 0 < T)
    (identify : IsSkorokhodSolutionOn T W δ u → ∀ t : ℝ, 0 < t → ENNReal.ofReal t < T →
      ∃ f : Lp ℝ 2 ((spectralMeasure H).prod (spectralMeasure H)),
        ⇑f =ᵐ[(spectralMeasure H).prod (spectralMeasure H)]
          (fun p => SecondChaos.symmetricCoefficient t p.1 p.2)) :
    ¬ IsSkorokhodSolutionOn T W δ u := by
  intro hu
  obtain ⟨s,hs,hst⟩ := exists_between hT
  have hs' := ne_top_of_lt hst
  have hpos := ENNReal.toReal_pos hs.ne' hs'
  obtain ⟨f,hf⟩ := identify hu s.toReal hpos (by rwa [ENNReal.ofReal_toReal hs'])
  exact SecondChaos.not_memLp_symmetricCoefficient hpos hH ((Lp.memLp f).ae_eq hf)

end WXZ
