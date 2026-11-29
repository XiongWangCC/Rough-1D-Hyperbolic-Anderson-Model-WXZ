import WXZ.HermitianSchwartz
import WXZ.SpectralTensorProduct

/-! Localized two-frequency tests for the finite-energy representative. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace WXZ

private theorem symmetric_test_ae {H : ℝ} (hH : H < 1/2) (φ ψ : SchwartzMap ℝ ℝ) :
    let μ := spectralMeasure H
    let f := testVector hH φ
    let g := testVector hH ψ
    ⇑(symmetricSpectralPair f g) =ᵐ[μ.prod μ] fun p =>
      (1/2 : ℝ) • (angularSchwartz φ p.1 * angularSchwartz ψ p.2 +
        angularSchwartz ψ p.1 * angularSchwartz φ p.2) := by
  intro μ f g
  have e (θ : SchwartzMap ℝ ℝ) : ⇑(testVector hH θ).val =ᵐ[μ] angularSchwartz θ := by
    filter_upwards [testVector_ae hH θ] with x hx using hx.trans (angularSchwartz_apply θ x).symm
  have ef (θ : SchwartzMap ℝ ℝ) := (e θ).comp_tendsto (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae
  have es (θ : SchwartzMap ℝ ℝ) := (e θ).comp_tendsto (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (spectralOuter f.val g.val + spectralOuter g.val f.val),
    Lp.coeFn_add (spectralOuter f.val g.val) (spectralOuter g.val f.val),
    spectralOuter_ae f.val g.val, spectralOuter_ae g.val f.val, ef φ, es ψ, ef ψ, es φ]
    with p h1 h2 h3 h4 hf1 hg2 hg1 hf2
  exact h1.trans (congrArg ((1/2 : ℝ) • ·) (h2.trans (congrArg₂ (· + ·)
    (h3.trans (congrArg₂ (· * ·) hf1 hg2)) (h4.trans (congrArg₂ (· * ·) hg1 hf2)))))

/-- The same finite-energy representative can be tested directly against arbitrary compactly
supported smooth Hermitian functions prescribed in frequency space. -/
theorem IsSkorokhodSolutionOn.exists_second_spectral_local_tests
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
    {T : ENNReal} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H < 1/2) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    let μ := (spectralMeasure H).prod (spectralMeasure H)
    ∃ F : Lp ℂ 2 μ, 2 * ‖F‖^2 ≤ ‖u.value t 0 - unitField P‖^2 ∧
      ∀ a b : ℝ → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
        (∀ x, a (-x) = starRingEnd ℂ (a x)) →
        ContDiff ℝ ∞ b → HasCompactSupport b → (∀ x, b (-x) = starRingEnd ℂ (b x)) →
        (∫ p, inner ℝ (F p) ((1/2 : ℝ) • (a p.1 * b p.2 + b p.1 * a p.2)) ∂μ) =
          ∫ p, (a p.1 * b p.2).re * SecondChaos.symmetricCoefficient t p.1 p.2 ∂μ := by
  intro μ
  obtain ⟨F, hn, hw⟩ := hu.exists_second_spectral_rep hH ht hT
  refine ⟨F, hn, fun a b ha ca ea hb cb eb => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_angularSchwartz_of_hermitian (ca.toSchwartzMap ha) ea
  obtain ⟨ψ, hψ⟩ := exists_angularSchwartz_of_hermitian (cb.toSchwartzMap hb) eb
  change ∀ x, angularSchwartz φ x = a x at hφ
  change ∀ x, angularSchwartz ψ x = b x at hψ
  have eqn := hw φ ψ
  rw [L2.inner_def] at eqn
  simp only [hφ, hψ] at eqn
  refine Eq.trans (integral_congr_ae ?_) eqn
  filter_upwards [symmetric_test_ae hH ψ φ] with p hp
  simp only [hp, hφ, hψ, add_comm]

end WXZ
