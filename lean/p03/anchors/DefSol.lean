import P03Quarantine.RandomField

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal FourierTransform

namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω]

structure IsSkorokhodSolutionOn {H : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℝ≥0∞) (W : SpatialGaussianField H P)
    (δ : GaussianDivergence W)
    (u : SquareIntegrableField P) : Prop where
  horizon_pos : 0 < T
  joint : Measurable (fun z : (ℝ × ℝ) × Ω => u.sample z.1.1 z.1.2 z.2)
  noise_measurable : ∀ t x, 0 ≤ t → ENNReal.ofReal t < T →
    Measurable[W.noiseSigma] (u.sample t x)
  locally_bounded : ∀ S R : ℝ, 0 ≤ S → ENNReal.ofReal S < T → 0 ≤ R →
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x ∈ Icc (-R) R, ‖u.value t x‖ ≤ C
  initial : ∀ x, u.value 0 x = unitField P
  initial_limit : ∀ x, Tendsto (fun t => u.value t x) (𝓝[>] 0) (𝓝 (unitField P))
  test_integrable : ∀ (φ : SchwartzMap ℝ ℝ) (t : ℝ), 0 < t → ENNReal.ofReal t < T →
    Integrable (fun x => φ x • (u.value t x - unitField P))
  initial_velocity : ∀ φ : SchwartzMap ℝ ℝ,
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x, φ x • (u.value t x - unitField P))
      (𝓝[>] 0) (𝓝 0)
  time_integrable : ∀ t x y : ℝ, 0 < t → ENNReal.ofReal t < T →
    IntegrableOn (fun s => waveKernel (t - s) (x - y) • u.value s y) (Ioc 0 t)
  mild : ∀ t x : ℝ, 0 < t → ENNReal.ofReal t < T →
    ∃ v : δ.operator.domain, RepresentsConvolution (physicalConvolution u t x) v.val ∧
      u.value t x = unitField P + δ.operator v

end WXZ
