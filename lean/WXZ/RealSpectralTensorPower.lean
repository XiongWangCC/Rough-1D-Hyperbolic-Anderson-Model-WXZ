import WXZ.SpectralProductDensity
import WXZ.HermitianProductProjection

/-! The real tensor power is the jointly Hermitian part of the complex product L². -/
noncomputable section
open MeasureTheory
namespace WXZ

theorem spectralPureTensor_reflection {H : ℝ} {n : ℕ}
    (v : Fin n → spectralSpace H) :
    ∀ᵐ ξ ∂Measure.pi (fun _ => spectralMeasure H),
      starRingEnd ℂ (spectralPureTensor v (-ξ)) = spectralPureTensor v ξ := by
  let μ := fun _ : Fin n => spectralMeasure H
  have hi (i : Fin n) : ∀ᵐ ξ ∂Measure.pi μ,
      (v i).val (-(ξ i)) = starRingEnd ℂ ((v i).val (ξ i)) := by
    exact (MeasureTheory.Measure.quasiMeasurePreserving_eval μ i).tendsto_ae
      (spectralSpace_hermitian (v i))
  filter_upwards [spectralPureTensor_ae v,
    (spectralPureTensor_ae v).comp_tendsto (spectralProduct_neg_preserving H n).quasiMeasurePreserving.tendsto_ae,
    ae_all_iff.mpr hi] with ξ h1 h2 h3
  change spectralPureTensor v (-ξ) = ∏ i, (v i).val ((-ξ) i) at h2
  simp only [h1, h2, Pi.neg_apply, h3, ← map_prod, starRingEnd_self_apply]

theorem spectralPureTensor_hermitian {H : ℝ} (hH : H < 1/2) {n : ℕ}
    (v : Fin n → spectralSpace H) :
    ∀ᵐ ξ ∂Measure.pi (fun _ => spectralMeasure H),
      starRingEnd ℂ (spectralPureTensor v (-ξ)) = spectralPureTensor v ξ :=
  spectralPureTensor_reflection v

/-- The simultaneous reality condition is sufficient for a finite-energy kernel
to be an element of the real tensor power of the prescribed noise. -/
theorem mem_spectralTensorPower_of_temperate_hermitian {H : ℝ} [(spectralMeasure H).HasTemperateGrowth]
    [IsFiniteMeasureOnCompacts (spectralMeasure H)] {n : ℕ}
    (f : KernelL2 (Fin n) (spectralMeasure H))
    (hf : ∀ᵐ ξ ∂Measure.pi (fun _ => spectralMeasure H), starRingEnd ℂ (f (-ξ)) = f ξ) :
    f ∈ spectralTensorPower H n := by
  apply mem_realSpanClosure_of_projection _ (spectralProductRealPart H n) _
    (spectralPureTensor_complex_dense_of_decomposition spectralSpace_complexification n) (spectralProductRealPart_fixed hf)
  rintro _ ⟨v, rfl⟩
  exact spectralProductRealPart_smul_fixed (spectralPureTensor_reflection v)

theorem mem_spectralTensorPower_of_hermitian {H : ℝ} (hH : H < 1/2) {n : ℕ}
    (f : KernelL2 (Fin n) (spectralMeasure H))
    (hf : ∀ᵐ ξ ∂Measure.pi (fun _ => spectralMeasure H), starRingEnd ℂ (f (-ξ)) = f ξ) :
    f ∈ spectralTensorPower H n := by
  let := spectralMeasure_temperate hH
  let := spectralMeasure_locallyFinite hH
  exact mem_spectralTensorPower_of_temperate_hermitian f hf

end WXZ
