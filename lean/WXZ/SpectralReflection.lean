import WXZ.WaveSpectralTests
import Mathlib.Analysis.Complex.OperatorNorm

/-! Frequency reflection on the completed real noise space. -/
noncomputable section
open MeasureTheory
namespace WXZ

theorem spectral_neg_preserving (H : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (spectralMeasure H) (spectralMeasure H) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, spectralMeasure,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x => ENNReal.ofReal (spectralDensity H x)) s
  simpa [spectralDensity] using e

/-- Conjugation after reflection in the frequency variable. -/
def spectralConjugateReflection (H : ℝ) :
    Lp ℂ 2 (spectralMeasure H) →L[ℝ] Lp ℂ 2 (spectralMeasure H) :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (spectralMeasure H)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => -x) (spectral_neg_preserving H)).toContinuousLinearMap

theorem spectralConjugateReflection_ae {H : ℝ} (f : Lp ℂ 2 (spectralMeasure H)) :
    ⇑(spectralConjugateReflection H f) =ᵐ[spectralMeasure H]
      fun x => starRingEnd ℂ (f (-x)) := by
  let hf := spectral_neg_preserving H
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (Lp.compMeasurePreserving _ hf f),
    Lp.coeFn_compMeasurePreserving f hf] with x hx he
  exact hx.trans (congrArg (starRingEnd ℂ) he)

/-- Every vector in the completed real test space is fixed by conjugate
reflection. This direction uses only the reflection invariance of the spectrum. -/
theorem spectralSpace_hermitian {H : ℝ} (f : spectralSpace H) :
    ∀ᵐ x ∂spectralMeasure H, f.val (-x) = starRingEnd ℂ (f.val x) := by
  let K := (spectralConjugateReflection H).toLinearMap.eqLocus (LinearMap.id : _ →ₗ[ℝ] _)
  have hclosed : IsClosed (K : Set (Lp ℂ 2 (spectralMeasure H))) :=
    isClosed_eq (spectralConjugateReflection H).continuous continuous_id
  have hle : spectralSpace H ≤ K := by
    apply Submodule.topologicalClosure_minimal _ _ hclosed
    apply Submodule.span_le.mpr
    rintro v ⟨φ,hφ⟩
    apply Lp.ext
    have hφ' : ⇑v =ᵐ[spectralMeasure H] angularSchwartz φ :=
      hφ.mono fun x hx => hx.trans (angularSchwartz_apply φ x).symm
    filter_upwards [spectralConjugateReflection_ae v,hφ',
      hφ'.comp_tendsto (spectral_neg_preserving H).quasiMeasurePreserving.tendsto_ae]
      with x hx h₁ h₂
    exact hx.trans ((congrArg (starRingEnd ℂ) h₂).trans (by simpa [angularSchwartz_neg] using h₁.symm))
  have he : spectralConjugateReflection H f.val = f.val := hle f.property
  filter_upwards [spectralConjugateReflection_ae f.val] with x hx
  rw [he] at hx
  simpa using (congrArg (starRingEnd ℂ) hx).symm

end WXZ
