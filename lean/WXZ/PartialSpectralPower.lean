import WXZ.SymmetricTensorAverage

/-! Partially symmetric spectral kernels for spectral-space-valued observables.
The first `n` spectral coordinates belong to the scalar chaos, and the last
coordinate is the output direction. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace WXZ
variable {cap : ℝ}

variable {H : ℝ} {n : ℕ}

/-- Generator with `n` identical scalar factors and a free last spectral factor. -/
def partialSpectralPure (n : ℕ) (p : spectralSpace H × spectralSpace H) :
    KernelL2 (Fin (n+1)) (spectralMeasure H) :=
  spectralPureTensor (Fin.snoc (fun _ : Fin n => p.1) p.2)

/-- The real Hilbert tensor product of the symmetric n-th power with one free
spectral factor, realized in product-measure L². -/
def partialSpectralPower (H : ℝ) (n : ℕ) : Submodule ℝ (KernelL2 (Fin (n+1)) (spectralMeasure H)) :=
  (Submodule.span ℝ (Set.range (partialSpectralPure (H := H) n))).topologicalClosure

instance : CompleteSpace (partialSpectralPower H n) := by
  unfold partialSpectralPower
  infer_instance

theorem partialSpectralPower_le : partialSpectralPower H n ≤ spectralTensorPower H (n+1) := by
  unfold partialSpectralPower spectralTensorPower
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨_, rfl⟩

def partialSpectralGenerator (n : ℕ) (p : spectralSpace H × spectralSpace H) : partialSpectralPower H n :=
  ⟨partialSpectralPure n p, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p,rfl⟩)⟩

theorem partialSpectralGenerator_inner (hH : H < cap) (n : ℕ) (p q : spectralSpace H × spectralSpace H) :
    inner ℝ (partialSpectralGenerator n p) (partialSpectralGenerator n q) =
      (inner ℝ p.1 q.1)^n * inner ℝ p.2 q.2 := by
  change inner ℝ (spectralPureTensor _) (spectralPureTensor _) = _
  rw [spectralPureTensor_inner hH, Fin.prod_univ_castSucc]
  simp

theorem partialSpectralGenerator_dense :
    (Submodule.span ℝ (Set.range (partialSpectralGenerator (H := H) n))).topologicalClosure = ⊤ := by
  apply top_unique
  intro x _
  apply closure_subtype.mpr
  change x.val ∈ closure (((Submodule.span ℝ (Set.range (partialSpectralGenerator (H := H) n))).map
    (partialSpectralPower H n).subtype : Submodule ℝ _) : Set _)
  rw [Submodule.map_span, ← Set.range_comp]
  exact x.property

/-- Symmetrizing all n+1 spectral coordinates promotes a vector kernel to a scalar kernel. -/
def symmetrizePartialSpectralPower (f : partialSpectralPower H n) : symmetricSpectralPower H (n+1) :=
  ⟨symmetrizeKernel (spectralMeasure H) f.val,
    symmetrizeKernel_mem_symmetricSpectralPower (partialSpectralPower_le f.property)⟩

end WXZ
