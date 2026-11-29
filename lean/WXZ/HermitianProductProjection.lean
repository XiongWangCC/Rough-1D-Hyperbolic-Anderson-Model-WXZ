import WXZ.SpectralSymmetries
import WXZ.Symmetrization

/-! Projection from complex spectral kernels to kernels satisfying the simultaneous
frequency-reflection reality condition. -/
noncomputable section
open MeasureTheory Complex
namespace WXZ

/-- A continuous real-part projection carries complex-linear approximations by a
family of real generators to real-linear approximations of each fixed vector. -/
theorem mem_realSpanClosure_of_projection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] (S : Set E) (Q : E →L[ℝ] E)
    (hQ : ∀ v ∈ S, ∀ z : ℂ, Q (z • v) = z.re • v)
    (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤) {f : E} (hf : Q f = f) :
    f ∈ (Submodule.span ℝ S).topologicalClosure := by
  have hspan {v : E} (hv : v ∈ Submodule.span ℂ S) (z : ℂ) :
      Q (z • v) ∈ Submodule.span ℝ S := by
    induction hv using Submodule.span_induction generalizing z with
    | mem v hv => rw [hQ v hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, map_add]; exact Submodule.add_mem _ (hx z) (hy z)
    | smul a x _ hx => rw [smul_smul]; exact hx _
  have hcl : f ∈ (Submodule.span ℂ S).topologicalClosure := hdense.symm ▸ Submodule.mem_top
  rw [← hf]
  exact map_mem_closure Q.continuous hcl fun v hv => by simpa using hspan hv 1

theorem spectralProduct_neg_preserving (H : ℝ) (n : ℕ) :
    MeasurePreserving (Neg.neg : (Fin n → ℝ) → _) (Measure.pi fun _ => spectralMeasure H)
      (Measure.pi fun _ => spectralMeasure H) :=
  measurePreserving_pi _ _ fun _ => spectral_neg_preserving H

/-- Reflect all Fourier coordinates and take the complex conjugate. -/
def spectralProductReflection (H : ℝ) (n : ℕ) :
    KernelL2 (Fin n) (spectralMeasure H) →L[ℝ] KernelL2 (Fin n) (spectralMeasure H) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 _).comp
    (Lp.compMeasurePreservingₗᵢ ℝ _ (spectralProduct_neg_preserving H n)).toContinuousLinearMap

theorem spectralProductReflection_ae {H : ℝ} {n : ℕ} (f : KernelL2 (Fin n) (spectralMeasure H)) :
    ⇑(spectralProductReflection H n f) =ᵐ[Measure.pi fun _ => spectralMeasure H]
      fun ξ => starRingEnd ℂ (f (-ξ)) := by
  let m := spectralProduct_neg_preserving H n
  filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp (Lp.compMeasurePreserving _ m f),
    Lp.coeFn_compMeasurePreserving f m] with ξ h1 h2
  exact h1.trans (congrArg (starRingEnd ℂ) h2)

/-- Projection onto the real form for the joint Fourier reality condition. -/
def spectralProductRealPart (H : ℝ) (n : ℕ) :
    KernelL2 (Fin n) (spectralMeasure H) →L[ℝ] KernelL2 (Fin n) (spectralMeasure H) :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + spectralProductReflection H n)

theorem spectralProductRealPart_fixed {H : ℝ} {n : ℕ} {f : KernelL2 (Fin n) (spectralMeasure H)}
    (hf : ∀ᵐ ξ ∂Measure.pi (fun _ => spectralMeasure H), starRingEnd ℂ (f (-ξ)) = f ξ) :
    spectralProductRealPart H n f = f := by
  have he : spectralProductReflection H n f = f := Lp.ext ((spectralProductReflection_ae f).trans hf)
  change (1/2 : ℝ) • (f + spectralProductReflection H n f) = f
  rw [he, ← two_smul ℝ, smul_smul]
  norm_num

theorem spectralProductRealPart_smul_fixed {H : ℝ} {n : ℕ} {f : KernelL2 (Fin n) (spectralMeasure H)}
    (hf : ∀ᵐ ξ ∂Measure.pi (fun _ => spectralMeasure H), starRingEnd ℂ (f (-ξ)) = f ξ) (z : ℂ) :
    spectralProductRealPart H n (z • f) = z.re • f := by
  let m := spectralProduct_neg_preserving H n
  have he : spectralProductReflection H n (z • f) = starRingEnd ℂ z • f := by
    apply Lp.ext
    filter_upwards [spectralProductReflection_ae (z • f),
      (Lp.coeFn_smul z f).comp_tendsto m.quasiMeasurePreserving.tendsto_ae,
      Lp.coeFn_smul (starRingEnd ℂ z) f, hf] with ξ h1 h2 h3 h4
    change (z • f) (-ξ) = z * f (-ξ) at h2
    simp only [h1, h2, map_mul, h4, h3, Pi.smul_apply, smul_eq_mul]
  change (1/2 : ℝ) • (z • f + spectralProductReflection H n (z • f)) = _
  rw [he, ← add_smul, ← smul_assoc]
  rw [← IsScalarTower.algebraMap_smul ℂ z.re f]
  congr 1
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

end WXZ
