import WXZ.PhysicalTensorPower

/-! The physical tensor averaged over its stochastic variables, reserving
the last variable for the Skorokhod convolution. -/
noncomputable section
open MeasureTheory
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) (ht : 0 ≤ t)

/-- First-n-variable symmetrization of the ordered physical coefficient of degree n+1. -/
def physicalPartialTensor (n : ℕ) (x : ℝ) : spectralTensorPower H (n+1) :=
  ⟨partialSymmetrizeFin (physicalOrderedTensor hlo hhi ht (n+1) x).val,
   partialSymmetrizeFin_mem_spectralTensorPower (physicalOrderedTensor hlo hhi ht (n+1) x).property⟩

/-- The distinguished final frequency is fixed in every term of the representative. -/
theorem physicalPartialTensor_ae (n : ℕ) (x : ℝ) :
    ⇑(physicalPartialTensor hlo hhi ht n x).val
      =ᵐ[Measure.pi (fun _ : Fin (n+1) => spectralMeasure H)] fun ξ =>
        (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
          spatialFourier (physicalOrderedKernel (n+1) t x)
            (Fin.snoc (fun i => ξ ((σ.symm i).castSucc)) (ξ (Fin.last n))) :=
  physicalOrderedFourierLp_partialSymmetrize_ae hlo hhi ht n x

theorem physicalPartialTensor_norm_le (n : ℕ) (x : ℝ) :
    ‖physicalPartialTensor hlo hhi ht n x‖ ≤ ‖physicalOrderedTensor hlo hhi ht (n+1) x‖ :=
  partialSymmetrizeFin_norm_le (physicalOrderedTensor hlo hhi ht (n+1) x).val

end WXZ
