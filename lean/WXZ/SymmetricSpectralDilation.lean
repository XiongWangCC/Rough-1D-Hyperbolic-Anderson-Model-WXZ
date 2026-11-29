import WXZ.SpectralDilation
import WXZ.OrderedPlancherel
import Mathlib.Data.Fintype.Perm

/-! Time dilation of the full permutation average before assuming finite energy. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ

/-- Fourier kernel at the origin after averaging the physical spatial coordinates. -/
def symmetrizedSpectralKernel (n : ℕ) (t : ℝ) (ξ : Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), orderedSpectralKernel n t (fun i => ξ (σ i))

theorem symmetrizedSpectralKernel_dilate {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ)
    (ξ : Fin n → ℝ) :
    symmetrizedSpectralKernel n (c*t) ξ =
      (c : ℂ)^(2*n) * symmetrizedSpectralKernel n t (c • ξ) := by
  simp only [symmetrizedSpectralKernel, orderedSpectralKernel_dilate hc, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem measurable_symmetrizedSpectralKernel (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => symmetrizedSpectralKernel n p.1 p.2) := by
  unfold symmetrizedSpectralKernel
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro σ _
  exact (measurable_orderedSpectralKernel n).comp
    (measurable_fst.prodMk (Measurable.of_eval (fun i => (measurable_pi_apply (σ i)).comp measurable_snd)))

theorem symmetrizedSpectralEnergy_dilate_pos {H c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    spectralSquareEnergy H (symmetrizedSpectralKernel n (c*t)) =
      ENNReal.ofReal (c ^ ((2*H+2)*n)) * spectralSquareEnergy H (symmetrizedSpectralKernel n t) := by
  rw [show symmetrizedSpectralKernel n (c*t) = _ from funext (symmetrizedSpectralKernel_dilate hc n t)]
  exact spectralSquareEnergy_dilate_pos hc _

theorem symmetrizedSpectralEnergy_dilate {H c : ℝ} (hH : H < 1/2) (hc : 0 < c) (n : ℕ) (t : ℝ) :
    spectralSquareEnergy H (symmetrizedSpectralKernel n (c*t)) =
      ENNReal.ofReal (c ^ ((2*H+2)*n)) * spectralSquareEnergy H (symmetrizedSpectralKernel n t) :=
  symmetrizedSpectralEnergy_dilate_pos hc n t

end WXZ
