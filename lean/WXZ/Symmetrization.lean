import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Positivity

/-! Full and partial symmetrization in the spectral product L² space.
For the partially symmetrized convolution integrand, the coordinate
`none` designates the variable reserved for the divergence. -/

noncomputable section

open MeasureTheory

namespace WXZ

variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ]

abbrev KernelL2 (ι : Type*) [Fintype ι] (μ : Measure X) :=
  Lp ℂ 2 (Measure.pi (fun _ : ι => μ))

def permuteKernel (σ : Equiv.Perm ι) (f : KernelL2 ι μ) : KernelL2 ι μ :=
  Lp.compMeasurePreserving _ (measurePreserving_piCongrLeft (fun _ : ι => μ) σ) f

theorem permuteKernel_norm (σ : Equiv.Perm ι) (f : KernelL2 ι μ) :
    ‖permuteKernel μ σ f‖ = ‖f‖ := Lp.norm_compMeasurePreserving _ _

private def averagePermutations {J : Type*} [Fintype J]
    (σ : J → Equiv.Perm ι) (f : KernelL2 ι μ) : KernelL2 ι μ :=
  (Fintype.card J : ℝ)⁻¹ • ∑ j, permuteKernel μ (σ j) f

private theorem averagePermutations_norm_le {J : Type*} [Fintype J] [Nonempty J]
    (σ : J → Equiv.Perm ι) (f : KernelL2 ι μ) :
    ‖averagePermutations μ σ f‖ ≤ ‖f‖ := by
  classical
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [averagePermutations, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hJ).le]
  calc
    _ ≤ (Fintype.card J : ℝ)⁻¹ * ∑ j, ‖permuteKernel μ (σ j) f‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr hJ).le
    _ = _ := by simp [permuteKernel_norm, nsmul_eq_mul, hJ.ne']

def symmetrizeKernel (f : KernelL2 ι μ) : KernelL2 ι μ := by
  classical
  exact averagePermutations μ (fun σ : Equiv.Perm ι => σ) f

/-- Equation (sym_bd) on the Fourier realization of tensor kernels. -/
theorem symmetrizeKernel_norm_le (f : KernelL2 ι μ) : ‖symmetrizeKernel μ f‖ ≤ ‖f‖ := by
  classical
  exact averagePermutations_norm_le μ _ f

def symmetrizeExceptLast (f : KernelL2 (Option ι) μ) : KernelL2 (Option ι) μ := by
  classical
  exact averagePermutations μ (fun σ : Equiv.Perm ι => σ.optionCongr) f

theorem symmetrizeExceptLast_norm_le (f : KernelL2 (Option ι) μ) :
    ‖symmetrizeExceptLast μ f‖ ≤ ‖f‖ := by
  classical
  exact averagePermutations_norm_le μ _ f

end WXZ
