import WXZ.OrderedKernelSpecializations
import WXZ.PhysicalSymmetricFourier
import WXZ.SecondEnergyObstruction

/-! The physical Fourier coefficient of order two and the spectral integral
used in the nonexistence proof, with the translation phase and both spectral measures. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ

theorem symmetrizedSpectralKernel_two {t : ℝ} (ht : 0 ≤ t) (ξ : Fin 2 → ℝ) :
    symmetrizedSpectralKernel 2 t ξ = (SecondChaos.symmetricCoefficient t (ξ 0) (ξ 1) : ℂ) := by
  classical
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [symmetrizedSpectralKernel, hp, Finset.sum_pair hn]
  simp only [orderedSpectralKernel_two ht, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, SecondChaos.symmetricCoefficient, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_ofNat, Nat.factorial]
  rw [add_comm (ξ 1) (ξ 0)]
  norm_num
  ring

/-- The energy of the physical tensor agrees with the product-measure energy of the
explicit two-variable coefficient, even when the value is infinite. -/
theorem physicalSymmetricEnergy_two_eq_integral (H : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    physicalSymmetricEnergy H 2 t x = ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (SecondChaos.symmetricCoefficient t p.1 p.2 ^ 2)
      ∂(spectralMeasure H).prod (spectralMeasure H) := by
  rw [physicalSymmetricEnergy_eq, spectralSquareEnergy]
  simp only [symmetrizedSpectralKernel_two ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (measurePreserving_finTwoArrow (spectralMeasure H)).lintegral_comp
    (ENNReal.continuous_ofReal.comp ((SecondChaos.continuous_symmetricCoefficient t).pow 2)).measurable

/-- Divergence at every positive time and at every spatial point, including the critical index. -/
theorem physicalSymmetricEnergy_two_eq_top {H t : ℝ} (hH : H ≤ -(1/4 : ℝ)) (ht : 0 < t) (x : ℝ) :
    physicalSymmetricEnergy H 2 t x = ∞ :=
  (physicalSymmetricEnergy_two_eq_integral H ht.le x).trans (SecondChaos.spectral_energy_eq_top ht hH)

/-- For positive time in the paper's rough regime, order two alone detects the exact threshold. -/
theorem physicalSymmetricEnergy_two_lt_top_iff {H t : ℝ} (hhi : H < 1/2) (ht : 0 < t) (x : ℝ) :
    physicalSymmetricEnergy H 2 t x < ∞ ↔ -(1/4 : ℝ) < H := by
  constructor
  · intro hf
    by_contra! hH
    rw [physicalSymmetricEnergy_two_eq_top hH ht x] at hf
    exact lt_irrefl _ hf
  · intro hlo
    exact ((physicalSymmetricEnergy_gamma_factorial_bounds H hlo hhi).choose_spec.2
      2 (by decide) t ht.le x).1

end WXZ
