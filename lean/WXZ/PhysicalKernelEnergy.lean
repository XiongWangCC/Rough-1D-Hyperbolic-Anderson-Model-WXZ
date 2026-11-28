import WXZ.PhysicalOrderedFourier
import WXZ.SymmetricSpectralDilation
import Mathlib.Algebra.Order.Chebyshev
import WXZ.OrderedSpectralEnergy
import WXZ.KernelEnergyRecovery

/-! Squared Fourier energy of the physical ordered kernel, including its full
resolvent identity and the unsymmetrized bounds of Lemma 4.1. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WXZ

/-- Squared norm of the Fourier transform of the physical kernel against the
n-fold product of the paper's normalized spectral measure. -/
def physicalOrderedEnergy (H : ℝ) (n : ℕ) (t x : ℝ) : ℝ≥0∞ :=
  spectralSquareEnergy H (spatialFourier (physicalOrderedKernel n t x))

theorem physicalOrderedEnergy_eq (H : ℝ) (n : ℕ) (t x : ℝ) :
    physicalOrderedEnergy H n t x = orderedSpectralEnergy H n t := by
  unfold physicalOrderedEnergy spectralSquareEnergy orderedSpectralEnergy
  apply lintegral_congr
  intro ξ
  rw [spatialFourier_physicalOrderedKernel, norm_mul,
    show ‖angularPhase (∑ i, ξ i) x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]

theorem physicalOrderedEnergy_time_zero (H : ℝ) (n : ℕ) (x : ℝ) :
    physicalOrderedEnergy H (n+1) 0 x = 0 := by
  simp [physicalOrderedEnergy, spectralSquareEnergy, spatialFourier]

/-- The resolvent identity uses the Fourier transform of the actual physical
kernel, with the same value at every spatial point. -/
theorem physicalOrderedEnergy_damped_eq {H : ℝ} (hhi : H < 1/2) (n : ℕ) (x : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2*t))) * physicalOrderedEnergy H n t x) =
      resolventTimeEnergy H n := by
  simpa only [physicalOrderedEnergy_eq] using orderedSpectralEnergy_damped_eq hhi n

theorem physicalOrderedEnergy_damped_bound (H : ℝ) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ),
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2*t))) * physicalOrderedEnergy H n t x) ≤
        ENNReal.ofReal (C^n) := by
  obtain ⟨C, hC, hbound⟩ := resolventTimeEnergy_bound H hlo hhi
  exact ⟨C, hC, fun n x => (physicalOrderedEnergy_damped_eq hhi n x).le.trans (hbound n)⟩

/-- The constant depends only on H. The same constant works at every order
and time for both the Gamma and factorial estimates. -/
theorem orderedSpectralEnergy_gamma_factorial_bounds (H : ℝ) (hlo : -(1/4 : ℝ) < H)
    (hhi : H < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      orderedSpectralEnergy H n t < ⊤ ∧
      orderedSpectralEnergy H n t ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / Real.Gamma ((2*H+2)*n+1)) ∧
      orderedSpectralEnergy H n t ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / (n.factorial : ℝ) ^ (2*H+2)) := by
  obtain ⟨C, hC, hbound⟩ := resolventTimeEnergy_bound H hlo hhi
  obtain ⟨K, hK, htime⟩ := energy_gamma_factorial_bounds (b := 2*H+2) (by linarith) hC
    (orderedSpectralEnergy H) (fun n _ t ht => by simpa using orderedSpectralEnergy_dilate hhi ht n 1)
    (fun n _ => (orderedSpectralEnergy_damped_eq hhi n).le.trans (hbound n))
  refine ⟨K, hK, fun n hn t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [← physicalOrderedEnergy_eq H (m+1) 0 0, physicalOrderedEnergy_time_zero]
    simp
  · exact htime n hn t ht

/-- Finite spectral energy of the ordered physical kernel and both bounds,
uniformly over x. -/
theorem physicalOrderedEnergy_gamma_factorial_bounds (H : ℝ) (hlo : -(1/4 : ℝ) < H)
    (hhi : H < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
      physicalOrderedEnergy H n t x < ⊤ ∧
      physicalOrderedEnergy H n t x ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / Real.Gamma ((2*H+2)*n+1)) ∧
      physicalOrderedEnergy H n t x ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / (n.factorial : ℝ) ^ (2*H+2)) := by
  obtain ⟨K, hK, hb⟩ := orderedSpectralEnergy_gamma_factorial_bounds H hlo hhi
  exact ⟨K, hK, fun n hn t ht x => by simpa only [physicalOrderedEnergy_eq] using hb n hn t ht⟩


private theorem norm_perm_average_sq_le {n : ℕ} (F : Equiv.Perm (Fin n) → ℂ) :
    ‖(n.factorial : ℂ)⁻¹ * ∑ σ, F σ‖^2 ≤
      (n.factorial : ℝ)⁻¹ * ∑ σ, ‖F σ‖^2 := by
  have h : ‖(n.factorial : ℂ)⁻¹ * ∑ σ, F σ‖ ≤ (∑ σ, ‖F σ‖) / (n.factorial : ℝ) := by
    simp only [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  apply (sq_le_sq' (by linarith [norm_nonneg ((n.factorial : ℂ)⁻¹ * ∑ σ, F σ)]) h).trans
  simpa [Fintype.card_perm, div_eq_inv_mul] using
    (sum_div_card_sq_le_sum_sq_div_card (s := Finset.univ) (f := fun σ => ‖F σ‖))

/-- Averaging the Fourier kernel over all coordinate permutations contracts its
squared energy in the full product spectral measure, even at infinite energy. -/
theorem symmetrizedSpectralEnergy_le (H : ℝ) (n : ℕ) (t : ℝ) :
    spectralSquareEnergy H (symmetrizedSpectralKernel n t) ≤ orderedSpectralEnergy H n t := by
  classical
  let μ := Measure.pi (fun _ : Fin n => spectralMeasure H)
  let K := orderedSpectralKernel n t
  let ρ (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ) : Fin n → ℝ := fun i => ξ (σ i)
  let w := ENNReal.ofReal (n.factorial : ℝ)⁻¹
  let g (ξ : Fin n → ℝ) := ENNReal.ofReal (‖K ξ‖^2)
  have hg : Measurable g := (((measurable_orderedSpectralKernel n).comp
    (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal
  have hρ (σ : Equiv.Perm (Fin n)) : Measurable (ρ σ) := Measurable.of_eval (fun i => measurable_pi_apply (σ i))
  have hp (σ : Equiv.Perm (Fin n)) : (∫⁻ ξ, g (ρ σ ξ) ∂μ) = ∫⁻ ξ, g ξ ∂μ := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have he (ξ : Fin n → ℝ) : ρ σ ξ = e ξ := by
      ext i
      simpa [ρ, e] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm ξ (σ i)).symm
    simp_rw [he]
    exact ((measurePreserving_piCongrLeft (fun _ : Fin n => spectralMeasure H) σ.symm).lintegral_map_equiv g).symm
  have hcard : w * (n.factorial : ℝ≥0∞) = 1 := by
    simp only [w, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (n.factorial : ℝ)), ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (ENNReal.natCast_ne_top _)
  calc
    spectralSquareEnergy H (symmetrizedSpectralKernel n t) ≤
        ∫⁻ ξ, w * ∑ σ : Equiv.Perm (Fin n), g (ρ σ ξ) ∂μ := by
      apply lintegral_mono
      intro ξ
      apply (ENNReal.ofReal_le_ofReal (norm_perm_average_sq_le (fun σ => K (ρ σ ξ)))).trans_eq
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    _ = w * ∑ σ : Equiv.Perm (Fin n), (∫⁻ ξ, g (ρ σ ξ) ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg (w * ·) (lintegral_finsetSum Finset.univ (f := fun σ ξ => g (ρ σ ξ)) (fun σ _ => hg.comp (hρ σ)))
    _ = orderedSpectralEnergy H n t := by
      simp_rw [hp]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      change w * (_ * _) = ∫⁻ ξ, g ξ ∂μ
      rw [← mul_assoc, hcard, one_mul]

/-- The squared energy of the fully symmetrized kernel satisfies the same
Gamma and factorial estimates as its ordered kernel. -/
theorem symmetrizedSpectralEnergy_gamma_factorial_bounds (H : ℝ) (hlo : -(1/4 : ℝ) < H)
    (hhi : H < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      spectralSquareEnergy H (symmetrizedSpectralKernel n t) < ⊤ ∧
      spectralSquareEnergy H (symmetrizedSpectralKernel n t) ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / Real.Gamma ((2*H+2)*n+1)) ∧
      spectralSquareEnergy H (symmetrizedSpectralKernel n t) ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / (n.factorial : ℝ) ^ (2*H+2)) := by
  obtain ⟨K, hK, htime⟩ := orderedSpectralEnergy_gamma_factorial_bounds H hlo hhi
  refine ⟨K, hK, fun n hn t ht => ?_⟩
  obtain ⟨hfin, hgamma, hfac⟩ := htime n hn t ht
  have h := symmetrizedSpectralEnergy_le H n t
  exact ⟨h.trans_lt hfin, h.trans hgamma, h.trans hfac⟩

end WXZ
