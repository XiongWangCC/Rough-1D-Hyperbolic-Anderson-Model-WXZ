import WXZ.PhysicalKernelEnergy
import WXZ.SymmetricSpectralDilation

/-! Pointwise spatial symmetrization of the physical chaos coefficients.
The normalization is the reciprocal of the number of coordinate permutations,
including order zero. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WXZ

/-- Uniform average of all coordinate permutations of a real spatial kernel. -/
def spatialPermutationAverage {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f (fun i => y (σ i))

/-- The average is pointwise invariant under every spatial coordinate permutation. -/
theorem spatialPermutationAverage_permute {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    spatialPermutationAverage f (fun i => y (τ i)) = spatialPermutationAverage f y := by
  unfold spatialPermutationAverage
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) => f (fun i => y (σ i)))

private theorem integrable_permuteSpatial {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun y : Fin n → ℝ => f (fun i => y (σ i))) := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).symm.integrable_comp_of_integrable hf

/-- Finite permutation averaging preserves spatial L¹ integrability. -/
theorem spatialPermutationAverage_integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f) : Integrable (spatialPermutationAverage f) := by
  exact (integrable_finsetSum Finset.univ (fun σ _ => integrable_permuteSpatial hf σ)).const_mul _

private theorem spatialPhase_permute {n : ℕ} (ξ y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    spatialPhase (fun i => ξ (σ i)) (fun i => y (σ i)) = spatialPhase ξ y := by
  unfold spatialPhase
  rw [show (∑ i, ξ (σ i) * y (σ i)) = ∑ i, ξ i * y i from Equiv.sum_comp σ (fun i => ξ i * y i)]

private theorem spatialFourier_permute {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    spatialFourier (fun y => f (fun i => y (σ i))) ξ = spatialFourier f (fun i => ξ (σ i)) := by
  let F := fun y : Fin n → ℝ => spatialPhase (fun i => ξ (σ i)) y * (f y : ℂ)
  calc
    _ = ∫ y : Fin n → ℝ, F (fun i => y (σ i)) := by
      unfold spatialFourier F
      simp_rw [spatialPhase_permute]
    _ = _ := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).symm.integral_comp' F

private theorem integrable_spatialFourierIntegrand {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f) (ξ : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => spatialPhase ξ y * (f y : ℂ)) := by
  apply (hf.ofReal (𝕜 := ℂ)).bdd_mul
  · apply Measurable.aestronglyMeasurable
    unfold spatialPhase
    fun_prop
  · exact .of_forall fun y => (Complex.norm_exp_ofReal_mul_I _).le

/-- Fourier transformation commutes with finite coordinate averaging of an
integrable spatial kernel, pointwise in all frequencies. -/
theorem spatialFourier_permutationAverage {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f) (ξ : Fin n → ℝ) :
    spatialFourier (spatialPermutationAverage f) ξ =
      (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), spatialFourier f (fun i => ξ (σ i)) := by
  classical
  let K := fun (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) =>
    spatialPhase ξ y * (f (fun i => y (σ i)) : ℂ)
  have hK (σ : Equiv.Perm (Fin n)) : Integrable (K σ) :=
    integrable_spatialFourierIntegrand (integrable_permuteSpatial hf σ) ξ
  calc
    _ = ∫ y, (n.factorial : ℂ)⁻¹ * ∑ σ, K σ y := by
      unfold spatialFourier
      apply integral_congr_ae
      filter_upwards with y
      simp only [K, spatialPermutationAverage, Complex.ofReal_mul, Complex.ofReal_sum,
        Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun σ _ => hK σ)]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      exact spatialFourier_permute f ξ σ

/-- The symmetrization of the actual physical kernel, before taking a tensor
or an L² equivalence class. -/
def physicalSymmetricKernel (n : ℕ) (t x : ℝ) : (Fin n → ℝ) → ℝ :=
  spatialPermutationAverage (physicalOrderedKernel n t x)

theorem physicalSymmetricKernel_permute (n : ℕ) (t x : ℝ) (y : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) :
    physicalSymmetricKernel n t x (fun i => y (τ i)) = physicalSymmetricKernel n t x y :=
  spatialPermutationAverage_permute _ y τ

private theorem physicalOrderedKernel_integrable_all (n : ℕ) (t x : ℝ) :
    Integrable (physicalOrderedKernel n t x) := by
  by_cases ht : 0 ≤ t
  · exact physicalOrderedKernel_integrable n ht x
  cases n with
  | zero => exact physicalOrderedKernel_integrable 0 (t := 0) le_rfl x
  | succ n => simp [physicalOrderedKernel, Set.Ioc_eq_empty_of_le (le_of_not_ge ht)]

theorem physicalSymmetricKernel_integrable (n : ℕ) (t x : ℝ) :
    Integrable (physicalSymmetricKernel n t x) :=
  spatialPermutationAverage_integrable (physicalOrderedKernel_integrable_all n t x)

/-- The common translation phase factors out of the Fourier transform of the
fully symmetrized physical kernel, since coordinate permutations preserve the sum. -/
theorem spatialFourier_physicalSymmetricKernel (n : ℕ) (t x : ℝ) (ξ : Fin n → ℝ) :
    spatialFourier (physicalSymmetricKernel n t x) ξ =
      angularPhase (∑ i, ξ i) x * symmetrizedSpectralKernel n t ξ := by
  rw [physicalSymmetricKernel, spatialFourier_permutationAverage
    (physicalOrderedKernel_integrable_all n t x)]
  simp_rw [spatialFourier_physicalOrderedKernel]
  simp only [symmetrizedSpectralKernel, Equiv.sum_comp, ← Finset.mul_sum]
  ring

/-- Squared Fourier energy of the symmetrized physical coefficient, valued in
the extended nonnegative reals so no integrability assumption is needed. -/
def physicalSymmetricEnergy (H : ℝ) (n : ℕ) (t x : ℝ) : ℝ≥0∞ :=
  spectralSquareEnergy H (spatialFourier (physicalSymmetricKernel n t x))

theorem physicalSymmetricEnergy_eq (H : ℝ) (n : ℕ) (t x : ℝ) :
    physicalSymmetricEnergy H n t x = spectralSquareEnergy H (symmetrizedSpectralKernel n t) := by
  unfold physicalSymmetricEnergy spectralSquareEnergy
  apply lintegral_congr
  intro ξ
  rw [spatialFourier_physicalSymmetricKernel, norm_mul,
    show ‖angularPhase (∑ i, ξ i) x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]

theorem physicalOrderedEnergy_independent_of_space (H : ℝ) (n : ℕ) (t x z : ℝ) :
    physicalOrderedEnergy H n t x = physicalOrderedEnergy H n t z := by
  simp only [physicalOrderedEnergy_eq]

theorem physicalSymmetricEnergy_independent_of_space (H : ℝ) (n : ℕ) (t x z : ℝ) :
    physicalSymmetricEnergy H n t x = physicalSymmetricEnergy H n t z := by
  simp only [physicalSymmetricEnergy_eq]

theorem physicalOrderedEnergy_dilate {H c : ℝ} (hH : H < 1/2) (hc : 0 < c)
    (n : ℕ) (t x : ℝ) :
    physicalOrderedEnergy H n (c*t) x =
      ENNReal.ofReal (c ^ ((2*H+2)*n)) * physicalOrderedEnergy H n t x := by
  simpa only [physicalOrderedEnergy_eq] using orderedSpectralEnergy_dilate hH hc n t

theorem physicalSymmetricEnergy_dilate_pos {H c : ℝ} (hc : 0 < c)
    (n : ℕ) (t x : ℝ) :
    physicalSymmetricEnergy H n (c*t) x =
      ENNReal.ofReal (c ^ ((2*H+2)*n)) * physicalSymmetricEnergy H n t x := by
  simpa only [physicalSymmetricEnergy_eq] using symmetrizedSpectralEnergy_dilate_pos (H := H) hc n t

theorem physicalSymmetricEnergy_dilate {H c : ℝ} (hH : H < 1/2) (hc : 0 < c)
    (n : ℕ) (t x : ℝ) :
    physicalSymmetricEnergy H n (c*t) x =
      ENNReal.ofReal (c ^ ((2*H+2)*n)) * physicalSymmetricEnergy H n t x :=
  physicalSymmetricEnergy_dilate_pos hc n t x

/-- Gamma and factorial bounds for the symmetrized physical energy, uniformly in space. -/
theorem physicalSymmetricEnergy_gamma_factorial_bounds (H : ℝ) (hlo : -(1/4 : ℝ) < H)
    (hhi : H < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
      physicalSymmetricEnergy H n t x < ⊤ ∧
      physicalSymmetricEnergy H n t x ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / Real.Gamma ((2*H+2)*n+1)) ∧
      physicalSymmetricEnergy H n t x ≤ ENNReal.ofReal
        (K ^ n * t ^ ((2*H+2)*n) / (n.factorial : ℝ) ^ (2*H+2)) := by
  obtain ⟨K, hK, hb⟩ := symmetrizedSpectralEnergy_gamma_factorial_bounds H hlo hhi
  exact ⟨K, hK, fun n hn t ht x => by simpa only [physicalSymmetricEnergy_eq] using hb n hn t ht⟩

end WXZ
