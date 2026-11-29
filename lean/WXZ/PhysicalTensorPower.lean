import WXZ.RealSpectralTensorPower
import WXZ.PhysicalSpectralTensor
import WXZ.SymmetricTensorAverage

/-! The ordered and symmetrized physical wave kernels as elements of the real
tensor powers on which the Wiener–Itô integrals act. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) (ht : 0 ≤ t)

/-- The ordered tensor has the Fourier transform of the simplex kernel as representative. -/
def physicalOrderedTensor (n : ℕ) (x : ℝ) : spectralTensorPower H n :=
  ⟨physicalOrderedFourierLp hlo hhi ht n x,
   mem_spectralTensorPower_of_lt_one (hhi.trans_le Fact.out) _ (physicalOrderedFourierLp_hermitian hlo hhi ht n x)⟩

/-- The whole permutation average belongs to the closed span of diagonal tensor powers. -/
def physicalSymmetricTensor (n : ℕ) (x : ℝ) : symmetricSpectralPower H n := by
  refine ⟨physicalSymmetricFourierLp hlo hhi ht n x, ?_⟩
  rw [physicalSymmetricFourierLp_eq_symmetrizeKernel]
  exact symmetrizeKernel_mem_symmetricSpectralPower (physicalOrderedTensor hlo hhi ht n x).property

theorem physicalOrderedTensor_ae (n : ℕ) (x : ℝ) :
    ⇑(physicalOrderedTensor hlo hhi ht n x).val =ᵐ[Measure.pi fun _ => spectralMeasure H]
      spatialFourier (physicalOrderedKernel n t x) := (physicalOrderedFourier_memLp hlo hhi ht n x).coeFn_toLp

theorem physicalSymmetricTensor_ae (n : ℕ) (x : ℝ) :
    ⇑(physicalSymmetricTensor hlo hhi ht n x).val =ᵐ[Measure.pi fun _ => spectralMeasure H]
      spatialFourier (physicalSymmetricKernel n t x) := (physicalSymmetricFourier_memLp hlo hhi ht n x).coeFn_toLp

private theorem kernelL2_norm_sq {n : ℕ} {F : (Fin n → ℝ) → ℂ}
    (hf : MemLp F 2 (Measure.pi fun _ : Fin n => spectralMeasure H)) :
    ‖hf.toLp F‖ ^ 2 = (spectralSquareEnergy H F).toReal := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rw [integral_congr_ae (hf.coeFn_toLp.mono (fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))]
  exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
    (hf.aestronglyMeasurable.norm.pow 2)

theorem physicalOrderedTensor_norm_sq (n : ℕ) (x : ℝ) :
    ‖physicalOrderedTensor hlo hhi ht n x‖^2 = (physicalOrderedEnergy H n t x).toReal :=
  kernelL2_norm_sq (physicalOrderedFourier_memLp hlo hhi ht n x)

theorem physicalSymmetricTensor_norm_sq (n : ℕ) (x : ℝ) :
    ‖physicalSymmetricTensor hlo hhi ht n x‖^2 = (physicalSymmetricEnergy H n t x).toReal :=
  kernelL2_norm_sq (physicalSymmetricFourier_memLp hlo hhi ht n x)

/-- Lemma 4.1 with a single constant for both real tensors and all n,t,x. -/
theorem physicalTensor_gamma_factorial_bounds (H : ℝ) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ) (ht : 0 ≤ t) (x : ℝ),
      ‖physicalSymmetricTensor hlo hhi ht n x‖^2 ≤ ‖physicalOrderedTensor hlo hhi ht n x‖^2 ∧
      ‖physicalOrderedTensor hlo hhi ht n x‖^2 ≤ K^n * t^((2*H+2)*n) / Real.Gamma ((2*H+2)*n+1) ∧
      ‖physicalOrderedTensor hlo hhi ht n x‖^2 ≤ K^n * t^((2*H+2)*n) / (n.factorial : ℝ)^(2*H+2) := by
  obtain ⟨K, hK, hbound⟩ := physicalOrderedEnergy_bounds_lt_one hlo (hhi.trans_le Fact.out)
  refine ⟨K, hK, fun n hn t ht x => ?_⟩
  obtain ⟨hfin, hg, hf⟩ := hbound n hn t ht x
  rw [physicalOrderedTensor_norm_sq, physicalSymmetricTensor_norm_sq]
  have hle : physicalSymmetricEnergy H n t x ≤ physicalOrderedEnergy H n t x := by
    rw [physicalSymmetricEnergy_eq, physicalOrderedEnergy_eq]
    exact symmetrizedSpectralEnergy_le H n t
  refine ⟨ENNReal.toReal_mono hfin.ne hle, ?_, ?_⟩
  · have hΓ := Real.Gamma_pos_of_pos (show 0 < (2*H+2)*n+1 by
      have hb : 0 < 2*H+2 := by linarith
      positivity)
    simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ K^n * t^((2*H+2)*n) / Real.Gamma ((2*H+2)*n+1))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  · simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ K^n * t^((2*H+2)*n) / (n.factorial : ℝ)^(2*H+2))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hf

end WXZ
