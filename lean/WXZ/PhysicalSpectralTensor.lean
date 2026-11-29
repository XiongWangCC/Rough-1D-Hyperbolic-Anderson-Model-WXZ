import WXZ.SmoothKernelBounds
import WXZ.PhysicalSymmetricFourier
import WXZ.HermitianProductProjection
import WXZ.SymmetricTensorAverage

/-! Weighted L² representatives of the Fourier transforms of the real physical kernels.
The Hermitian relation reverses all n frequencies simultaneously. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- Fourier transformation of a real kernel intertwines joint frequency negation
and complex conjugation. -/
theorem spatialFourier_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    spatialFourier f (-ξ) = starRingEnd ℂ (spatialFourier f ξ) := by
  simp only [spatialFourier, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_mul, Complex.conj_ofReal]
  simp [spatialPhase, ← Complex.exp_conj, Finset.sum_neg_distrib]

/-- Continuity of the positive angular Fourier integral of an integrable real kernel. -/
theorem continuous_spatialFourier {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) :
    Continuous (spatialFourier f) := by
  apply continuous_of_dominated (bound := fun y => ‖f y‖)
  · intro ξ
    apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold spatialPhase
      fun_prop
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  · intro ξ
    filter_upwards with y
    rw [norm_mul, show ‖spatialPhase ξ y‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul,
      Complex.norm_real]
  · exact hf.norm
  · filter_upwards with y
    unfold spatialPhase
    fun_prop

private theorem spectral_memLp_of_energy_lt_top {H : ℝ} {n : ℕ} {F : (Fin n → ℝ) → ℂ}
    (hm : Measurable F) (hf : spectralSquareEnergy H F < ∞) :
    MemLp F 2 (Measure.pi fun _ : Fin n => spectralMeasure H) := by
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  exact ⟨(hm.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr hf⟩

private theorem zero_dim_memLp (H : ℝ) (F : (Fin 0 → ℝ) → ℂ) :
    MemLp F 2 (Measure.pi fun _ : Fin 0 => spectralMeasure H) := by
  let : ∀ _ : Fin 0, IsFiniteMeasure (spectralMeasure H) := Fin.elim0
  have he : F = fun _ => F (0 : Fin 0 → ℝ) := funext fun ξ => congrArg F (Subsingleton.elim _ _)
  rw [he]
  exact memLp_const _

/-- The ordered physical Fourier transform has finite weighted second moment at all orders. -/
theorem physicalOrderedFourier_memLp {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) : MemLp (spatialFourier (physicalOrderedKernel n t x)) 2
      (Measure.pi fun _ : Fin n => spectralMeasure H) := by
  cases n with
  | zero => exact zero_dim_memLp _ _
  | succ n =>
    apply spectral_memLp_of_energy_lt_top
    · exact (continuous_spatialFourier (physicalOrderedKernel_integrable (n+1) ht x)).measurable
    · obtain ⟨_, _, h⟩ := physicalOrderedEnergy_bounds_lt_one hlo (hhi.trans_le Fact.out)
      exact (h (n+1) (by omega) t ht x).1

/-- The symmetrized physical Fourier transform lies in the same weighted L² space. -/
theorem physicalSymmetricFourier_memLp {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) : MemLp (spatialFourier (physicalSymmetricKernel n t x)) 2
      (Measure.pi fun _ : Fin n => spectralMeasure H) := by
  cases n with
  | zero => exact zero_dim_memLp _ _
  | succ n =>
    apply spectral_memLp_of_energy_lt_top
    · exact (continuous_spatialFourier (physicalSymmetricKernel_integrable (n+1) t x)).measurable
    · obtain ⟨_, _, h⟩ := physicalSymmetricEnergy_bounds_lt_one hlo (hhi.trans_le Fact.out)
      exact (h (n+1) (by omega) t ht x).1

/-- L² class of the ordered Fourier kernel, including its spatial translation phase. -/
def physicalOrderedFourierLp {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) : KernelL2 (Fin n) (spectralMeasure H) :=
  (physicalOrderedFourier_memLp hlo hhi ht n x).toLp _

/-- L² class of the symmetrized Fourier kernel with physical-space translation. -/
def physicalSymmetricFourierLp {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) : KernelL2 (Fin n) (spectralMeasure H) :=
  (physicalSymmetricFourier_memLp hlo hhi ht n x).toLp _

/-- The joint Hermitian symmetry descends to the L² class of a real kernel's transform. -/
theorem spatialFourier_toLp_hermitian {n : ℕ} {H : ℝ} (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp (spatialFourier f) 2 (Measure.pi fun _ : Fin n => spectralMeasure H)) :
    ∀ᵐ ξ ∂Measure.pi (fun _ : Fin n => spectralMeasure H),
      (hf.toLp _) (-ξ) = starRingEnd ℂ ((hf.toLp _) ξ) := by
  let hneg := spectralProduct_neg_preserving H n
  filter_upwards [hf.coeFn_toLp, hf.coeFn_toLp.comp_tendsto hneg.quasiMeasurePreserving.tendsto_ae]
    with ξ hx hy
  exact hy.trans ((spatialFourier_neg f ξ).trans (congrArg (starRingEnd ℂ) hx.symm))

theorem physicalOrderedFourierLp_ae {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ⇑(physicalOrderedFourierLp hlo hhi ht n x) =ᵐ[Measure.pi (fun _ : Fin n => spectralMeasure H)]
      spatialFourier (physicalOrderedKernel n t x) :=
  (physicalOrderedFourier_memLp hlo hhi ht n x).coeFn_toLp

theorem physicalSymmetricFourierLp_ae {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ⇑(physicalSymmetricFourierLp hlo hhi ht n x) =ᵐ[Measure.pi (fun _ : Fin n => spectralMeasure H)]
      spatialFourier (physicalSymmetricKernel n t x) :=
  (physicalSymmetricFourier_memLp hlo hhi ht n x).coeFn_toLp

theorem physicalOrderedFourierLp_hermitian {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ∀ᵐ ξ ∂Measure.pi (fun _ : Fin n => spectralMeasure H),
      starRingEnd ℂ (physicalOrderedFourierLp hlo hhi ht n x (-ξ)) =
        physicalOrderedFourierLp hlo hhi ht n x ξ := by
  filter_upwards [spatialFourier_toLp_hermitian _ (physicalOrderedFourier_memLp hlo hhi ht n x)]
    with ξ hξ using by simp [physicalOrderedFourierLp, hξ]

theorem physicalSymmetricFourierLp_hermitian {H t : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ∀ᵐ ξ ∂Measure.pi (fun _ : Fin n => spectralMeasure H),
      starRingEnd ℂ (physicalSymmetricFourierLp hlo hhi ht n x (-ξ)) =
        physicalSymmetricFourierLp hlo hhi ht n x ξ := by
  filter_upwards [spatialFourier_toLp_hermitian _ (physicalSymmetricFourier_memLp hlo hhi ht n x)]
    with ξ hξ using by simp [physicalSymmetricFourierLp, hξ]

/-- Taking the Fourier transform of the symmetrized physical kernel gives the
uniform Hilbert-space permutation average of the ordered Fourier kernel. -/
theorem physicalSymmetricFourierLp_eq_symmetrizeKernel {H t : ℝ} (hlo : -(1/4 : ℝ) < H)
    (hhi : H < cap) (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    physicalSymmetricFourierLp hlo hhi ht n x =
      symmetrizeKernel (spectralMeasure H) (physicalOrderedFourierLp hlo hhi ht n x) :=
  Lp.ext ((physicalSymmetricFourierLp_ae hlo hhi ht n x).trans
    (symmetrizeKernel_physicalFourier_ae (physicalOrderedFourierLp_ae hlo hhi ht n x)).symm)

/-- When only the first n variables are symmetrized, the distinguished last
frequency remains fixed in the physical Fourier representative. -/
theorem physicalOrderedFourierLp_partialSymmetrize_ae {H t : ℝ} (hlo : -(1/4 : ℝ) < H)
    (hhi : H < cap) (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ⇑(partialSymmetrizeFin (physicalOrderedFourierLp hlo hhi ht (n+1) x))
      =ᵐ[Measure.pi (fun _ : Fin (n+1) => spectralMeasure H)] fun ξ =>
        (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
          spatialFourier (physicalOrderedKernel (n+1) t x)
            (Fin.snoc (fun i => ξ ((σ.symm i).castSucc)) (ξ (Fin.last n))) :=
  partialSymmetrizeFin_ae (physicalOrderedFourierLp_ae hlo hhi ht (n+1) x)

end WXZ
