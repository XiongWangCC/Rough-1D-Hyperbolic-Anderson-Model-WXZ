import WXZ.PhysicalChaosSeries

/-! Joint L² continuity of the physical spectral kernels and their Wiener–Itô series. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

set_option backward.isDefEq.respectTransparency false

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

private theorem integral_sq_add {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : Lp ℂ 2 μ) :
    ∫ x, ‖f x + g x‖ ^ 2 ∂μ = ‖f + g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with x hx
  rw [hx]
  rfl

/-- Almost-everywhere convergence together with convergence of the squared L² norms
gives strong convergence. Clip the parallelogram term at its integrable limit. -/
private theorem l2_tendsto_of_ae_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : ℕ → Lp ℂ 2 μ) (v : Lp ℂ 2 μ)
    (hp : ∀ᵐ x ∂μ, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hn : Tendsto (fun k => ‖u k‖^2) atTop (𝓝 (‖v‖^2))) : Tendsto u atTop (𝓝 v) := by
  let B := fun x => ‖v x + v x‖^2
  let A := fun k x => ‖u k x + v x‖^2
  let C := fun k x => min (A k x) (B x)
  have hint (f g : Lp ℂ 2 μ) : Integrable (fun x => ‖f x + g x‖^2) μ := by
    apply Integrable.congr ((Lp.memLp (f+g)).norm.integrable_sq)
    filter_upwards [Lp.coeFn_add f g] with x hx
    exact congrArg (fun z : ℂ => ‖z‖^2) hx
  have hC (k : ℕ) : Integrable (C k) μ := (hint (u k) v).inf (hint v v)
  have hlim : Tendsto (fun k => ∫ x, C k x ∂μ) atTop (𝓝 (∫ x, B x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence B (fun k => (hC k).aestronglyMeasurable) (hint v v)
    · exact fun k => .of_forall fun x => by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _) : 0 ≤ C k x)]
        exact min_le_right _ _
    · filter_upwards [hp] with x hx
      simpa only [C, A, B, min_self] using (((hx.add (tendsto_const_nhds (x := v x))).norm.pow 2).min
        (tendsto_const_nhds (x := B x)))
  have he : (∫ x, B x ∂μ) = 4 * ‖v‖^2 := by
    rw [show (∫ x, B x ∂μ) = _ from integral_sq_add μ v v, ← two_smul ℝ v, norm_smul]
    norm_num
    ring
  rw [he] at hlim
  have hupper : Tendsto (fun k => 2 * (‖u k‖^2 + ‖v‖^2) - ∫ x, C k x ∂μ) atTop (𝓝 0) := by
    have heq : 2 * (‖v‖^2 + ‖v‖^2) - 4 * ‖v‖^2 = 0 := by ring
    rw [← heq]
    exact ((tendsto_const_nhds (x := (2:ℝ))).mul (hn.add (tendsto_const_nhds (x := ‖v‖^2)))).sub hlim
  have hs : Tendsto (fun k => ‖u k - v‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => sq_nonneg _) _ hupper
    intro k
    have hle : (∫ x, C k x ∂μ) ≤ ‖u k + v‖^2 := by
      rw [← integral_sq_add μ (u k) v]
      exact integral_mono (hC k) (hint _ _) fun x => min_le_left _ _
    linarith [parallelogram_law_with_norm ℝ (u k) v]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

private theorem symKernel_one_continuous (n : ℕ) : Continuous (symmetrizedSpectralKernel n 1) := by
  have h := continuous_spatialFourier (physicalSymmetricKernel_integrable n 1 0)
  simpa only [show spatialFourier (physicalSymmetricKernel n 1 0) = symmetrizedSpectralKernel n 1 from
    funext fun ξ => by simp [spatialFourier_physicalSymmetricKernel, angularPhase]] using h

private theorem symKernel_time_zero (n : ℕ) (ξ : Fin (n+1) → ℝ) :
    symmetrizedSpectralKernel (n+1) 0 ξ = 0 := by
  have hz : physicalSymmetricKernel (n+1) 0 0 = 0 := by
    funext x
    simp [physicalSymmetricKernel, spatialPermutationAverage]
  have h := spatialFourier_physicalSymmetricKernel (n+1) 0 0 ξ
  simpa [hz, angularPhase, spatialFourier] using h.symm

/-- This also covers t=0, where every positive-order physical coefficient vanishes. -/
theorem continuous_physicalSymmetricFourier_at_frequency (n : ℕ) (ξ : Fin n → ℝ) :
    Continuous (fun p : ℝ≥0 × ℝ => spatialFourier (physicalSymmetricKernel n p.1 p.2) ξ) := by
  simp_rw [spatialFourier_physicalSymmetricKernel]
  apply Continuous.mul
  · unfold angularPhase
    fun_prop
  · have h (t : ℝ≥0) : symmetrizedSpectralKernel n t ξ =
        (t : ℂ)^(2*n) * symmetrizedSpectralKernel n 1 ((t:ℝ) • ξ) := by
      by_cases ht : t = 0
      · subst t
        cases n with
        | zero => simp [symmetrizedSpectralKernel, orderedSpectralKernel, orderedWave]
        | succ n => simp [symKernel_time_zero]
      · simpa using symmetrizedSpectralKernel_dilate (NNReal.coe_pos.mpr (pos_of_ne_zero ht)) n 1 ξ
    simp_rw [h]
    apply Continuous.mul
    · fun_prop
    · exact (symKernel_one_continuous n).comp (by fun_prop)

variable {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)

private theorem continuous_physicalSymmetricTensor_norm_sq (n : ℕ) :
    Continuous (fun p : ℝ≥0 × ℝ => ‖physicalSymmetricTensor hlo hhi p.1.2 n p.2‖^2) := by
  simp_rw [physicalSymmetricTensor_norm_sq]
  have hb : 0 < 2*H+2 := by linarith
  have hs (t : ℝ≥0) (x : ℝ) : (physicalSymmetricEnergy H n t x).toReal =
      (t:ℝ)^((2*H+2)*n) * (physicalSymmetricEnergy H n 1 0).toReal := by
    rw [physicalSymmetricEnergy_independent_of_space H n (t:ℝ) x 0]
    by_cases ht : t = 0
    · subst t
      cases n with
      | zero =>
        simp [physicalSymmetricEnergy_eq, spectralSquareEnergy, symmetrizedSpectralKernel,
          orderedSpectralKernel, orderedWave]
      | succ n =>
        have hpos : 0 < (2*H+2)*((n:ℝ)+1) := mul_pos hb (by positivity)
        simp [physicalSymmetricEnergy_eq, spectralSquareEnergy, symKernel_time_zero, Real.zero_rpow hpos.ne']
    · have hd := physicalSymmetricEnergy_dilate_pos (H := H) (NNReal.coe_pos.mpr (pos_of_ne_zero ht)) n 1 0
      rw [mul_one] at hd
      rw [hd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ (t:ℝ)^((2*H+2)*n) from Real.rpow_nonneg t.2 _)]
  have hc : Continuous (fun p : ℝ≥0 × ℝ =>
      (p.1:ℝ)^((2*H+2)*n) * (physicalSymmetricEnergy H n 1 0).toReal) :=
    ((Real.continuous_rpow_const (mul_nonneg hb.le (Nat.cast_nonneg _))).comp
      (NNReal.continuous_coe.comp continuous_fst)).mul continuous_const
  exact hc.congr fun p => (hs p.1 p.2).symm

/-- The genuine symmetric tensor varies continuously in the entire space-time domain. -/
theorem continuous_physicalSymmetricTensor (n : ℕ) :
    Continuous (fun p : ℝ≥0 × ℝ => physicalSymmetricTensor hlo hhi p.1.2 n p.2) := by
  apply Continuous.subtype_mk
  apply continuous_iff_seqContinuous.mpr
  intro p a ha
  apply l2_tendsto_of_ae_norm_sq
  · have hep (k : ℕ) := physicalSymmetricTensor_ae hlo hhi (p k).1.2 n (p k).2
    filter_upwards [ae_all_iff.mpr hep, physicalSymmetricTensor_ae hlo hhi a.1.2 n a.2] with ξ hk hv
    change Tendsto (fun k => (physicalSymmetricTensor hlo hhi (p k).1.2 n (p k).2).val ξ) atTop
      (𝓝 ((physicalSymmetricTensor hlo hhi a.1.2 n a.2).val ξ))
    rw [hv]
    exact ((continuous_physicalSymmetricFourier_at_frequency n ξ).continuousAt.tendsto.comp ha).congr
      fun k => (hk k).symm
  · exact (continuous_physicalSymmetricTensor_norm_sq hlo hhi n).continuousAt.tendsto.comp ha

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : SpatialGaussianField H P)

theorem continuous_physicalChaosTerm (n : ℕ) :
    Continuous (fun p : ℝ≥0 × ℝ => physicalChaosTerm W hlo hhi n p.1 p.2) :=
  (spectralWienerIto W hhi n).continuous.comp (continuous_physicalSymmetricTensor hlo hhi n)

/-- On each time strip the partial sums converge uniformly in L² at all spatial points. -/
theorem continuous_physicalChaosCandidate :
    Continuous (fun p : ℝ≥0 × ℝ => physicalChaosCandidate W hlo hhi p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := p.1 + 1
  have hT : p.1 < T := lt_add_of_pos_right _ zero_lt_one
  have h := (physicalChaosTerm_uniform W hlo hhi T).continuousOn
    (Frequently.of_forall fun N => (continuous_finsetSum _ fun n _ =>
      continuous_physicalChaosTerm hlo hhi W n).continuousOn)
  apply (h p (show p ∈ Iic T ×ˢ univ from ⟨hT.le, mem_univ _⟩)).continuousAt
  exact (continuous_fst.continuousAt.eventually (Iic_mem_nhds hT)).mono fun q hq => ⟨hq, mem_univ _⟩

end WXZ
