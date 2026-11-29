import WXZ.PhysicalChaosSeries
import WXZ.SpectralWienerItoLowOrder

/-! Initial traces of the physical Wiener–Itô series in the prescribed noise. -/

noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

set_option backward.isDefEq.respectTransparency false

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

theorem physicalChaosTerm_zero_order (t : ℝ≥0) (x : ℝ) :
    physicalChaosTerm W hlo hhi 0 t x = unitField P := by
  have he : physicalSymmetricTensor hlo hhi t.2 0 x =
      spectralDiagonalTensor 0 (0 : spectralSpace H) := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [physicalSymmetricTensor_ae hlo hhi t.2 0 x,
      spectralPureTensor_ae (fun _ : Fin 0 => (0 : spectralSpace H))] with ξ h₁ h₂
    change _ = (spectralPureTensor (fun _ : Fin 0 => (0 : spectralSpace H))) ξ
    rw [h₁, h₂, spatialFourier_physicalSymmetricKernel]
    simp [angularPhase, symmetrizedSpectralKernel, orderedSpectralKernel, orderedWave]
  rw [physicalChaosTerm, he, spectralWienerIto_zero_diagonal]

theorem physicalChaosTerm_zero_time (n : ℕ) (x : ℝ) :
    physicalChaosTerm W hlo hhi (n+1) 0 x = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [physicalChaosTerm, spectralWienerIto_norm_sq, physicalSymmetricTensor_norm_sq]
  have hz : physicalSymmetricEnergy H (n+1) 0 x = 0 := by
    apply le_antisymm _ bot_le
    rw [physicalSymmetricEnergy_eq]
    exact (symmetrizedSpectralEnergy_le H (n+1) 0).trans_eq <|
      (physicalOrderedEnergy_eq H (n+1) 0 x).symm.trans (physicalOrderedEnergy_time_zero H n x)
  simp [hz]

theorem physicalChaosCandidate_initial (x : ℝ) :
    physicalChaosCandidate W hlo hhi 0 x = unitField P := by
  unfold physicalChaosCandidate
  rw [tsum_eq_single 0, physicalChaosTerm_zero_order]
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact physicalChaosTerm_zero_time W hlo hhi m x

/-- The L² norm, although not the random variable itself, has the exact
time homogeneity inherited from the squared physical tensor energy. -/
theorem physicalChaosTerm_norm_dilate_one (n : ℕ) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    ‖physicalChaosTerm W hlo hhi n t x‖ =
      ((t : ℝ) ^ (H+1)) ^ n * ‖physicalChaosTerm W hlo hhi n 1 x‖ := by
  have ht' : 0 < (t : ℝ) := ht
  have hscale := physicalSymmetricEnergy_dilate_pos (H := H) ht' n 1 x
  rw [mul_one] at hscale
  have htime : (((t : ℝ) ^ (H+1)) ^ n)^2 = (t : ℝ)^((2*H+2)*n) := by
    rw [pow_right_comm, Real.rpow_mul_natCast ht'.le (2*H+2), ← Real.rpow_mul_natCast ht'.le (H+1) 2]
    congr 2
    push_cast
    ring
  have hs : ‖physicalChaosTerm W hlo hhi n t x‖^2 =
      (((t : ℝ)^(H+1)) ^ n * ‖physicalChaosTerm W hlo hhi n 1 x‖)^2 := by
    simp only [physicalChaosTerm, spectralWienerIto_norm_sq, mul_pow, physicalSymmetricTensor_norm_sq]
    rw [htime]
    change n.factorial * (physicalSymmetricEnergy H n (t : ℝ) x).toReal = (t : ℝ)^((2*H+2)*n) * (n.factorial * (physicalSymmetricEnergy H n 1 x).toReal)
    rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht'.le _)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hs

/-- The tail starting at order k is O(t^(k(H+1))) in L², uniformly over
the full spatial line, for times between zero and one. -/
theorem physicalChaosTail_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ x : ℝ,
      ‖∑' m : ℕ, physicalChaosTerm W hlo hhi (m+k) t x‖ ≤
        ((t : ℝ) ^ (H+1)) ^ k * C := by
  obtain ⟨B, hB, hb⟩ := physicalChaosTerm_strip_bound W hlo hhi 1
  let M (m : ℕ) := B ^ (m+k) / ((m+k).factorial : ℝ)^(H+1/2)
  have hM : Summable M := (summable_nat_add_iff k).mpr
    (summable_pow_div_factorial_rpow hB (show 0 < H+1/2 by linarith))
  refine ⟨∑' m, M m, tsum_nonneg (fun m => by dsimp [M]; positivity), ?_⟩
  intro t ht hle x
  let a := (t : ℝ) ^ (H+1)
  have ha : 0 ≤ a := Real.rpow_nonneg (show 0 ≤ (t : ℝ) from t.2) _
  have ha1 : a ≤ 1 := Real.rpow_le_one (show 0 ≤ (t : ℝ) from t.2) (by exact_mod_cast hle) (by linarith)
  have hm (m : ℕ) : ‖physicalChaosTerm W hlo hhi (m+k) t x‖ ≤ a^k * M m := by
    rw [physicalChaosTerm_norm_dilate_one W hlo hhi _ ht]
    exact mul_le_mul (pow_le_pow_of_le_one ha ha1 (by omega : k ≤ m+k))
      (hb (m+k) 1 le_rfl x) (norm_nonneg _) (pow_nonneg ha _)
  have hi := Summable.of_nonneg_of_le (fun m => norm_nonneg _) hm (hM.mul_left _)
  exact (norm_tsum_le_tsum_norm hi).trans <| (hi.tsum_le_tsum hm (hM.mul_left _)).trans_eq
    (hM.tsum_mul_left _)

/-- The initial displacement of the actual series is one in pointwise L². -/
theorem physicalChaosCandidate_initial_limit (x : ℝ) :
    Tendsto (fun t : ℝ => physicalChaosCandidate W hlo hhi t.toNNReal x)
      (𝓝[>] 0) (𝓝 (unitField P)) := by
  obtain ⟨C, _, hb⟩ := physicalChaosTail_bound W hlo hhi 1
  have hH : 0 < H+1 := by linarith
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun t : ℝ => t^(H+1)*C)
  · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)] with t ht ht1
    have hpos : 0 < t := ht
    have htt : 0 < t.toNNReal := (Real.toNNReal_pos).mpr hpos
    have Hs := (physicalChaosTerm_hasSum W hlo hhi t.toNNReal x).summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, physicalChaosTerm_zero_order] at Hs
    change _ = physicalChaosCandidate W hlo hhi t.toNNReal x at Hs
    rw [← Hs, add_sub_cancel_left]
    simpa [Real.coe_toNNReal _ hpos.le] using
      hb t.toNNReal htt (by simpa using Real.toNNReal_le_toNNReal ht1.le) x
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Real.zero_rpow hH.ne'] using
      (show Continuous (fun t : ℝ => t^(H+1)*C) from (Real.continuous_rpow_const hH.le).mul continuous_const).tendsto (0 : ℝ)

/-- Every order from two onward has vanishing Schwartz-tested initial
velocity, including the range where the first chaos lacks pointwise velocity. -/
theorem physicalChaosTail_initial_velocity (φ : SchwartzMap ℝ ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x, φ x •
      (∑' m : ℕ, physicalChaosTerm W hlo hhi (m+2) t.toNNReal x))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := physicalChaosTail_bound W hlo hhi 2
  have hH : 0 < 2*H+1 := by linarith
  let D := (∫ x : ℝ, ‖φ x‖) * C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun t : ℝ => t^(2*H+1)*D)
  · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)] with t ht ht1
    have hpos : 0 < t := ht
    have ht' : t.toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal ht1.le
    have hterm (x : ℝ) := hb t.toNNReal (Real.toNNReal_pos.mpr hpos) ht' x
    simp only [Real.coe_toNNReal _ hpos.le] at hterm
    have hbound := norm_integral_le_of_norm_le
      (f := fun x : ℝ => φ x • ∑' m : ℕ, physicalChaosTerm W hlo hhi (m+2) t.toNNReal x)
      ((φ.integrable (μ := volume)).norm.mul_const ((t^(H+1))^2*C))
      (Filter.Eventually.of_forall (fun x : ℝ => by
        simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hterm x) (norm_nonneg (φ x))))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    apply (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)).trans_eq
    rw [integral_mul_const]
    have hpow : t⁻¹ * (t^(H+1))^2 = t^(2*H+1) := by
      rw [← Real.rpow_mul_natCast hpos.le (H+1) 2, ← Real.rpow_neg_one,
        ← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
    dsimp [D]
    rw [← hpow]
    ring
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Real.zero_rpow hH.ne'] using (show Continuous (fun t : ℝ => t^(2*H+1)*D)
      from (Real.continuous_rpow_const hH.le).mul continuous_const).tendsto (0 : ℝ)

/-- Testing in the spatial variable multiplies the first Fourier coefficient
by the ordinary angular transform of the test function. -/
theorem physicalFirst_schwartz_fourier (φ : SchwartzMap ℝ ℝ) (t : ℝ) (ξ : Fin 1 → ℝ) :
    (∫ x : ℝ, (φ x : ℂ) * spatialFourier (physicalSymmetricKernel 1 t x) ξ) =
      angularSchwartz φ (ξ 0) * orderedSpectralKernel 1 t ξ := by
  simp_rw [spatialFourier_physicalSymmetricKernel, Fin.sum_univ_one]
  have hs : symmetrizedSpectralKernel 1 t ξ = orderedSpectralKernel 1 t ξ := by
    simp [symmetrizedSpectralKernel]
  rw [hs]
  simp_rw [← mul_assoc, mul_comm ((φ _) : ℂ) (angularPhase _ _)]
  rw [integral_mul_const, angularSchwartz_apply]
  rfl

theorem physicalFirst_schwartz_fourier_norm_le (φ : SchwartzMap ℝ ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : Fin 1 → ℝ) :
    ‖∫ x : ℝ, (φ x : ℂ) * spatialFourier (physicalSymmetricKernel 1 t x) ξ‖ ≤
      ‖angularSchwartz φ (ξ 0)‖ * t^2 := by
  rw [physicalFirst_schwartz_fourier, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [orderedSpectralKernel] using orderedWave_norm_le
    ((List.ofFn (cumulativeFrequency ξ)).reverse) ht

end WXZ
