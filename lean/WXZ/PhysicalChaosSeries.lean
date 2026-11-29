import WXZ.ChaosSeries
import WXZ.PhysicalTensorPower
import WXZ.WienerItoDecomposition

/-! L² convergence of the physical Wiener–Itô series on every bounded
nonnegative time interval, uniformly over the full spatial line. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

theorem wienerIto_factorial_majorant {b : ℝ} (hb : 0 ≤ b) (hhi : H < cap)
    (n : ℕ) (f : symmetricSpectralPower H n)
    (h : ‖f‖ ^ 2 ≤ b ^ n / (n.factorial : ℝ) ^ (2*H+2)) :
    ‖spectralWienerIto W hhi n f‖ ≤ (Real.sqrt b)^n / (n.factorial : ℝ) ^ (H+1/2) := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnum : ((Real.sqrt b)^n)^2 = b^n := by
    rw [pow_right_comm, Real.sq_sqrt hb]
  have hden : ((n.factorial : ℝ) ^ (H+1/2)) ^ 2 = (n.factorial : ℝ)^(2*H+1) := by
    rw [← Real.rpow_mul_natCast hfac.le]
    norm_num
    ring_nf
  apply le_of_sq_le_sq _ (by positivity)
  rw [spectralWienerIto_norm_sq, div_pow, hnum, hden]
  calc
    _ ≤ n.factorial * (b^n / (n.factorial : ℝ)^(2*H+2)) := mul_le_mul_of_nonneg_left h hfac.le
    _ = _ := by
      rw [show 2*H+2 = (2*H+1)+1 by ring, Real.rpow_add_one hfac.ne']
      field_simp

private theorem physicalSymmetricEnergy_zero_order (H t x : ℝ) :
    physicalSymmetricEnergy H 0 t x = 1 := by
  rw [physicalSymmetricEnergy_eq]
  simp [spectralSquareEnergy, symmetrizedSpectralKernel, orderedSpectralKernel, orderedWave]

/-- A single exponential base majorizes the kernel energies throughout the
strip, including both t = 0 and the constant zeroth chaos. -/
private theorem physical_energy_strip_bound (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (T : ℝ≥0) : ∃ b : ℝ, 0 ≤ b ∧ ∀ n (t : ℝ≥0), t ≤ T → ∀ x : ℝ,
      (physicalSymmetricEnergy H n t x).toReal ≤ b^n / (n.factorial : ℝ) ^ (2*H+2) := by
  obtain ⟨K, hK, hbound⟩ := physicalSymmetricEnergy_bounds_lt_one hlo (hhi.trans_le Fact.out)
  refine ⟨K * (T : ℝ) ^ (2*H+2), by positivity, ?_⟩
  intro n t ht x
  cases n with
  | zero => simp [physicalSymmetricEnergy_zero_order]
  | succ m =>
    let n := m+1
    have he := (hbound n (by dsimp [n]; omega) t t.2 x).2.2
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    refine hr.trans ?_
    rw [mul_pow, Real.rpow_mul_natCast (show 0 ≤ (t : ℝ) from t.2) (2*H+2) n]
    gcongr
    linarith

variable (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

/-- The n-th Wiener–Itô integral of the symmetrized physical kernel. -/
def physicalChaosTerm (n : ℕ) (t : ℝ≥0) (x : ℝ) : Lp ℝ 2 P :=
  spectralWienerIto W hhi n (physicalSymmetricTensor hlo hhi t.2 n x)

/-- The physical chaos candidate as an L² equivalence class at each point. -/
def physicalChaosCandidate (t : ℝ≥0) (x : ℝ) : Lp ℝ 2 P :=
  ∑' n, physicalChaosTerm W hlo hhi n t x

theorem physicalChaosTerm_mem_homogeneousChaos (n : ℕ) (t : ℝ≥0) (x : ℝ) :
    ∃ u : homogeneousChaos W n, u.val.val = physicalChaosTerm W hlo hhi n t x :=
  spectralWienerIto_mem_homogeneousChaos W hhi n _

/-- The factorial norm majorant uses the same base for every point of the strip. -/
theorem physicalChaosTerm_strip_bound (T : ℝ≥0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n (t : ℝ≥0),
    t ≤ T → ∀ x, ‖physicalChaosTerm W hlo hhi n t x‖ ≤ B^n / (n.factorial : ℝ) ^ (H+1/2) := by
  obtain ⟨b, hb, h⟩ := physical_energy_strip_bound hlo hhi T
  refine ⟨Real.sqrt b, Real.sqrt_nonneg _, fun n t ht x => ?_⟩
  apply wienerIto_factorial_majorant W hb
  exact (physicalSymmetricTensor_norm_sq hlo hhi t.2 n x).trans_le (h n t ht x)

theorem physicalChaosTerm_hasSum (t : ℝ≥0) (x : ℝ) :
    HasSum (fun n => physicalChaosTerm W hlo hhi n t x) (physicalChaosCandidate W hlo hhi t x) := by
  obtain ⟨B, hB, h⟩ := physicalChaosTerm_strip_bound W hlo hhi t
  exact (summable_chaos_of_factorial_bound hlo hB (fun n => h n t le_rfl x)).hasSum

/-- At each space–time point the candidate is measurable with respect to the
Gaussian noise sigma-algebra. -/
theorem physicalChaosCandidate_mem_noiseL2 (t : ℝ≥0) (x : ℝ) :
    physicalChaosCandidate W hlo hhi t x ∈ NoiseL2 W := by
  have hclosed : IsClosed (NoiseL2 W : Set (Lp ℝ 2 P)) :=
    isClosed_aestronglyMeasurable W.noiseSigma_le
  apply hclosed.mem_of_tendsto (physicalChaosTerm_hasSum W hlo hhi t x)
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro n _
  obtain ⟨u, hu⟩ := physicalChaosTerm_mem_homogeneousChaos W hlo hhi n t x
  exact hu ▸ u.val.property

/-- The natural partial sums converge in L² uniformly over `[0,T] × ℝ`. -/
theorem physicalChaosTerm_uniform (T : ℝ≥0) :
    TendstoUniformlyOn (fun N (p : ℝ≥0 × ℝ) => ∑ n ∈ Finset.range N, physicalChaosTerm W hlo hhi n p.1 p.2)
      (fun p => physicalChaosCandidate W hlo hhi p.1 p.2) atTop (Set.Iic T ×ˢ Set.univ) := by
  obtain ⟨B, hB, h⟩ := physicalChaosTerm_strip_bound W hlo hhi T
  exact uniform_chaos_of_factorial_bound hlo hB (fun n p hp => h n p.1 hp.1 p.2)

/-- Parseval's identity for the candidate contains exactly the physical
symmetric energy of each kernel, including order zero. -/
theorem physicalChaosCandidate_norm_sq (t : ℝ≥0) (x : ℝ) :
    ‖physicalChaosCandidate W hlo hhi t x‖^2 =
      ∑' n : ℕ, (n.factorial : ℝ) * (physicalSymmetricEnergy H n t x).toReal := by
  let U := physicalChaosCandidate W hlo hhi t x
  have hs := physicalChaosTerm_hasSum W hlo hhi t x
  have h := (innerSL ℝ U).hasSum hs
  have he (n : ℕ) : (innerSL ℝ U) (physicalChaosTerm W hlo hhi n t x) =
      (n.factorial : ℝ) * (physicalSymmetricEnergy H n t x).toReal := by
    change inner ℝ U (spectralWienerIto W hhi n _) = _
    rw [real_inner_comm, spectralWienerIto_expansion_pairing W hhi hs,
      real_inner_self_eq_norm_sq, physicalSymmetricTensor_norm_sq]
    rfl
  rw [← real_inner_self_eq_norm_sq]
  exact (h.congr_fun (fun n => (he n).symm)).tsum_eq.symm

end WXZ
