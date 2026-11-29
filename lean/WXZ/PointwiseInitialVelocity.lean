import WXZ.ChaosSolvabilityCriterion
import WXZ.FirstVelocityEnergy

/-! Pointwise initial velocity of the solution.  The full spatial line shares
the same small-time upper bound, while the first chaos gives a pointwise
lower bound independently of all higher-order coefficients. -/

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option backward.isDefEq.respectTransparency false
namespace WXZ

/-- Standard deviation of the physical chaos of order n at unit time. -/
def unitChaosNorm (H : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n.factorial * (physicalSymmetricEnergy H n 1 0).toReal)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)

theorem physicalChaosTerm_norm_unit {cap : ℝ} [Fact (cap ≤ 1)] (hhi : H < cap) (n : ℕ) (x : ℝ) :
    ‖physicalChaosTerm W hlo hhi n 1 x‖ = unitChaosNorm H n := by
  rw [← Real.sqrt_sq (norm_nonneg _), physicalChaosTerm, spectralWienerIto_norm_sq,
    physicalSymmetricTensor_norm_sq]
  change Real.sqrt (n.factorial * (physicalSymmetricEnergy H n 1 x).toReal) = _
  rw [physicalSymmetricEnergy_independent_of_space H n 1 x 0]
  rfl

include W hlo hhi in
private theorem summable_unitChaosNorm : Summable (unitChaosNorm H) := by
  obtain ⟨B, hB, hb⟩ := physicalChaosTerm_strip_bound W hlo hhi 1
  apply Summable.of_nonneg_of_le (fun n => Real.sqrt_nonneg _)
    (fun n => (physicalChaosTerm_norm_unit W hlo hhi n 0).symm.le.trans (hb n 1 le_rfl 0))
    (summable_pow_div_factorial_rpow hB (show 0 < H+1/2 by linarith))

/-- Difference quotient for a fixed global solution, measured pointwise in L². -/
def pointwiseVelocityNorm (u : SquareIntegrableField P) (t x : ℝ) : ℝ :=
  ‖t⁻¹ • (u.value t x - unitField P)‖

variable {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn ⊤ W δ u)

include W hlo hhi hu

private theorem solution_value_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    u.value t x = physicalChaosCandidate W hlo hhi t.toNNReal x := by
  simpa only [Real.coe_toNNReal _ ht] using hu.eq_physicalChaosCandidate W hlo hhi
    (physicalCandidateField_global_solution W hlo hhi) t.toNNReal x ENNReal.coe_lt_top

/-- The constant in the small-time bound is a deterministic series at unit
time; it is the same for all x and all realizations of the Gaussian field. -/
theorem pointwiseVelocityNorm_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x : ℝ) :
    pointwiseVelocityNorm u t x ≤ t^H * (∑' m : ℕ, unitChaosNorm H (m+1)) := by
  let a := t^(H+1)
  have ha : 0 ≤ a := Real.rpow_nonneg ht.le _
  have ha1 : a ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith)
  have hM := (summable_nat_add_iff 1).mpr (summable_unitChaosNorm W hlo hhi)
  let v (m : ℕ) := physicalChaosTerm W hlo hhi (m+1) t.toNNReal x
  have hm (m : ℕ) : ‖v m‖ ≤ a * unitChaosNorm H (m+1) := by
    dsimp only [v]
    rw [physicalChaosTerm_norm_dilate_one W hlo hhi _ (Real.toNNReal_pos.mpr ht),
      Real.coe_toNNReal _ ht.le, physicalChaosTerm_norm_unit W hlo hhi, pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha (pow_le_one₀ ha ha1)) (Real.sqrt_nonneg _)
  have hs := (physicalChaosTerm_hasSum W hlo hhi t.toNNReal x).summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, physicalChaosTerm_zero_order] at hs
  change unitField P + ∑' m, v m = physicalChaosCandidate W hlo hhi t.toNNReal x at hs
  rw [pointwiseVelocityNorm, solution_value_eq W hlo hhi hu ht.le x, ← hs, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have hi := Summable.of_nonneg_of_le (fun m => norm_nonneg (v m)) hm (hM.mul_left a)
  have hb := (norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum hm (hM.mul_left a)).trans_eq
    (hM.tsum_mul_left a))
  apply (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.le)).trans_eq
  rw [← mul_assoc, show t⁻¹ * a = t^H by
    rw [show a = t^H * t from Real.rpow_add_one ht.ne' _, mul_left_comm, inv_mul_cancel₀ ht.ne', mul_one]]

/-- For positive H the pointwise difference quotients converge to zero
uniformly in space as time decreases to zero. -/
theorem pointwiseVelocityNorm_uniform_zero (hpos : 0 < H) :
    Tendsto (fun t : ℝ => ⨆ x : ℝ, pointwiseVelocityNorm u t x) (𝓝[>] 0) (𝓝 0) := by
  let C := ∑' m : ℕ, unitChaosNorm H (m+1)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    by
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht h1
      exact ⟨ht, h1.le⟩
  apply squeeze_zero' (g := fun t : ℝ => t^H*C)
  · filter_upwards [hsmall] with t ht
    have hb : BddAbove (Set.range (pointwiseVelocityNorm u t)) :=
      ⟨_, forall_mem_range.mpr (pointwiseVelocityNorm_le W hlo hhi hu ht.1 ht.2)⟩
    exact (norm_nonneg _).trans (le_ciSup hb 0)
  · filter_upwards [hsmall] with t ht
    exact ciSup_le (pointwiseVelocityNorm_le W hlo hhi hu ht.1 ht.2)
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Real.zero_rpow hpos.ne'] using!
      ((Real.continuous_rpow_const hpos.le).mul continuous_const : Continuous (fun t : ℝ => t^H*C)).tendsto 0

/-- Orthogonal projection onto the first chaos gives the obstruction. -/
theorem firstChaos_le_pointwiseVelocityNorm {t : ℝ} (ht : 0 < t) (x : ℝ) :
    t^H * unitChaosNorm H 1 ≤ pointwiseVelocityNorm u t x := by
  let Z := physicalChaosTerm W hlo hhi 1 t.toNNReal x
  let U := physicalChaosCandidate W hlo hhi t.toNNReal x
  have h₁ : inner ℝ Z U = ‖Z‖^2 := by
    rw [show ‖Z‖^2 = inner ℝ Z Z from (real_inner_self_eq_norm_sq _).symm]
    exact (spectralWienerIto_expansion_pairing W hhi (physicalChaosTerm_hasSum W hlo hhi t.toNNReal x)
      1 _).trans (spectralWienerIto_inner W hhi 1 _ _).symm
  have h₀ : inner ℝ Z (unitField P) = 0 := by
    rw [← physicalChaosTerm_zero_order W hlo hhi t.toNNReal x]
    exact spectralWienerIto_cross_inner W hhi (by decide : (1:ℕ) ≠ 0) _ _
  have h₂ := real_inner_le_norm Z (U - unitField P)
  rw [inner_sub_right, h₁, h₀, sub_zero, sq] at h₂
  have hz : ‖Z‖ ≤ ‖U - unitField P‖ := by
    rcases (norm_nonneg Z).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left h₂ h
  have hb := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ht.le)
  unfold Z at hb
  rw [physicalChaosTerm_norm_dilate_one W hlo hhi _ (Real.toNNReal_pos.mpr ht),
    Real.coe_toNNReal _ ht.le, pow_one, physicalChaosTerm_norm_unit W hlo hhi,
    ← mul_assoc, Real.rpow_add_one ht.ne', mul_left_comm t⁻¹, inv_mul_cancel₀ ht.ne', mul_one] at hb
  simpa only [pointwiseVelocityNorm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    solution_value_eq W hlo hhi hu ht.le x, U] using hb

/-- The lower bound in Remark 4.3 with its explicit Fourier constant. -/
theorem pointwiseVelocityNorm_sq_lower {t : ℝ} (ht : 0 < t) (x : ℝ) :
    t^(2*H) * firstVelocityEnergy H ≤ pointwiseVelocityNorm u t x ^ 2 := by
  have h := firstChaos_le_pointwiseVelocityNorm W hlo hhi hu ht x
  have ha : 0 ≤ t^H * unitChaosNorm H 1 :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.sqrt_nonneg _)
  have hs := pow_le_pow_left₀ ha h 2
  have he := physicalChaosTerm_one_norm_sq W hlo hhi 0
  rw [physicalChaosTerm_norm_unit W hlo hhi] at he
  rw [mul_pow, he, ← Real.rpow_mul_natCast ht.le] at hs
  simpa only [Nat.cast_ofNat, mul_comm H 2] using hs

/-- Below zero the norm diverges at every spatial point as time decreases to zero. -/
theorem pointwiseVelocityNorm_tendsto_atTop_of_neg (hneg : H < 0) (x : ℝ) :
    Tendsto (fun t : ℝ => pointwiseVelocityNorm u t x) (𝓝[>] 0) atTop := by
  have hpos := firstVelocityEnergy_pos hlo hhi
  have he := physicalChaosTerm_one_norm_sq W hlo hhi 0
  rw [physicalChaosTerm_norm_unit W hlo hhi] at he
  have hc : 0 < unitChaosNorm H 1 := by
    have hnonneg : 0 ≤ unitChaosNorm H 1 := Real.sqrt_nonneg _
    rcases hnonneg.eq_or_lt with h | h
    · rw [← h, zero_pow (by decide : 2 ≠ 0)] at he
      exact False.elim ((ne_of_lt hpos) he)
    · exact h
  apply tendsto_atTop_mono' (𝓝[>] (0:ℝ)) (f₁ := fun t : ℝ => t^H * unitChaosNorm H 1)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact firstChaos_le_pointwiseVelocityNorm W hlo hhi hu ht x
  · exact (tendsto_rpow_neg_nhdsGT_zero hneg).atTop_mul_const hc

/-- At the critical velocity parameter H = 0, the squared norm stays
above the positive Fourier integral at every positive time. -/
theorem pointwiseVelocityNorm_critical (hzero : H = 0) (x : ℝ) :
    0 < firstVelocityEnergy H ∧ ∀ t : ℝ, 0 < t →
      firstVelocityEnergy H ≤ pointwiseVelocityNorm u t x ^ 2 := by
  refine ⟨firstVelocityEnergy_pos hlo hhi, fun t ht => ?_⟩
  simpa only [hzero, mul_zero, Real.rpow_zero, one_mul] using
    pointwiseVelocityNorm_sq_lower W hlo hhi hu ht x

/-- The pointwise initial velocity fails throughout the nonpositive part of
the solvability interval, although the Schwartz-tested trace holds there. -/
theorem pointwiseVelocityNorm_not_tendsto_zero (hH : H ≤ 0) (x : ℝ) :
    ¬ Tendsto (fun t : ℝ => pointwiseVelocityNorm u t x) (𝓝[>] 0) (𝓝 0) := by
  rcases hH.lt_or_eq with h | h
  · exact not_tendsto_nhds_of_tendsto_atTop (pointwiseVelocityNorm_tendsto_atTop_of_neg W hlo hhi hu h x) 0
  · intro hz
    obtain ⟨hc, hle⟩ := pointwiseVelocityNorm_critical W hlo hhi hu h x
    have hsq : Tendsto (fun t : ℝ => pointwiseVelocityNorm u t x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hz.pow 2
    apply hc.not_ge
    apply ge_of_tendsto hsq
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hle t ht

end WXZ
