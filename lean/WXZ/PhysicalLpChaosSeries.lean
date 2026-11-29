import WXZ.MehlerChaosHypercontractivity
import WXZ.PhysicalCandidateField
import WXZ.PhysicalInitialTrace

/-! Summability of the physical Wiener–Itô expansion in each finite real
Lᵖ, with a common factorial majorant throughout each finite space-time strip. -/

noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

universe u

variable {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

private theorem physicalChaosL2_majorant :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (W : SpatialGaussianField H P) (n : ℕ) (t : ℝ≥0) (x : ℝ),
      ‖physicalChaosTerm W hlo hhi n t x‖ ≤
        (B * (t : ℝ)^(H+1))^n / (n.factorial : ℝ)^(H+1/2) := by
  obtain ⟨K,hK,h⟩ := physicalTensor_gamma_factorial_bounds H hlo hhi
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro Ω _ P _ W n t x
  cases n with
  | zero =>
    rw [physicalChaosTerm_zero_order, unitField, Lp.norm_toLp, toReal_eLpNorm]
    simp [lpNorm_const (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by infer_instance : NeZero P).out]
  | succ m =>
    let n := m+1
    rcases eq_or_lt_of_le t.2 with hz|ht
    · have ht0 : t = 0 := NNReal.coe_eq_zero.mp hz.symm
      subst t
      rw [physicalChaosTerm_zero_time, norm_zero]
      positivity
    · have hk := h n (Nat.succ_pos m) 1 zero_le_one x
      have he := hk.1.trans hk.2.2
      simp only [Real.one_rpow, mul_one] at he
      have hb := wienerIto_factorial_majorant W hK.le hhi n _ he
      rw [physicalChaosTerm_norm_dilate_one W hlo hhi _ (show 0 < t from ht)]
      change ‖physicalChaosTerm W hlo hhi n 1 x‖ ≤ _ at hb
      change ((t : ℝ)^(H+1))^n * ‖physicalChaosTerm W hlo hhi n 1 x‖ ≤ _
      have htpos : 0 ≤ ((t : ℝ)^(H+1))^n := by positivity
      apply (mul_le_mul_of_nonneg_left hb htpos).trans_eq
      change _ = (Real.sqrt K * (t : ℝ)^(H+1))^n / (n.factorial : ℝ)^(H+1/2)
      rw [mul_pow, ← mul_div_assoc, mul_comm (((t : ℝ)^(H+1))^n)]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Exponent
variable (W : SpatialGaussianField H P) {p : ℝ} (hp : 2 ≤ p)
  (hc : StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p))

include hp in
private theorem chaosLpFact : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- The physical integral of order n viewed in the higher moment space. -/
def physicalChaosLpTerm (n : ℕ) (t : ℝ≥0) (x : ℝ) : Lp ℝ (ENNReal.ofReal p) P :=
  (spectralWienerIto_hypercontractivity_of_standardMehler W hhi hp hc n
    (physicalSymmetricTensor hlo hhi t.2 n x)).1.toLp _

theorem physicalChaosLpTerm_ae (n : ℕ) (t : ℝ≥0) (x : ℝ) :
    ⇑(physicalChaosLpTerm hlo hhi W hp hc n t x) =ᵐ[P] ⇑(physicalChaosTerm W hlo hhi n t x) :=
  MemLp.coeFn_toLp _

private theorem chaosLpTerm_bound (n : ℕ) (t : ℝ≥0) (x : ℝ) :
    ‖physicalChaosLpTerm hlo hhi W hp hc n t x‖ ≤
      (Real.sqrt (p-1))^n * ‖physicalChaosTerm W hlo hhi n t x‖ := by
  obtain ⟨F,he⟩ := physicalChaosTerm_mem_homogeneousChaos W hlo hhi n t x
  have hb := (homogeneousChaos_hypercontractivity_of_finite W hp
    (finiteWickHypercontractivity_of_standardMehler W hp hc n) F).2
  rw [he, show (n : ℝ)/2 = (1/2 : ℝ)*n by ring,
    Real.rpow_mul_natCast (show 0 ≤ p-1 by linarith), ← Real.sqrt_eq_rpow] at hb
  rw [physicalChaosLpTerm, Lp.norm_toLp, toReal_eLpNorm]
  exact hb

end Exponent

/-- One constant depending only on H gives all pointwise term estimates, uniformly
over the probability space, the given noise, the moment exponent and the spatial point. -/
theorem physicalChaosLpTerm_majorant :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (W : SpatialGaussianField H P) {p : ℝ} (hp : 2 ≤ p)
      (hc : StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p))
      (n : ℕ) (t : ℝ≥0) (x : ℝ), ‖physicalChaosLpTerm hlo hhi W hp hc n t x‖ ≤
        (B * Real.sqrt (p-1) * (t : ℝ)^(H+1))^n / (n.factorial : ℝ)^(H+1/2) := by
  obtain ⟨B,hB,h⟩ := physicalChaosL2_majorant.{u} hlo hhi
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ W p hp hc n t x
  apply (chaosLpTerm_bound hlo hhi W hp hc n t x).trans
  convert mul_le_mul_of_nonneg_left (h W n t x)
    (pow_nonneg (Real.sqrt_nonneg (p-1)) n) using 1
  ring

section Exponent
variable (W : SpatialGaussianField H P) {p : ℝ} (hp : 2 ≤ p)
  (hc : StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p))

/-- Absolute summability in Lᵖ at each physical point. -/
theorem physicalChaosLpTerm_summable_norm (t : ℝ≥0) (x : ℝ) :
    Summable (fun n => ‖physicalChaosLpTerm hlo hhi W hp hc n t x‖) := by
  obtain ⟨B,hB,h⟩ := physicalChaosLpTerm_majorant.{u} hlo hhi
  have := chaosLpFact hp
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h W hp hc n t x)
    (summable_pow_div_factorial_rpow (by positivity) (by linarith : 0 < H+1/2))

/-- The Lᵖ sum agrees almost surely with the sample of the L² candidate. -/
theorem physicalChaosLpTerm_tsum_ae (t : ℝ≥0) (x : ℝ) :
    letI := chaosLpFact hp
    ⇑(∑' n, physicalChaosLpTerm hlo hhi W hp hc n t x) =ᵐ[P]
      (physicalCandidateField W hlo hhi).sample t x := by
  have := chaosLpFact hp
  let v := fun n => physicalChaosLpTerm hlo hhi W hp hc n t x
  let w := fun n => physicalChaosTerm W hlo hhi n t x
  have hv : Summable v := (physicalChaosLpTerm_summable_norm hlo hhi W hp hc t x).of_norm
  have hV := tendstoInMeasure_of_tendsto_Lp hv.hasSum.tendsto_sum_nat
  have hW := tendstoInMeasure_of_tendsto_Lp (physicalChaosTerm_hasSum W hlo hhi t x).tendsto_sum_nat
  have hS (k : ℕ) : ⇑(∑ n ∈ Finset.range k, v n) =ᵐ[P] ⇑(∑ n ∈ Finset.range k, w n) := by
    apply (Lp.coeFn_finsetSum _ v).trans
    apply EventuallyEq.trans _ (Lp.coeFn_finsetSum _ w).symm
    exact eventuallyEq_sum (fun n _ => physicalChaosLpTerm_ae hlo hhi W hp hc n t x)
  have he := tendstoInMeasure_ae_unique (hV.congr_left hS) hW
  have hsample := ((physicalCandidateField W hlo hhi).memLp t x).coeFn_toLp
  change ⇑((physicalCandidateField W hlo hhi).value t x) =ᵐ[P] _ at hsample
  rw [physicalCandidateField_value, Real.toNNReal_coe] at hsample
  exact he.trans hsample

theorem physicalCandidateField_memLp (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H)
    (hhi : H < cap) (hp : 2 ≤ p)
    (hc : StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p)) (t : ℝ≥0) (x : ℝ) :
    MemLp ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P := by
  have := chaosLpFact hp
  exact (Lp.memLp _).ae_eq (physicalChaosLpTerm_tsum_ae hlo hhi W hp hc t x)

/-- Natural partial sums converge in Lᵖ uniformly on the whole strip, with
the actual solution sample as their limit. -/
theorem physicalChaosLpTerm_uniform (T : ℝ≥0) :
    letI := chaosLpFact hp
    TendstoUniformlyOn
      (fun N (z : ℝ≥0 × ℝ) => ∑ n ∈ Finset.range N, physicalChaosLpTerm hlo hhi W hp hc n z.1 z.2)
      (fun z => (physicalCandidateField_memLp W hlo hhi hp hc z.1 z.2).toLp _)
      atTop (Set.Iic T ×ˢ Set.univ) := by
  have := chaosLpFact hp
  obtain ⟨B,hB,h⟩ := physicalChaosLpTerm_majorant.{u} hlo hhi
  have he (z : ℝ≥0 × ℝ) : (physicalCandidateField_memLp W hlo hhi hp hc z.1 z.2).toLp _ =
      ∑' n, physicalChaosLpTerm hlo hhi W hp hc n z.1 z.2 := by
    exact Lp.ext ((MemLp.coeFn_toLp _).trans (physicalChaosLpTerm_tsum_ae hlo hhi W hp hc z.1 z.2).symm)
  simp_rw [he]
  apply uniform_chaos_of_factorial_bound (b := B * Real.sqrt (p-1) * (T : ℝ)^(H+1)) hlo (by positivity)
  intro n z hz
  apply (h W hp hc n z.1 z.2).trans
  gcongr
  · linarith
  · exact hz.1

end Exponent

/-- The same factorial series bounds the norm of the sample itself. -/
theorem physicalChaosLp_majorant :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (W : SpatialGaussianField H P) {p : ℝ} (_hp : 2 ≤ p)
      (_hc : StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p)) (t : ℝ≥0) (x : ℝ),
      lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P ≤
        ∑' n : ℕ, (B * Real.sqrt (p-1) * (t : ℝ)^(H+1))^n / (n.factorial : ℝ)^(H+1/2) := by
  obtain ⟨B,hB,h⟩ := physicalChaosLpTerm_majorant.{u} hlo hhi
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ W p hp hc t x
  have := chaosLpFact hp
  let v := fun n => physicalChaosLpTerm hlo hhi W hp hc n t x
  have he : lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P =
      ‖∑' n, v n‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae (physicalChaosLpTerm_tsum_ae hlo hhi W hp hc t x)]
  have hi := physicalChaosLpTerm_summable_norm hlo hhi W hp hc t x
  rw [he]
  exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum (fun n => h W hp hc n t x)
    (summable_pow_div_factorial_rpow (by positivity) (by linarith : 0 < H+1/2)))

end WXZ
