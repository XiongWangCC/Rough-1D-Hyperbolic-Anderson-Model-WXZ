import WXZ.PhysicalRoughMomentBound
import WXZ.StandardMehlerBound

/-! The physical Wiener–Itô expansion in every finite real Lᵖ and the
uniform moment estimate of Proposition 4.2. -/

noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
universe u

variable {H : ℝ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

private theorem physicalMomentExponent {p : ℝ} (hp : 2 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- All finite p-moments of the solution sample exist throughout the time half-line. -/
theorem physicalCandidateField_all_moments {p : ℝ} (hp : 2 ≤ p) (t : ℝ≥0) (x : ℝ) :
    MemLp ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P :=
  physicalCandidateField_memLp W hlo hhi hp (standardMehlerL2Bound_critical hp) t x

/-- For each real p ≥ 2 the physical chaos sums converge in Lᵖ uniformly over
every finite time strip and over the whole spatial line. -/
theorem physicalChaos_uniform_Lp {p : ℝ} (hp : 2 ≤ p) (T : ℝ≥0) :
    letI := physicalMomentExponent hp
    TendstoUniformlyOn (fun N (z : ℝ≥0 × ℝ) => ∑ n ∈ Finset.range N,
      physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n z.1 z.2)
      (fun z => (physicalCandidateField_all_moments W hlo hhi hp z.1 z.2).toLp _)
      atTop (Set.Iic T ×ˢ Set.univ) :=
  physicalChaosLpTerm_uniform hlo hhi W hp (standardMehlerL2Bound_critical hp) T

/-- The first inequality in (ham_tail) retains the norms of the actual symmetric kernels. -/
theorem physicalChaosLp_tail_kernels {p : ℝ} (hp : 2 ≤ p) (t : ℝ≥0) (x : ℝ)
    {N M : ℕ} (hNM : N ≤ M) :
    letI := physicalMomentExponent hp
    let v := fun n => physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n t x
    ‖(∑ n ∈ Finset.range (M+1), v n) - ∑ n ∈ Finset.range (N+1), v n‖ ≤
      ∑ n ∈ Finset.Ico (N+1) (M+1), (p-1)^((n:ℝ)/2) * Real.sqrt n.factorial *
        ‖physicalSymmetricTensor hlo hhi t.2 n x‖ := by
  have := physicalMomentExponent hp
  let v := fun n => physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n t x
  change ‖(∑ n ∈ Finset.range (M+1), v n) - ∑ n ∈ Finset.range (N+1), v n‖ ≤ _
  rw [← Finset.sum_Ico_eq_sub v (Nat.succ_le_succ hNM)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  change ‖physicalChaosLpTerm hlo hhi W hp _ n t x‖ ≤ _
  rw [physicalChaosLpTerm, Lp.norm_toLp, toReal_eLpNorm]
  exact (spectralWienerIto_hypercontractivity_of_standardMehler W hhi hp
    (standardMehlerL2Bound_critical hp) n _).2

/-- The finite-tail estimate (ham_tail), with indices strictly above N and
up to M inclusive. The constant is uniform also in p and in the noise model. -/
theorem physicalChaosLp_tail {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P) {p : ℝ} (hp : 2 ≤ p) (t : ℝ≥0) (x : ℝ) {N M : ℕ}, N ≤ M →
      letI := physicalMomentExponent hp
      let v := fun n => physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n t x
      ‖(∑ n ∈ Finset.range (M+1), v n) - ∑ n ∈ Finset.range (N+1), v n‖ ≤
        ∑ n ∈ Finset.Ico (N+1) (M+1), (B * Real.sqrt (p-1) * (t:ℝ)^(H+1))^n /
          (n.factorial : ℝ)^(H+1/2) := by
  obtain ⟨B,hB,hbound⟩ := physicalChaosLpTerm_majorant.{u} hlo hhi
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ W p hp t x N M hNM
  have := physicalMomentExponent hp
  let v := fun n => physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n t x
  change ‖(∑ n ∈ Finset.range (M+1), v n) - ∑ n ∈ Finset.range (N+1), v n‖ ≤ _
  rw [← Finset.sum_Ico_eq_sub v (Nat.succ_le_succ hNM)]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun n _ => hbound W hp (standardMehlerL2Bound_critical hp) n t x)

/-- Proposition 4.2. The chaos criterion holds globally, the prescribed noise
has a unique global solution, and its p-norm satisfies (ham_up). -/
theorem physicalRoughMomentProposition {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P),
      let u := physicalCandidateField W hlo hhi
      PhysicalChaosCondition H ⊤ ∧ IsSkorokhodSolutionOn ⊤ W W.divergence u ∧
        (∀ v : SquareIntegrableField P, IsSkorokhodSolutionOn ⊤ W W.divergence v → EqualOnHorizon ⊤ u v) ∧
        ∀ {p : ℝ}, 2 ≤ p → ∀ (t : ℝ≥0) (x : ℝ), MemLp (u.sample t x) (ENNReal.ofReal p) P ∧
          lpNorm (u.sample t x) (ENNReal.ofReal p) P ≤ C * Real.exp (C * MomentLimits.scale H (p,t)) := by
  obtain ⟨C,hC,h⟩ := physicalRoughMomentProposition_of_standardMehler.{u} hlo hhi
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ W
  obtain ⟨hs,hu,hu',hb⟩ := h W
  exact ⟨hs,hu,hu',fun hp => hb hp (standardMehlerL2Bound_critical hp)⟩

/-- At any point before the horizon, the sample of an arbitrary solution
equals that of the global physical chaos field almost surely. -/
theorem IsSkorokhodSolutionOn.sample_ae_physical {T : ℝ≥0∞} {δ : GaussianDivergence W}
    {v : SquareIntegrableField P} (hv : IsSkorokhodSolutionOn T W δ v)
    (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T) :
    v.sample t x =ᵐ[P] (physicalCandidateField W hlo hhi).sample t x := by
  let u := physicalCandidateField W hlo hhi
  have he := hv.equalOnHorizon ((physicalCandidateField_global_solution_of_spectral_bound W hlo hhi).restrictHorizon
    hv.horizon_pos le_top) t x t.2 (by simpa using ht)
  have hv' : ⇑(v.value t x) =ᵐ[P] v.sample t x := (v.memLp t x).coeFn_toLp
  have hu' : ⇑(u.value t x) =ᵐ[P] u.sample t x := (u.memLp t x).coeFn_toLp
  rw [he] at hv'
  exact hv'.symm.trans hu'

/-- The Lᵖ expansion converges to the actual sample of any solution on its own horizon. -/
theorem IsSkorokhodSolutionOn.physicalLp_hasSum {T : ℝ≥0∞} {δ : GaussianDivergence W}
    {v : SquareIntegrableField P} (hv : IsSkorokhodSolutionOn T W δ v)
    {p : ℝ} (hp : 2 ≤ p) (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T) :
    letI := physicalMomentExponent hp
    ∃ h : MemLp (v.sample t x) (ENNReal.ofReal p) P,
      HasSum (fun n => physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n t x)
        (h.toLp _) := by
  have := physicalMomentExponent hp
  have he := hv.sample_ae_physical W hlo hhi t x ht
  have hm := (physicalCandidateField_all_moments W hlo hhi hp t x).ae_eq he.symm
  refine ⟨hm,?_⟩
  have hs := (physicalChaosLpTerm_summable_norm hlo hhi W hp (standardMehlerL2Bound_critical hp) t x).of_norm
  have hae := physicalChaosLpTerm_tsum_ae hlo hhi W hp (standardMehlerL2Bound_critical hp) t x
  rw [← Lp.ext (hae.trans (he.symm.trans hm.coeFn_toLp.symm))]
  exact hs.hasSum

/-- On each closed time strip contained in its horizon, the chaos sums converge
uniformly in Lᵖ to the sample of an arbitrary solution, for all spatial positions. -/
theorem IsSkorokhodSolutionOn.physicalLp_uniform {T : ℝ≥0∞} {δ : GaussianDivergence W}
    {v : SquareIntegrableField P} (hv : IsSkorokhodSolutionOn T W δ v)
    {p : ℝ} (hp : 2 ≤ p) (S : ℝ≥0) (hS : (S : ℝ≥0∞) < T) :
    letI := physicalMomentExponent hp
    let strip := Set.Iic S ×ˢ (Set.univ : Set ℝ)
    ∃ V : strip → Lp ℝ (ENNReal.ofReal p) P,
      (∀ z : strip, ⇑(V z) =ᵐ[P] v.sample z.val.1 z.val.2) ∧
      TendstoUniformly (fun N (z : strip) => ∑ n ∈ Finset.range N,
        physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n z.val.1 z.val.2)
        V atTop := by
  have := physicalMomentExponent hp
  let strip := Set.Iic S ×ˢ (Set.univ : Set ℝ)
  let V (z : strip) := (physicalCandidateField_all_moments W hlo hhi hp z.val.1 z.val.2).toLp _
  refine ⟨V,?_,tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (physicalChaos_uniform_Lp W hlo hhi hp S)⟩
  intro z
  have ht := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show z.val.1 ≤ S from z.property.1)) hS
  exact (MemLp.coeFn_toLp _).trans (hv.sample_ae_physical W hlo hhi z.val.1 z.val.2 ht).symm

/-- The same constant depending only on H works for all local and global
solutions, with arbitrary realizations of the divergence of the given noise. -/
theorem physicalRoughMomentBound_all_solutions {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P) {T : ℝ≥0∞} {δ : GaussianDivergence W} {v : SquareIntegrableField P},
      IsSkorokhodSolutionOn T W δ v → ∀ {p : ℝ}, 2 ≤ p → ∀ (t : ℝ≥0) (x : ℝ), (t : ℝ≥0∞) < T →
        MemLp (v.sample t x) (ENNReal.ofReal p) P ∧
        lpNorm (v.sample t x) (ENNReal.ofReal p) P ≤ C * Real.exp (C * MomentLimits.scale H (p,t)) := by
  obtain ⟨C,hC,hbound⟩ := physicalRoughMomentProposition.{u} hlo hhi
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ W T δ v hv p hp t x ht
  have he := hv.sample_ae_physical W hlo hhi t x ht
  obtain ⟨hm,hb⟩ := (hbound W).2.2.2 hp t x
  refine ⟨hm.ae_eq he.symm,?_⟩
  simpa only [← toReal_eLpNorm, eLpNorm_congr_ae he] using hb

end WXZ
