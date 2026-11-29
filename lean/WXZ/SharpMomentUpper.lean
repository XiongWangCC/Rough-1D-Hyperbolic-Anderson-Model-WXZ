import WXZ.GlobalMomentBounds
import WXZ.PointwiseInitialVelocity
import WXZ.BrownianMoments
import WXZ.SmoothVariational

/-! From the unit-time symmetric kernel estimate of Lemma 5.4 to the uniform
upper bound in Proposition 5.1 for the actual physical chaos field. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- Exactly the estimate (ieq_claim) at unit time and spatial point zero,
with the tensor and the variational leading constant of the actual model. -/
def SharpUnitKernelBound {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖ ^ 2 ≤ C / (n.factorial : ℝ) ^ (2*H+2) *
      (2 * leadingConstant H (variationalSupremum H 1) / (1+2*H) + δ) ^ ((1+2*H)*(n:ℝ))

/-- The Brownian exponential moment and signed-moment comparison in the paper
imply the sharp coefficient estimate for the physical, symmetrized wave tensor. -/
theorem sharpUnitKernelBound_of_brownian_comparison {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {H : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hexp : ∀ lam : ℝ, 0 < lam → lam < (2 / variationalSupremum H 1)^((1+H)/2) →
      Integrable (fun ω => Real.exp (lam * Real.sqrt |Y ω|)) μ)
    {A : ℝ} (hA : 0 < A) (hbrown : ∀ n : ℕ, 0 < n →
      ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤
        A * (n:ℝ)^m / (n.factorial : ℝ)^(2*H+4) *
        ((2:ℝ)^(H-1)/(1+H)^(2+2*H))^n * ∫ ω, (Y ω)^n ∂μ) :
    SharpUnitKernelBound hlo hhi := by
  intro δ hδ
  exact coefficient_bound_of_brownian_comparison hY hlo (variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)).1
    hexp hA hbrown hδ

private theorem unitChaos_bound {H C B : ℝ} (hlo : -(1/4:ℝ)<H) (hhi : H < cap)
    (hC : 0 < C) (hB : 0 < B) (n : ℕ)
    (h : ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤
      C/(n.factorial:ℝ)^(2*H+2) * B^((1+2*H)*(n:ℝ))) :
    unitChaosNorm H n ≤ Real.sqrt C * (B^n/(n.factorial:ℝ))^(H+1/2) := by
  have hf : 0 < (n.factorial:ℝ) := by positivity
  rw [physicalSymmetricTensor_norm_sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [unitChaosNorm, Real.sq_sqrt (mul_nonneg hf.le ENNReal.toReal_nonneg)]
  apply (mul_le_mul_of_nonneg_left h hf.le).trans_eq
  rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_mul_natCast (div_nonneg (pow_nonneg hB.le _) hf.le),
    show (H+1/2)*(2:ℕ) = 1+2*H by push_cast; ring, Real.div_rpow (pow_nonneg hB.le _) hf.le,
    ← Real.rpow_pow_comm hB.le (1+2*H) n, ← Real.rpow_mul_natCast hB.le,
    show 2*H+2 = (1+2*H)+1 by ring, Real.rpow_add_one hf.ne']
  field_simp

private theorem scale_rpow_half {H p : ℝ} (hlo : -(1/4:ℝ)<H) (hp : 2 ≤ p) (t : ℝ≥0) :
    (MomentLimits.scale H (p,t))^(H+1/2) = Real.sqrt (p-1) * (t:ℝ)^(H+1) := by
  have hp₀ : 0 ≤ p-1 := by linarith
  have hd : (2*H+1) ≠ 0 := by linarith
  have ht₀ : 0 ≤ (t:ℝ) := t.2
  have h₁ : (1/(2*H+1))*(H+1/2) = (1/2:ℝ) := by field_simp
  have h₂ : ((2*H+2)/(2*H+1))*(H+1/2) = H+1 := by field_simp
  calc
    _ = ((p-1)^(1/(2*H+1)))^(H+1/2) * (((t:ℝ)^((2*H+2)/(2*H+1)))^(H+1/2)) :=
      Real.mul_rpow (Real.rpow_nonneg hp₀ _) (Real.rpow_nonneg ht₀ _)
    _ = _ := by rw [← Real.rpow_mul hp₀, ← Real.rpow_mul ht₀, h₁,h₂,Real.sqrt_eq_rpow]

universe u
variable {H : ℝ} (hlo : -(1/4:ℝ)<H) (hhi : H < cap)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem scaled_unitChaos (W : SpatialGaussianField H P) (n : ℕ) (t : ℝ≥0) (x : ℝ) :
    ‖physicalChaosTerm W hlo hhi n t x‖ = ((t:ℝ)^(H+1))^n * unitChaosNorm H n := by
  rcases eq_or_lt_of_le t.2 with hz | ht
  · have ht : t = 0 := NNReal.coe_injective hz.symm
    subst t
    cases n with
    | zero =>
      rw [← physicalChaosTerm_norm_unit W hlo hhi 0 0, physicalChaosTerm_zero_order,
        physicalChaosTerm_zero_order, pow_zero, one_mul]
    | succ n =>
      rw [physicalChaosTerm_zero_time, norm_zero, NNReal.coe_zero, Real.zero_rpow (by linarith : H+1 ≠ 0),
        zero_pow (Nat.succ_ne_zero _), zero_mul]
  · rw [physicalChaosTerm_norm_dilate_one W hlo hhi _ (show 0 < t from ht), physicalChaosTerm_norm_unit]

private theorem sharp_chaos_term (W : SpatialGaussianField H P) {p : ℝ} (hp : 2 ≤ p)
    {B C : ℝ} (hB : 0 < B) (n : ℕ)
    (hunit : unitChaosNorm H n ≤ Real.sqrt C * (B^n/(n.factorial:ℝ))^(H+1/2))
    (t : ℝ≥0) (x : ℝ) :
    ‖physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n t x‖ ≤
      Real.sqrt C * (((B * MomentLimits.scale H (p,t))^n)/(n.factorial:ℝ))^(H+1/2) := by
  let s := MomentLimits.scale H (p,t)
  have hs : 0 ≤ s := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg t.2 _)
  obtain ⟨F,he⟩ := physicalChaosTerm_mem_homogeneousChaos W hlo hhi n t x
  have hb := (homogeneousChaos_hypercontractivity_of_finite W hp
    (finiteWickHypercontractivity_of_standardMehler W hp (standardMehlerL2Bound_critical hp) n) F).2
  rw [he, show (n:ℝ)/2 = (1/2:ℝ)*n by ring, Real.rpow_mul_natCast (by linarith : 0 ≤ p-1),
    ← Real.sqrt_eq_rpow, scaled_unitChaos hlo hhi W n t x] at hb
  rw [physicalChaosLpTerm,Lp.norm_toLp,toReal_eLpNorm]
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hunit (by positivity : 0 ≤ ((t:ℝ)^(H+1))^n))
    (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq
  change _ = Real.sqrt C * ((B*s)^n / (n.factorial:ℝ))^(H+1/2)
  rw [mul_pow, mul_div_right_comm, Real.mul_rpow (div_nonneg (pow_nonneg hB.le _) (Nat.cast_nonneg _)) (pow_nonneg hs _),
    ← Real.rpow_pow_comm hs (H+1/2) n, show s^(H+1/2) = _ from scale_rpow_half hlo hp t, mul_pow]
  ring

/-- A uniform exponential rate for the solution with an arbitrary positive
coefficient rate. This keeps the moment parameter available in Remark 1.7. -/
theorem physicalMoment_upper_of_coefficient_rate {K : ℝ} (hK : 0 < K)
    (hcoef : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤ C/(n.factorial:ℝ)^(2*H+2) *
        (2*K/(1+2*H)+δ)^((1+2*H)*(n:ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P) {p : ℝ} (_hp : 2 ≤ p) (t : ℝ≥0) (x : ℝ),
      lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P ≤
        C * Real.exp ((K + ε) * MomentLimits.scale H (p,t)) := by
  let a := H+1/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < 1+2*H := by linarith
  let δ := ε/(2*a)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) ha)
  let B := 2*K/(1+2*H)+δ
  have hB : 0 < B := add_pos (div_pos (mul_pos (by norm_num) hK) hd) hδ
  obtain ⟨C,hC,hn⟩ := hcoef δ hδ
  let η := ε/(2*B)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hB)
  obtain ⟨D,hD,hseries⟩ := factorial_power_series_exp_slack ha hη
  have eq₁ : (a+η)*B = K+ε := by
    have hB' : a*B = K+ε/2 := by
      dsimp only [B,δ]
      rw [show 1+2*H = 2*a by dsimp [a]; ring]
      field_simp [ha.ne']
    dsimp only [η]
    rw [add_mul,hB']
    field_simp [hB.ne']
    ring
  refine ⟨max 1 (Real.sqrt C*D), le_max_left _ _, ?_⟩
  intro Ω _ P _ W p hp t x
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  let s := MomentLimits.scale H (p,t)
  have hs : 0 ≤ s := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg t.2 _)
  let v := fun n => physicalChaosLpTerm hlo hhi W hp (standardMehlerL2Bound_critical hp) n t x
  have he : lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P = ‖∑' n, v n‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae (physicalChaosLpTerm_tsum_ae hlo hhi W hp
      (standardMehlerL2Bound_critical hp) t x)]
  have hbound (n : ℕ) : ‖v n‖ ≤ Real.sqrt C * ((B*s)^n/(n.factorial:ℝ))^a :=
    sharp_chaos_term hlo hhi W hp hB n (unitChaos_bound hlo hhi hC hB n (hn n)) t x
  have hbs : 0 ≤ B*s := mul_nonneg hB.le hs
  have hsum := (factorial_power_series_bound ha (by norm_num : (1:ℝ)<2) hbs).1
  have hv := physicalChaosLpTerm_summable_norm hlo hhi W hp (standardMehlerL2Bound_critical hp) t x
  rw [he]
  calc
    _ ≤ ∑' n, ‖v n‖ := norm_tsum_le_tsum_norm hv
    _ ≤ ∑' n : ℕ, Real.sqrt C * ((B*s)^n/(n.factorial:ℝ))^a :=
      hv.tsum_le_tsum hbound (hsum.mul_left _)
    _ ≤ Real.sqrt C * (D * Real.exp ((a+η)*(B*s))) := by
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hseries _ hbs) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc (a+η), eq₁, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The M13 input for the physical time-one kernels gives the sharp uniform
upper half of Proposition 5.1 for every noise realization and every p ≥ 2. -/
theorem physicalMoment_sharp_upper (hcoef : SharpUnitKernelBound hlo hhi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P) {p : ℝ} (_hp : 2 ≤ p) (t : ℝ≥0) (x : ℝ),
      lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P ≤
        C * Real.exp ((leadingConstant H (variationalSupremum H 1) + ε) * MomentLimits.scale H (p,t)) := by
  have hd : 0 < 1+2*H := by linarith
  have hG := (variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)).1
  have hK : 0 < leadingConstant H (variationalSupremum H 1) := by
    unfold leadingConstant VariationalConstant.optimizer
    exact mul_pos (div_pos hd (by norm_num)) (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr hG) (by linarith)) _)
  exact physicalMoment_upper_of_coefficient_rate hlo hhi hK hcoef hε

end WXZ
