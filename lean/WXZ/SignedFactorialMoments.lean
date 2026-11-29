import WXZ.ExactSolutionMoments

/-! The two-sided signed moment estimate of WXZ, Lemma 3.5. For the lower
bound, count permutations whose cumulative frequencies lie in alternating
unit intervals. Each such event has volume one inside the same cube. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WXZ.BrownianModel

private def band (j : ℕ) : Set ℝ :=
  if j % 2 = 0 then Icc (-2) (-1) else Icc 1 2

private theorem band_measurable (j : ℕ) : MeasurableSet (band j) := by
  unfold band
  split <;> exact measurableSet_Icc

private theorem band_volume (j : ℕ) : volume (band j) = 1 := by
  unfold band
  split <;> norm_num [Real.volume_Icc]

private theorem band_sq_le {j : ℕ} {x : ℝ} (hx : x ∈ band j) : x^2 ≤ 4 := by
  unfold band at hx
  split at hx <;> rcases hx with ⟨hl,hu⟩ <;> nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

private theorem alternating_difference {n : ℕ} {η : Fin n → ℝ} (h : ∀ j : Fin n, η j ∈ band j.val)
    (j : Fin n) : 1 ≤ |η j - previousFrequency η j| ∧ |η j - previousFrequency η j| ≤ 4 := by
  have hj := h j
  unfold previousFrequency
  split_ifs with hz
  · simp [band, hz] at hj
    rw [sub_zero, abs_of_nonpos (by linarith [hj.2])]
    constructor <;> linarith [hj.1, hj.2]
  · let k := FrequencySheets.predecessor j
    have hk := h k
    have hv : k.val = j.val - 1 := rfl
    change 1 ≤ |η j - η k| ∧ |η j - η k| ≤ 4
    by_cases he : j.val % 2 = 0
    · have hodd : k.val % 2 ≠ 0 := by omega
      simp [band, he, hodd] at hj hk
      rw [abs_of_nonpos (by linarith [hj.2,hk.1])]
      constructor <;> linarith [hj.1,hj.2,hk.1,hk.2]
    · have heven : k.val % 2 = 0 := by omega
      simp [band, he, heven] at hj hk
      rw [abs_of_nonneg (by linarith [hj.1,hk.2])]
      constructor <;> linarith [hj.1,hj.2,hk.1,hk.2]

private def permEvent {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  (fun ξ => cumulativeFrequency (ξ ∘ σ)) ⁻¹' (univ.pi fun j : Fin n => band j.val)

private theorem permEvent_measure {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (permEvent σ) ∧ volume (permEvent σ) = 1 := by
  have hp : MeasurePreserving (fun ξ : Fin n → ℝ => ξ ∘ σ) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).symm
  have hc := (cumulativeFrequency_measurePreserving n).comp hp
  have hr := MeasurableSet.univ_pi (fun j : Fin n => band_measurable j.val)
  refine ⟨hr.preimage hc.measurable, ?_⟩
  simpa only [permEvent, Function.comp_def, volume_pi_pi, band_volume, Finset.prod_const_one]
    using hc.measure_preimage hr.nullMeasurableSet

private theorem permEvent_bounds {n : ℕ} {σ : Equiv.Perm (Fin n)} {ξ : Fin n → ℝ}
    (h : ξ ∈ permEvent σ) :
    (∀ j, 1 ≤ |ξ j| ∧ |ξ j| ≤ 4) ∧
    (1/5:ℝ)^n ≤ ∏ j, (1+(cumulativeFrequency (ξ ∘ σ) j)^2)⁻¹ := by
  have hη := mem_univ_pi.mp h
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    simpa only [difference_cumulativeFrequency,Function.comp_apply] using alternating_difference hη i
  · calc
      _ = ∏ _ : Fin n, (1/5:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => by
        rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
        linarith [band_sq_le (hη j)])

private def eventCount {n : ℕ} (ξ : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (permEvent σ).indicator (fun _ => (1:ℝ)) ξ

private theorem eventCount_nonneg {n : ℕ} (ξ : Fin n → ℝ) : 0 ≤ eventCount ξ :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

/-- The count times the product lower bound controls the square root of the
frequency integrand. We state it after squaring to avoid square roots. -/
private theorem eventCount_sq_bound {H : ℝ} (hhi : H < 1/2) {n : ℕ} (ξ : Fin n → ℝ) :
    ((1/5:ℝ)^n)^2 * (eventCount ξ)^2 ≤ momentFrequencyIntegrand H ξ := by
  classical
  have hres : (1/5:ℝ)^n * eventCount ξ ≤ unitPermutationResolvent ξ := by
    rw [eventCount, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    by_cases h : ξ ∈ permEvent σ
    · simpa [indicator_of_mem h] using (permEvent_bounds h).2
    · rw [indicator_of_notMem h, mul_zero]
      exact Finset.prod_nonneg fun _ _ => by positivity
  have hweight : 0 ≤ ∏ j, |ξ j|^(1-2*H) :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), ξ ∈ permEvent σ
  · obtain ⟨σ,hσ⟩ := hex
    have hw : 1 ≤ ∏ j, |ξ j|^(1-2*H) := by
      simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
        (fun j _ => Real.one_le_rpow ((permEvent_bounds hσ).1 j).1 (by linarith : 0 ≤ 1-2*H))
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (eventCount_nonneg _)) hres 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hw)
  · have hz : eventCount ξ = 0 := Finset.sum_eq_zero fun σ _ => indicator_of_notMem (fun h => hex ⟨σ,h⟩) _
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg hweight (sq_nonneg _)

/-- A uniform exponential lower bound for the manuscript's unnormalized F_n. -/
theorem momentFrequencyIntegral_factorial_lower {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    (n : ℕ) [NeZero n] :
    (1/200:ℝ)^n * (n.factorial:ℝ)^2 ≤ momentFrequencyIntegral H n := by
  classical
  let Q := univ.pi (fun _ : Fin n => Icc (-4:ℝ) 4)
  have hQ : volume Q = (8:ℝ≥0∞)^n := by
    rw [show volume Q = _ from volume_pi_pi (fun _ : Fin n => Icc (-4:ℝ) 4)]
    norm_num [Real.volume_Icc]
  have hqreal : volume.real Q = (8:ℝ)^n := by simp [measureReal_def, hQ]
  have hc (σ : Equiv.Perm (Fin n)) : permEvent σ ⊆ Q := by
    intro ξ h
    exact mem_univ_pi.mpr fun j => abs_le.mp ((permEvent_bounds h).1 j).2
  have hi (σ : Equiv.Perm (Fin n)) :
      Integrable ((permEvent σ).indicator (fun _ => (1:ℝ))) := by
    apply (integrable_indicator_iff (permEvent_measure σ).1).mpr
    exact integrableOn_const (by rw [(permEvent_measure σ).2]; norm_num)
  have hm : Integrable (eventCount (n := n)) := integrable_finsetSum _ (fun σ _ => hi σ)
  have hmQ : (∫ ξ in Q, eventCount ξ) = (n.factorial:ℝ) := by
    unfold eventCount
    rw [integral_finsetSum _ (fun σ _ => (hi σ).integrableOn)]
    have hv (σ : Equiv.Perm (Fin n)) :
        (∫ ξ in Q, (permEvent σ).indicator (fun _ => (1:ℝ)) ξ) = 1 := by
      rw [setIntegral_indicator (permEvent_measure σ).1, inter_eq_right.mpr (hc σ), setIntegral_const,
        measureReal_def, (permEvent_measure σ).2]
      simp
    simp [hv, Fintype.card_perm]
  let a := (n.factorial:ℝ) / (8:ℝ)^n
  let b := ((1/5:ℝ)^n)^2
  have hconst : IntegrableOn (fun _ : Fin n → ℝ => a^2) Q := integrableOn_const (by rw [hQ]; finiteness)
  have hmajor := (stoppedInteraction_moment_eq hlo hhi n).1
  have he := integral_mono (μ := volume.restrict Q)
    (f := fun ξ => b * ((2*a) * eventCount ξ - a^2))
    ((((hm.const_mul (2*a)).integrableOn).sub hconst).const_mul b) hmajor.integrableOn
    (fun ξ => calc
      b * ((2*a) * eventCount ξ - a^2) ≤ b * (eventCount ξ)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (eventCount ξ - a)]) (sq_nonneg _)
      _ ≤ momentFrequencyIntegrand H ξ := eventCount_sq_bound hhi ξ)
  rw [integral_const_mul, integral_sub ((hm.const_mul (2*a)).integrableOn) hconst,
    integral_const_mul, hmQ, setIntegral_const, hqreal, smul_eq_mul] at he
  refine le_trans (le_of_eq ?_) (he.trans (setIntegral_le_integral hmajor ?_))
  · dsimp [a,b]
    have hh : ((1/5:ℝ)^n)^2 = ((1/5:ℝ)^2)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hh, show (1/200:ℝ) = (1/5:ℝ)^2 / 8 by norm_num, div_pow]
    field_simp
    ring
  · exact .of_forall fun ξ => mul_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)

/-- Lemma 3.5. The same two positive constants bound the actual signed
moments at every positive integer order. -/
theorem stopped_signed_factorial_bounds {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 0 < n →
      c^n * (n.factorial:ℝ)^2 ≤ ∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law ∧
      (∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law) ≤ C^n * (n.factorial:ℝ)^2 := by
  let Y := stoppedInteraction hlo hhi
  let scale := (2:ℝ)^(-H)/Real.pi
  let c := scale * (1/200)
  let critical := (2/variationalSupremum H 1)^((1+H)/2)
  have hG := (variationalConstant_positive_scaling hlo hhi).1
  have hstar : 0 < critical := Real.rpow_pos_of_pos (div_pos (by norm_num) hG) _
  let lam := critical / 2
  have hlam : 0 < lam := half_pos hstar
  have he := stopped_subcritical_integrability hlo hhi lam hlam (half_lt_self hstar)
  let E := ∫ ω, Real.exp (lam * Real.sqrt |Y ω|) ∂law
  let B := 4/lam^2
  let C := B * max 1 E
  have hscale : 0 < scale := div_pos (Real.rpow_pos_of_pos (by norm_num) _) Real.pi_pos
  have hB : 0 < B := div_pos (by norm_num) (sq_pos_of_pos hlam)
  refine ⟨c, max c C, mul_pos hscale (by norm_num), le_max_left _ _, fun n hn => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · rw [(stoppedInteraction_moment_eq hlo hhi n).2]
    simpa only [c, scale, mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (momentFrequencyIntegral_factorial_lower hlo hhi n) (pow_nonneg hscale.le n)
  · obtain ⟨hi,habs⟩ := absoluteMoment_bound_of_sqrt_exp
      (Lp.stronglyMeasurable Y).measurable hlam he n
    have hsigned := (tendsto_stopped_signed_moment hlo hhi n).1
    have hm : (∫ ω, (Y ω)^n ∂law) ≤ ∫ ω, |Y ω|^n ∂law := integral_mono hsigned hi
      (fun ω => by simpa only [← abs_pow] using le_abs_self ((Y ω)^n))
    have hE : E ≤ (max 1 E)^n := (le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) hn.ne')
    calc
      _ ≤ _ := hm.trans habs
      _ ≤ (B^n * (n.factorial:ℝ)^2) * (max 1 E)^n :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg (pow_nonneg hB.le _) (sq_nonneg _))
      _ = C^n * (n.factorial:ℝ)^2 := by dsimp [C]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hB.le
        (zero_le_one.trans (le_max_left _ _))) (le_max_right _ _) n) (sq_nonneg _)

end WXZ.BrownianModel
