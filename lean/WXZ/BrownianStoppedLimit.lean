import WXZ.BrownianAnnulusEstimate
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The full-frequency two-path interaction at the independent exponential clocks. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

private theorem cutoff_memLp_two {H : ℝ} (hH : H < cap) (R : ℝ) :
    MemLp (killedCutoff H (max 1 R)) 2 law := by
  apply (memLp_two_iff_integrable_sq (measurable_killedCutoff ..).aestronglyMeasurable).2
  simpa only [sq_abs] using integrable_killedCutoff_abs_pow hH
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 R)) 2

/-- The radii below one are extended constantly to index the cutoff by the real atTop filter. -/
def cutoffL2 {H : ℝ} (hH : H < cap) (R : ℝ) : Lp ℝ 2 law :=
  (cutoff_memLp_two hH R).toLp _

theorem cutoffL2_ae {H : ℝ} (hH : H < cap) (R : ℝ) :
    ⇑(cutoffL2 hH R) =ᵐ[law] killedCutoff H (max 1 R) :=
  (cutoff_memLp_two hH R).coeFn_toLp

theorem cutoffL2_dist_sq {H R S : ℝ} (hH : H < cap) (hR : 1 ≤ R) (hS : 1 ≤ S) :
    dist (cutoffL2 hH S) (cutoffL2 hH R) ^ 2 =
      ∫ ω, |killedCutoff H S ω - killedCutoff H R ω|^2 ∂law := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (cutoffL2 hH S) (cutoffL2 hH R),
    cutoffL2_ae hH S, cutoffL2_ae hH R] with ω hsub hs hr
  simp only [max_eq_right hS, max_eq_right hR] at hs hr
  change ((cutoffL2 hH S - cutoffL2 hH R) ω) * _ = _
  rw [hsub]
  simp [Pi.sub_apply, hs, hr, sq]

theorem cutoffL2_cauchy {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) :
    CauchySeq (cutoffL2 hhi) := by
  obtain ⟨C, _, h⟩ := BrownianTail.killedCutoff_even_tail_bound hlo hhi
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  let b := 2*H+1/2
  have ht : Tendsto (fun x : ℝ => (C^2 * (Nat.factorial 2:ℝ)^2) * x^(-(b*2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by dsimp [b]; linarith : 0 < b*2)).const_mul
      (C^2 * (Nat.factorial 2:ℝ)^2)
  obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_lt_const (sq_pos_of_pos hε))).exists
  refine ⟨R, fun S hRS => ?_⟩
  have hb := h 2 (by decide) R S hR hRS
  rw [← cutoffL2_dist_sq hhi hR (hR.trans hRS)] at hb
  change _ * R^(-(b*2)) < ε^2 at hsmall
  simp only [Nat.cast_ofNat, neg_mul] at hb
  nlinarith [hb.trans_lt hsmall, dist_nonneg (x := cutoffL2 hhi S) (y := cutoffL2 hhi R)]

/-- The full-frequency stopped random variable in the concrete product probability space. -/
def stoppedInteraction {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) : Lp ℝ 2 law :=
  (cauchySeq_tendsto_of_complete (cutoffL2_cauchy hlo hhi)).choose

theorem tendsto_stoppedInteraction {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) :
    Tendsto (cutoffL2 hhi) atTop (𝓝 (stoppedInteraction hlo hhi)) :=
  (cauchySeq_tendsto_of_complete (cutoffL2_cauchy hlo hhi)).choose_spec

theorem killedCutoff_memLp_nat {H R : ℝ} (hhi : H < cap) (hR : 0 < R)
    (n : ℕ) [NeZero n] : MemLp (killedCutoff H R) n law := by
  apply (integrable_norm_rpow_iff (measurable_killedCutoff ..).aestronglyMeasurable
    (by exact_mod_cast NeZero.ne n) (by simp)).1
  simpa using integrable_killedCutoff_abs_pow hhi hR n

/-- Equation (ieq_tail_Y) for the full stopped interaction, with one constant
for all radii and positive even orders. Integrability is included explicitly. -/
theorem stoppedInteraction_even_tail {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], Even n → ∀ {R : ℝ}, 1 ≤ R →
      let f := fun ω => |stoppedInteraction hlo hhi ω - killedCutoff H R ω|^n
      Integrable f law ∧ (∫ ω, f ω ∂law) ≤
        C^n * (n.factorial:ℝ)^2 * R^(-(2*H+1/2)*(n:ℝ)) := by
  obtain ⟨C,hC,hB⟩ := BrownianTail.killedCutoff_even_tail_bound hlo hhi
  obtain ⟨s, hs, ha⟩ := (tendstoInMeasure_of_tendsto_Lp (tendsto_stoppedInteraction hlo hhi)).exists_seq_tendsto_ae'
  refine ⟨C,hC,?_⟩
  intro n _ hn R hR f
  let g := fun i ω => |killedCutoff H (max 1 (s i)) ω - killedCutoff H R ω|^n
  let B := C^n * (n.factorial:ℝ)^2 * R^(-(2*H+1/2)*(n:ℝ))
  have hf (ω) : 0 ≤ f ω := pow_nonneg (abs_nonneg _) _
  have hg (i ω) : 0 ≤ g i ω := pow_nonneg (abs_nonneg _) _
  have hfm : AEStronglyMeasurable f law :=
    ((continuous_abs.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable (stoppedInteraction hlo hhi)).sub
      (measurable_killedCutoff H R).aestronglyMeasurable)).pow n)
  have hgi (i) : Integrable (g i) law := by
    have hi := (killedCutoff_memLp_nat hhi (zero_lt_one.trans_le (le_max_left 1 (s i))) n).sub
      (killedCutoff_memLp_nat hhi (by linarith : 0 < R) n)
    simpa [g, Pi.sub_apply, Real.norm_eq_abs] using hi.integrable_norm_pow (NeZero.ne n)
  have hlim : ∀ᵐ ω ∂law, Tendsto (fun i => g i ω) atTop (𝓝 (f ω)) := by
    filter_upwards [ha, ae_all_iff.2 (fun i => cutoffL2_ae hhi (s i))] with ω hw he
    have ht := ((hw.sub_const (killedCutoff H R ω)).abs.pow n)
    simpa only [he, f, g] using ht
  have hfat : (∫⁻ ω, ENNReal.ofReal (f ω) ∂law) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ ω, liminf (fun i => ENNReal.ofReal (g i ω)) atTop ∂law := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with ω hw using (ENNReal.tendsto_ofReal hw).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun i => (hgi i).aemeasurable.ennreal_ofReal
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        filter_upwards [hs.eventually (eventually_ge_atTop R)] with i hi
        rw [← ofReal_integral_eq_lintegral_ofReal (hgi i) (.of_forall (hg i))]
        apply ENNReal.ofReal_le_ofReal
        exact hB n hn R (max 1 (s i)) hR (hi.trans (le_max_right _ _))
  have hi : Integrable f law :=
    ⟨hfm, (hasFiniteIntegral_iff_ofReal (.of_forall hf)).2 (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  have hBn : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hBn).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf)]

end WXZ.BrownianModel
