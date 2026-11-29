import WXZ.FixedInteractionMoments
import WXZ.BrownianStoppedLimit
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Normed.Group.Completeness

/-! A jointly measurable full-frequency interaction. One deterministic subsequence,
chosen using the stopped L² norms, works at each fixed time pair and at the clocks. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace WXZ.BrownianModel

private theorem fixed_memLp {H s t : ℝ} (hhi : H < 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t) (R : ℝ) :
    MemLp (cutoff H (max 1 R) s t) 2 law := by
  apply MemLp.of_bound (measurable_cutoff measurable_id measurable_const measurable_const measurable_const).aestronglyMeasurable
    ((1/Real.pi) * (max 1 R) ^ (2-2*H) * s * t)
  exact .of_forall fun ω => (Complex.abs_re_le_norm _).trans
    (Occupation.interaction_norm_le hhi (zero_lt_one.trans_le (le_max_left 1 R)) hs ht _ _)

/-- L² class of the deterministic-time cutoff. Only the radii R ≥ 1 enter the limit. -/
def fixedCutoffL2 {H s t : ℝ} (hhi : H < 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t) (R : ℝ) : Lp ℝ 2 law :=
  (fixed_memLp hhi hs ht R).toLp _

private theorem fixedCutoffL2_ae {H s t R : ℝ} (hhi : H < 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t) (hR : 1 ≤ R) :
    ⇑(fixedCutoffL2 hhi hs ht R) =ᵐ[law] cutoff H R s t := by
  exact (fixed_memLp hhi hs ht R).coeFn_toLp.trans (.of_forall fun ω => by rw [max_eq_right hR])

private theorem fixed_dist_le {H s t R S : ℝ} (hhi : H < 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hR : 1 ≤ R) (hS : 1 ≤ S) :
    dist (fixedCutoffL2 hhi hs ht S) (fixedCutoffL2 hhi hs ht R) ≤
      Real.sqrt (Real.exp (s+t)) * dist (cutoffL2 hhi S) (cutoffL2 hhi R) := by
  wlog hRS : R ≤ S generalizing R S
  · simpa only [dist_comm] using this hS hR (le_of_not_ge hRS)
  have h := cutoff_sub_moment_le_stopped hhi (by linarith) hRS hs ht 2
  have he : dist (fixedCutoffL2 hhi hs ht S) (fixedCutoffL2 hhi hs ht R) ^ 2 =
      ∫ ω, (cutoff H S s t ω - cutoff H R s t ω)^2 ∂law := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (fixedCutoffL2 hhi hs ht S) (fixedCutoffL2 hhi hs ht R),
      fixedCutoffL2_ae hhi hs ht hS, fixedCutoffL2_ae hhi hs ht hR] with ω hsub h1 h2
    change ((fixedCutoffL2 hhi hs ht S - fixedCutoffL2 hhi hs ht R) ω) * _ = _
    rw [hsub]
    simp [Pi.sub_apply,h1,h2,sq]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  rw [he, mul_pow, Real.sq_sqrt (Real.exp_pos _).le, cutoffL2_dist_sq hhi hR hS]
  simpa only [sq_abs] using h

private theorem fixed_cauchy {H s t : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : CauchySeq (fixedCutoffL2 hhi hs ht) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  let K := Real.sqrt (Real.exp (s+t))
  have hK : 0 < K := Real.sqrt_pos.2 (Real.exp_pos _)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 (cutoffL2_cauchy hlo hhi) (ε/K) (div_pos hε hK)
  refine ⟨max 1 N, fun m hm n hn => (fixed_dist_le hhi hs ht ((le_max_left 1 N).trans hn)
    ((le_max_left 1 N).trans hm)).trans_lt ?_⟩
  exact (lt_div_iff₀' hK).1 (hN m ((le_max_right 1 N).trans hm) n ((le_max_right 1 N).trans hn))

/-- The deterministic-time limit exists along the full real-radius filter. -/
theorem exists_fixedCutoffL2_limit {H s t : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : ∃ Y, Tendsto (fixedCutoffL2 hhi hs ht) atTop (𝓝 Y) :=
  cauchySeq_tendsto_of_complete (fixed_cauchy hlo hhi hs ht)

private theorem limsup_ae_of_summable_dist {u : ℕ → Lp ℝ 2 law} {y : Lp ℝ 2 law}
    {v : ℕ → Sample → ℝ} (he : ∀ k, ⇑(u k) =ᵐ[law] v k)
    (hc : Tendsto u atTop (𝓝 y)) (hsum : Summable fun k => dist (u (k+1)) (u k)) :
    (fun ω => limsup (fun k => v k ω) atTop) =ᵐ[law] ⇑y := by
  let d := fun k => u (k+1) - u k
  have hfinite : ∑' k, ‖d k‖ₑ ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.2
    (by simpa only [d, dist_eq_norm] using hsum)
  have hp := summable_norm_of_tsum_eLpNorm_ne_top (μ := law) (p := 2) (f := fun k => ⇑(d k))
    (by norm_num) (by simpa only [← Lp.enorm_def] using hfinite)
  obtain ⟨p,hpmono,hpAE⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  filter_upwards [hp, hpAE, ae_all_iff.2 he, ae_all_iff.2 (fun k => Lp.coeFn_sub (u (k+1)) (u k))]
    with ω hsumω hlimω hrep hsub
  have hseq : CauchySeq (fun k => v k ω) := by
    apply cauchySeq_of_summable_dist
    convert hsumω using 1
    funext k
    change dist (v k ω) (v (k+1) ω) = ‖(u (k+1) - u k) ω‖
    rw [hsub, dist_comm, dist_eq_norm, Pi.sub_apply, hrep, hrep]
  apply Tendsto.limsup_eq
  apply tendsto_nhds_of_cauchySeq_of_subseq hseq hpmono.tendsto_atTop
  change Tendsto (fun k => v (p k) ω) atTop _
  simpa only [hrep] using hlimω

/-- Lemma 3.3, fixed times and clocks: one jointly measurable representative of the
L² cutoff limits agrees at the random times with the independently constructed stopped limit. -/
theorem exists_measurable_interaction {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    ∃ Y : ℝ → ℝ → Sample → ℝ,
      Measurable (fun z : (ℝ × ℝ) × Sample => Y z.1.1 z.1.2 z.2) ∧
      (∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t), ∃ hy : MemLp (Y s t) 2 law,
        Tendsto (fixedCutoffL2 hhi hs ht) atTop (𝓝 (hy.toLp _))) ∧
      (fun ω => Y (clock 0 ω) (clock 1 ω) ω) =ᵐ[law] ⇑(stoppedInteraction hlo hhi) := by
  let r := fun k : ℕ => max 1 (k:ℝ)
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono (fun k => le_max_right 1 (k:ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨p,hp,hS⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq (fun k => cutoffL2 hhi (r k))
    (((tendsto_stoppedInteraction hlo hhi).comp hr).cauchySeq)
  let R := r ∘ p
  have hR : Tendsto R atTop atTop := hr.comp hp.tendsto_atTop
  have hR1 (k) : 1 ≤ R k := le_max_left _ _
  let Y := fun s t ω => limsup (fun k => cutoff H (R k) s t ω) atTop
  refine ⟨Y, Measurable.limsup (fun k => measurable_cutoff measurable_snd measurable_const
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨y,hy⟩ := exists_fixedCutoffL2_limit hlo hhi hs ht
    have hsum := Summable.of_nonneg_of_le (fun k => dist_nonneg (x := fixedCutoffL2 hhi hs ht (R (k+1)))
      (y := fixedCutoffL2 hhi hs ht (R k))) (fun k => fixed_dist_le hhi hs ht (hR1 k) (hR1 (k+1)))
      (hS.mul_left (Real.sqrt (Real.exp (s+t))))
    have he : Y s t =ᵐ[law] ⇑y := limsup_ae_of_summable_dist (fun k => fixedCutoffL2_ae hhi hs ht (hR1 k))
      (hy.comp hR) hsum
    have hmem := (Lp.memLp y).ae_eq he.symm
    refine ⟨hmem, ?_⟩
    rwa [show hmem.toLp _ = y from Lp.ext (hmem.coeFn_toLp.trans he)]
  · exact limsup_ae_of_summable_dist
      (fun k => (cutoffL2_ae hhi (R k)).trans (.of_forall fun ω => by
        change killedCutoff H (max 1 (R k)) ω = killedCutoff H (R k) ω
        rw [max_eq_right (hR1 k)]))
      ((tendsto_stoppedInteraction hlo hhi).comp hR) hS

end WXZ.BrownianModel
