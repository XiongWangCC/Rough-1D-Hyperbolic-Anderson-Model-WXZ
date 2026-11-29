import WXZ.BrownianStoppedLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Cutoff removal for signed moments, including odd orders. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem lp_nat_moment (n : ℕ) [NeZero n] (u : Lp ℝ n μ) :
    (∫ ω, ‖u ω‖^n ∂μ) = ‖u‖^n := by
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by exact_mod_cast NeZero.ne n) (by simp) (Lp.aestronglyMeasurable u)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact (Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (NeZero.ne n)).symm

private theorem signed_moment_parts (n : ℕ) [NeZero n] (u : Lp ℝ n μ) :
    (∫ ω, (u ω)^n ∂μ) = ‖Lp.posPart u‖^n + (-1:ℝ)^n * ‖Lp.negPart u‖^n := by
  rw [← lp_nat_moment, ← lp_nat_moment, ← integral_const_mul,
    ← integral_add ((Lp.memLp (Lp.posPart u)).integrable_norm_pow (NeZero.ne n))
      (((Lp.memLp (Lp.negPart u)).integrable_norm_pow (NeZero.ne n)).const_mul _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart u, Lp.coeFn_negPart_eq_max u] with ω hp hm
  change _ = ‖(Lp.posPart u) ω‖^n + (-1:ℝ)^n * ‖(Lp.negPart u) ω‖^n
  rw [hp, hm]
  rcases le_total 0 (u ω) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h), Real.norm_of_nonneg h, NeZero.ne n]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), Real.norm_of_nonneg (neg_nonneg.2 h),
      ← mul_pow, neg_one_mul, neg_neg]
    simp [NeZero.ne n]

theorem continuous_signed_moment (n : ℕ) [NeZero n] [Fact (1 ≤ (n:ℝ≥0∞))] :
    Continuous (fun u : Lp ℝ n μ => ∫ ω, (u ω)^n ∂μ) := by
  simp_rw [signed_moment_parts]
  exact (Lp.continuous_posPart.norm.pow _).add
    (continuous_const.mul (Lp.continuous_negPart.norm.pow _))

/-- The stopped full-frequency interaction has all positive integer moments. The
physical cutoff moments converge with their signs on the entire real-radius filter. -/
theorem tendsto_stopped_signed_moment {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (n : ℕ) [NeZero n] :
    Integrable (fun ω => (stoppedInteraction hlo hhi ω)^n) law ∧
      Tendsto (fun R => ∫ ω, (killedCutoff H R ω)^n ∂law) atTop
        (𝓝 (∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law)) := by
  let Y := stoppedInteraction hlo hhi
  let m := 2*n
  have hm : NeZero m := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  have hn1 : Fact (1 ≤ (n:ℝ≥0∞)) := ⟨by exact_mod_cast NeZero.pos n⟩
  have hm1 : Fact (1 ≤ (m:ℝ≥0∞)) := ⟨by exact_mod_cast NeZero.pos m⟩
  have hnm : (n:ℝ≥0∞) ≤ m := by exact_mod_cast (show n ≤ m by dsimp [m]; omega)
  obtain ⟨C,hC,hB⟩ := stoppedInteraction_even_tail hlo hhi
  let D := fun R => (⇑Y - killedCutoff H R)
  have hD {R : ℝ} (hR : 1 ≤ R) : MemLp (D R) m law := by
    apply (integrable_norm_rpow_iff ((Lp.aestronglyMeasurable Y).sub
      (measurable_killedCutoff H R).aestronglyMeasurable) (by exact_mod_cast hm.ne) (by simp)).1
    simpa [D, Y, Real.norm_eq_abs] using (hB m (even_two_mul _) hR).1
  have hY : MemLp (⇑Y) n law := by
    have h := ((hD (R := 1) le_rfl).add (killedCutoff_memLp_nat hhi zero_lt_one m)).mono_exponent hnm
    simpa [D] using h
  have hI := hY.integrable_norm_pow (NeZero.ne n)
  refine ⟨(integrable_norm_iff (hY.aestronglyMeasurable.pow n)).1 (by simpa only [Pi.pow_apply,norm_pow] using hI), ?_⟩
  let X := fun R : ℝ => killedCutoff H (max 1 R)
  have hX (R) : MemLp (X R) n law := killedCutoff_memLp_nat hhi (zero_lt_one.trans_le (le_max_left 1 R)) n
  have hc : Tendsto (fun R => (hX R).toLp _) atTop (𝓝 (hY.toLp _)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let b := 2*H+1/2
    have hdec : Tendsto (fun R : ℝ => C^m * (m.factorial:ℝ)^2 * R^(-(b*(m:ℝ)))) atTop (𝓝 0) := by
      have hp : 0 < b*(m:ℝ) := mul_pos (by dsimp [b]; linarith) (Nat.cast_pos.2 (NeZero.pos m))
      simpa using (tendsto_rpow_neg_atTop hp).const_mul (C^m * (m.factorial:ℝ)^2)
    filter_upwards [eventually_ge_atTop (1:ℝ), hdec.eventually_lt_const (pow_pos hε m)] with R hR he
    have hab : (∫ ω, ‖D R ω‖^m ∂law) < ε^m := by
      apply lt_of_le_of_lt _ he
      simpa only [Pi.sub_apply, D, Y, Real.norm_eq_abs, neg_mul, b] using (hB m (even_two_mul _) hR).2
    let W := (hD hR).toLp _
    have hw : ‖W‖ < ε := by
      apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hm.ne).1
      rw [← lp_nat_moment m W]
      refine lt_of_eq_of_lt (integral_congr_ae ?_) hab
      filter_upwards [(hD hR).coeFn_toLp] with ω h using congrArg (fun x : ℝ => ‖x‖^m) h
    rw [dist_comm, dist_eq_norm, Lp.norm_def]
    apply lt_of_le_of_lt _ hw
    have hrep : ⇑(hY.toLp _ - (hX R).toLp _) =ᵐ[law] D R := by
      filter_upwards [Lp.coeFn_sub (hY.toLp _) ((hX R).toLp _), hY.coeFn_toLp, (hX R).coeFn_toLp] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      simp only [D, X, Pi.sub_apply, max_eq_right hR]
    rw [eLpNorm_congr_ae hrep, show ‖W‖ = _ from Lp.norm_toLp _ (hD hR)]
    exact ENNReal.toReal_mono (hD hR).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hnm)
  have ht := ((continuous_signed_moment (μ := law) n).tendsto _).comp hc
  have hy : (∫ ω, (hY.toLp _ ω)^n ∂law) = ∫ ω, (Y ω)^n ∂law :=
    integral_congr_ae (hY.coeFn_toLp.mono fun _ h => congrArg (fun x : ℝ => x^n) h)
  change Tendsto (fun R => ∫ ω, ((hX R).toLp _ ω)^n ∂law) atTop _ at ht
  rw [← hy]
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  apply integral_congr_ae
  filter_upwards [(hX R).coeFn_toLp] with ω he
  rw [he]
  simp [X, max_eq_right hR]

end WXZ.BrownianModel
