import WXZ.ProbabilityScore

/-! Integration by parts against bounded primitives identifies the probability
with the density given by a tail integral of its score. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace WXZ.Occupation

theorem bounded_score_test {μ : ProbabilityMeasure ℝ} {s : Lp ℝ 2 (μ : Measure ℝ)}
    (hs : HasProbabilityScore μ s) {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {B D : ℝ}
    (hB : ∀ x, |q x| ≤ B) (hD : ∀ x, |deriv q x| ≤ D) :
    (∫ x, deriv q x ∂(μ : Measure ℝ)) = ∫ x, s x*q x ∂(μ : Measure ℝ) := by
  let χ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hc := (contDiff_infty_iff_deriv.mp hχ).2.continuous
  obtain ⟨C,hC⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous hc
  let r := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hsmall (n) : |r n| ≤ 1 := by
    rw [abs_of_pos (hr _)]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let u := fun (n : ℕ) (x : ℝ) => χ (r n*x)*q x
  have hu (n) : ContDiff ℝ ∞ (u n) := (hχ.comp (contDiff_const.mul contDiff_id)).mul hq
  have hcu (n) : HasCompactSupport (u n) :=
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ (hr n).ne')).mul_right
  have hd (n x) : deriv (u n) x = deriv χ (r n*x)*r n*q x+χ (r n*x)*deriv q x := by
    have ht : HasDerivAt (fun t => χ (r n*t)) (deriv χ (r n*x)*r n) x := by
      simpa [Function.comp_def] using ((hχ.differentiable (by simp) _).hasDerivAt).comp x ((hasDerivAt_id x).const_mul (r n))
    exact (ht.mul (hq.differentiable (by simp) x).hasDerivAt).deriv
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  have hχb n x : |χ (r n*x)| ≤ 1 := (abs_of_nonneg χ.nonneg).trans_le χ.le_one
  have huB n x : |u n x| ≤ B := (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (hχb n x)).trans (hB x))
  have hld (x : ℝ) : Tendsto (fun n => deriv (u n) x) atTop (𝓝 (deriv q x)) := by
    have H : Continuous (fun t : ℝ => deriv χ (t*x)*t*q x+χ (t*x)*deriv q x) := by fun_prop
    simpa [hd,Function.comp_def,hχ0] using (H.tendsto 0).comp hlim
  have hlu (x : ℝ) : Tendsto (fun n => u n x) atTop (𝓝 (q x)) := by
    have H : Continuous (fun t : ℝ => χ (t*x)*q x) := by fun_prop
    simpa [u,Function.comp_def,hχ0] using (H.tendsto 0).comp hlim
  have hbd n x : ‖deriv (u n) x‖ ≤ C*B+D := by
    rw [Real.norm_eq_abs,hd]
    apply (abs_add_le ..).trans (add_le_add _ _)
    · rw [abs_mul,abs_mul]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hsmall n)).trans (hC _)) (hB x)
        (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hχb n x)).trans (hD x)
  have hleft := tendsto_integral_of_dominated_convergence (μ := (μ : Measure ℝ)) (fun _ => C*B+D)
    (fun n => ((hu n).continuous_deriv (by simp)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hbd n)) (.of_forall hld)
  have hright := tendsto_integral_of_dominated_convergence (μ := (μ : Measure ℝ)) (fun x => ‖s x‖*B)
    (fun n => (Lp.aestronglyMeasurable s).mul (hu n).continuous.aestronglyMeasurable)
    (((Lp.memLp s).integrable (by norm_num)).norm.mul_const B)
    (fun n => .of_forall fun x => (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (huB n x) (norm_nonneg _)))
    (.of_forall fun x => (hlu x).const_mul (s x))
  exact tendsto_nhds_unique hleft (hright.congr (fun n => (hs _ (hu n) (hcu n)).symm))

def scoreDensity (μ : ProbabilityMeasure ℝ) (s : Lp ℝ 2 (μ : Measure ℝ)) (y : ℝ) :=
  ∫ x in Ioi y, s x ∂(μ : Measure ℝ)

theorem scoreDensity_sub (μ : ProbabilityMeasure ℝ) (s : Lp ℝ 2 (μ : Measure ℝ)) (a b : ℝ) :
    scoreDensity μ s b-scoreDensity μ s a = -(∫ x in a..b, s x ∂(μ : Measure ℝ)) := by
  have hi := (Lp.memLp s).integrable (by norm_num)
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := a) (b := b) hi.integrableOn hi.integrableOn
  unfold scoreDensity; linarith only [h]

theorem continuous_scoreDensity (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)]
    (s : Lp ℝ 2 (μ : Measure ℝ)) : Continuous (scoreDensity μ s) := by
  have he : scoreDensity μ s = fun b => scoreDensity μ s 0 - ∫ x in (0:ℝ)..b, s x ∂(μ : Measure ℝ) := by
    funext b; linarith only [scoreDensity_sub μ s 0 b]
  rw [he]; exact continuous_const.sub (((Lp.memLp s).integrable (by norm_num)).continuous_primitive _)

theorem scoreDensity_test (μ : ProbabilityMeasure ℝ) {s : Lp ℝ 2 (μ : Measure ℝ)}
    (hs : HasProbabilityScore μ s) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, f x ∂(μ : Measure ℝ)) = ∫ y, f y*scoreDensity μ s y := by
  let F := fun x : ℝ => ∫ y in Iio x, f y
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have he : F = fun x => F 0 + ∫ y in (0:ℝ)..x, f y := by
    funext x
    dsimp [F]
    simp_rw [show ∀ t : ℝ, (∫ y in Iio t, f y) = ∫ y in Iic t, f y from fun _ => setIntegral_congr_set Iio_ae_eq_Iic]
    linarith only [intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x) hi.integrableOn hi.integrableOn]
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt).const_add _
  have hder : deriv F = f := funext fun x => (hd x).deriv
  have hfc := contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,hder ▸ hf⟩
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hf.continuous
  have hB (x : ℝ) : |F x| ≤ ∫ y, ‖f y‖ := (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hi.norm (.of_forall fun _ => norm_nonneg _))
  have htest := bounded_score_test hs hfc hB (hder ▸ hA)
  rw [hder] at htest
  apply htest.trans
  let L := fun z : ℝ × ℝ => if z.2 < z.1 then s z.1*f z.2 else 0
  have hI : Integrable L ((μ : Measure ℝ).prod volume) := by
    exact (((Lp.memLp s).integrable (by norm_num)).smul_prod hi).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hpoint (x : ℝ) : (∫ y, L (x,y)) = s x*F x := by
    dsimp only [F]; rw [← integral_const_mul,← integral_indicator measurableSet_Iio]; rfl
  have hpoint' (y : ℝ) : (∫ x, L (x,y) ∂(μ : Measure ℝ)) = f y*scoreDensity μ s y := by
    rw [scoreDensity,← integral_const_mul,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae (.of_forall fun x => ?_)
    by_cases h : y < x <;> simp [L,h,Ioi,Set.indicator,mul_comm]
  simp_rw [← hpoint,← hpoint']
  exact (integral_integral (f := fun x y => L (x,y)) hI).trans (integral_prod_symm L hI)

theorem no_atoms_of_no_local {μ : ProbabilityMeasure ℝ} {b : ℝ}
    (hb : ¬ HasLocalGenerator (occupationPoint μ) b) : NullSingletonClass (μ : Measure ℝ) := by
  constructor
  intro x
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  exact le_antisymm (le_of_not_gt fun h => hb (localGenerator_of_atom μ x h b)) ENNReal.toReal_nonneg

end WXZ.Occupation
