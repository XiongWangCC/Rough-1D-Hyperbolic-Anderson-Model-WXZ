import WXZ.WeakProfileSquare
import WXZ.Manuscript

/-! Local Sobolev evaluation on the line and compactness of integrable potential energies. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
namespace WXZ

private abbrev RL2 := Lp ℝ 2 (volume : Measure ℝ)

private theorem memLp_localTest (x : ℝ) (f : ℝ → ℝ) (hc : Continuous f)
    (hb : ∀ y ∈ Ioc x (x+1), |f y| ≤ 1) :
    MemLp ((Ioc x (x+1)).indicator f) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Ioc x (x+1))) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply MemLp.of_bound hc.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
  exact hb y hy

private def windowTest (x : ℝ) : RL2 :=
  (memLp_localTest x (fun _ => 1) continuous_const (by simp)).toLp _

private theorem tent_bound (x y : ℝ) (hy : y ∈ Ioc x (x+1)) : |x+1-y| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  linarith [hy.1]

private def tentTest (x : ℝ) : RL2 :=
  (memLp_localTest x (fun y => x+1-y) (by fun_prop) (tent_bound x)).toLp _

private theorem inner_localTest (x : ℝ) (u : RL2) (f : ℝ → ℝ) (hc : Continuous f)
    (hb : ∀ y ∈ Ioc x (x+1), |f y| ≤ 1) :
    inner ℝ u ((memLp_localTest x f hc hb).toLp _) = ∫ y in x..(x+1), f y * u y := by
  rw [L2.inner_def, intervalIntegral.integral_of_le (by linarith), ←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [(memLp_localTest x f hc hb).coeFn_toLp] with y hy
  rw [Real.inner_apply, hy, Set.indicator_mul_left, mul_comm]

private theorem smooth_window_identity (x : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    f x = (∫ y in x..(x+1), f y) - ∫ y in x..(x+1), (x+1-y) * deriv f y := by
  have hs : Continuous (fun y => (x+1-y) * deriv f y) :=
    (continuous_const.sub continuous_id).mul (hf.continuous_deriv (by simp))
  have hd (y : ℝ) : HasDerivAt (fun z => (x+1-z)*f z) ((x+1-y)*deriv f y-f y) y := by
    convert (((hasDerivAt_const y (x+1)).sub (hasDerivAt_id y)).mul
      ((hf.differentiable (by simp)) y).hasDerivAt) using 1 <;> first | rfl | (dsimp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((hs.sub hf.continuous).intervalIntegrable x (x+1))
  rw [intervalIntegral.integral_sub (hs.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)] at h
  simp at h
  linarith

/-- Along a weakly convergent sequence of weak H¹ pairs the representatives converge almost
everywhere, since evaluation is a bounded linear functional on the pair. -/
private theorem weakProfile_window_ae (g d : RL2)
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, g x * deriv ψ x) = -(∫ x, d x * ψ x)) :
    ∀ᵐ x ∂volume, g x = inner ℝ g (windowTest x) - inner ℝ d (tentTest x) := by
  obtain ⟨φ, hs, hg, hd⟩ := weakH1_testApprox_real g d hw
  have hf n := (hs n).1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) (hs n).2
  have hδ n := ((hs n).1.continuous_deriv (by simp)).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (hs n).2.deriv
  let G (n : ℕ) := (hf n).toLp (φ n)
  let D (n : ℕ) := (hδ n).toLp (deriv (φ n))
  have hG : Tendsto G atTop (𝓝 g) := by
    simpa only [Lp.toLp_coeFn] using! (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ (Lp.memLp g)).mpr hg
  have hD : Tendsto D atTop (𝓝 d) := by
    simpa only [Lp.toLp_coeFn] using! (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hδ _ (Lp.memLp d)).mpr hd
  have he (n : ℕ) (x : ℝ) :
      inner ℝ (G n) (windowTest x) - inner ℝ (D n) (tentTest x) = φ n x := by
    rw [windowTest, tentTest, inner_localTest x (G n) (fun _ => 1) continuous_const (by simp),
      inner_localTest x (D n) (fun y => x+1-y) (by fun_prop) (tent_bound x)]
    simp only [one_mul]
    have eqg : (∫ y in x..(x+1), G n y) = ∫ y in x..(x+1), φ n y := by
      rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith)]
      exact integral_congr_ae (ae_restrict_of_ae (hf n).coeFn_toLp)
    have eqd : (∫ y in x..(x+1), (x+1-y)*D n y) = ∫ y in x..(x+1), (x+1-y)*deriv (φ n) y := by
      rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith)]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_of_ae (s := Ioc x (x+1)) (hδ n).coeFn_toLp)] with y hy using
        congrArg ((x+1-y) * ·) hy
    rw [eqg, eqd, ←smooth_window_identity x _ (hs n).1]
  obtain ⟨l,hl,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) hg).exists_seq_tendsto_ae
  filter_upwards [ha] with x hx
  apply tendsto_nhds_unique hx
  exact (((hG.inner (𝕜 := ℝ) (tendsto_const_nhds (x := windowTest x))).sub
    (hD.inner (𝕜 := ℝ) (tendsto_const_nhds (x := tentTest x)))).congr (fun n => he n x)).comp hl.tendsto_atTop

/-- The weak derivative relation is closed under simultaneous weak L² convergence. -/
theorem weakDerivative_of_profile_weak_limit (u : ℕ → UnitProfile) (g d : RL2)
    (hg : ∀ y : RL2, Tendsto (fun n => inner ℝ (u n).g y) atTop (𝓝 (inner ℝ g y)))
    (hd : ∀ y : RL2, Tendsto (fun n => inner ℝ (u n).dg y) atTop (𝓝 (inner ℝ d y))) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, g x * deriv ψ x) = -(∫ x, d x * ψ x) := by
  intro ψ hs hc
  have hψ := hs.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  have hδ := (hs.continuous_deriv (by simp)).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) hc.deriv
  have he (v : RL2) (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
      inner ℝ v (hf.toLp f) = ∫ x, v x * f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx]
  have ht := hg (hδ.toLp _)
  have ht' := (hd (hψ.toLp _)).neg
  simp only [he] at ht ht'
  exact tendsto_nhds_unique ht (ht'.congr (fun n => ((u n).weak_derivative ψ hs hc).symm))

/-- Integrating an integrable potential against squared profiles is sequentially weakly
continuous on bounded sets of H¹(ℝ). -/
theorem potentialEnergy_tendsto_of_profile_weak_limit (V : ℝ → ℝ) (hV : Integrable V)
    (u : ℕ → UnitProfile) (g d : RL2) {C : ℝ} (hC : ∀ n, ‖(u n).dg‖ ≤ C)
    (hg : ∀ y : RL2, Tendsto (fun n => inner ℝ (u n).g y) atTop (𝓝 (inner ℝ g y)))
    (hd : ∀ y : RL2, Tendsto (fun n => inner ℝ (u n).dg y) atTop (𝓝 (inner ℝ d y))) :
    Tendsto (fun n => ∫ x, V x * ((u n).g x)^2) atTop (𝓝 (∫ x, V x * (g x)^2)) := by
  have hw := weakDerivative_of_profile_weak_limit u g d hg hd
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => (u n).g x) atTop (𝓝 (g x)) := by
    filter_upwards [weakProfile_window_ae g d hw, ae_all_iff.mpr (fun n =>
      weakProfile_window_ae (u n).g (u n).dg (u n).weak_derivative)] with x hx hn
    rw [hx]
    exact ((hg (windowTest x)).sub (hd (tentTest x))).congr fun n => (hn n).symm
  apply tendsto_integral_of_dominated_convergence (fun x => |V x| * (2*C))
  · intro n
    exact hV.aestronglyMeasurable.mul ((Lp.stronglyMeasurable _).measurable.pow_const 2).aestronglyMeasurable
  · exact hV.abs.mul_const (2*C)
  · intro n
    filter_upwards [ae_sq_le_of_weakDerivative (u n).g (u n).dg (u n).weak_derivative] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ((u n).g x))]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [sq_abs, (u n).normalized, mul_one] at hx
    linarith [hC n]
  · filter_upwards [ht] with x hx using tendsto_const_nhds.mul (hx.pow 2)

end WXZ
