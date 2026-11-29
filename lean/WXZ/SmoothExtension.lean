import WXZ.ExactSolutionMoments
import WXZ.BCCNormalization

/-! The unnumbered extension following Corollary 1.3. The moment estimate
uses the stopped interaction on the prescribed model in both spectral regimes.
The BCC22 conclusion is then expressed in its physical-space normalization. -/
noncomputable section
open MeasureTheory Filter Real
open scoped NNReal ENNReal Topology
namespace WXZ

theorem sharp_unit_kernel_bound_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1) :
    SharpUnitKernelBound hl hu :=
  sharpUnitKernelBound_of_stopped_lt_one hl hu (BrownianModel.stopped_subcritical_integrability hl hu)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- The solvability criterion itself on an arbitrary positive finite or infinite horizon. -/
theorem solutionOn_iff_lt_one (hu : H<1) {T : ℝ≥0∞} (hT : 0<T) :
    (∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn T W W.divergence u) ↔ -(1/4:ℝ)<H := by
  constructor
  · rintro ⟨u,hs⟩
    exact hs.above_threshold W
  · intro hl
    obtain ⟨u,hs,_⟩ := (uniqueSolutionOn_iff_lt_one W hu hT).mpr hl
    exact ⟨u,hs⟩

/-- For every global solution on the given noise, all real p ≥ 2 moments
exist and the normalized logarithm tends jointly to the sharp WXZ constant. -/
theorem solution_exact_moments_lt_one (hl : -(1/4:ℝ)<H) (hu : H<1)
    {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hs : IsSkorokhodSolutionOn ⊤ W δ u) : ExactMomentAsymptotics H u :=
  exactMoments_of_sharpUnitKernel W hl hu (sharp_unit_kernel_bound_lt_one hl hu) hs

/-- Both one-parameter limits refer to the same solution and variational witness. -/
theorem solution_moment_corollary_lt_one (hl : -(1/4:ℝ)<H) (hu : H<1)
    {δ : GaussianDivergence W} {u : SquareIntegrableField P} (hs : IsSkorokhodSolutionOn ⊤ W δ u) :
    ∃ G : ℝ, 0<G ∧ IsVariationalConstant H G ∧ ∀ x : ℝ,
      (∀ p : ℝ, 2 ≤ p → Tendsto
        (fun t => u.logMoment x p t / t ^ ((2*H+2)/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * (p-1)^(1/(2*H+1))))) ∧
      (∀ t : ℝ, 0 < t → Tendsto
        (fun p => u.logMoment x p t / (p-1)^(1/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * t^((2*H+2)/(2*H+1))))) :=
  corollary_of_exactMoments hl (solution_exact_moments_lt_one W hl hu hs)

namespace BCC

/-- The physical functional in (1.7) on real unit weak H¹ profiles. The
white covariance integrates g⁴. The Riesz covariance integrates two copies of g². -/
def physicalVariationalValue (H : ℝ) : ℝ :=
  if H=1/2 then sSup (Set.range fun g : UnitProfile => sqrt (∫ x, (g.g x)^4) - ‖g.dg‖^2/2)
  else sSup (Set.range fun g : UnitProfile =>
    sqrt (Riesz.covarianceConstant H * ∫ z, Riesz.profileInteraction H g z) - ‖g.dg‖^2/2)

theorem physicalVariationalValue_eq {H : ℝ} (hl : 1/2≤H) (hu : H<1) :
    physicalVariationalValue H = (2:ℝ)^((1-H)/(1+H))*variationalSupremum H 1 := by
  rcases hl.eq_or_lt with rfl | h
  · rw [physicalVariationalValue,if_pos (rfl : (1/2:ℝ)=1/2)]
    simpa only [
      show (1-(1/2:ℝ))/(1+1/2) = 1/3 by norm_num] using white_half_gradient_normalization
  · rw [physicalVariationalValue,if_neg h.ne']
    exact Riesz.half_gradient_normalization h hu

/-- BCC22 (1.9) for the actual solution, d=1, θ=1, on the white and Riesz
branches. No external stochastic theorem is an argument to this result. -/
theorem solution_limit (hl : 1/2≤H) (hu : H<1) {δ : GaussianDivergence W}
    {u : SquareIntegrableField P} (hs : IsSkorokhodSolutionOn ⊤ W δ u) (x : ℝ) :
    Tendsto (fun pt : ℝ × ℝ => u.logMoment x pt.1 pt.2 /
      time (2-2*H) pt ^ ((4-(2-2*H))/(3-(2-2*H))))
      (comap (time (2-2*H)) atTop ⊓ principal {pt | 2 ≤ pt.1 ∧ 0 < pt.2})
      (𝓝 (rate (2-2*H) (physicalVariationalValue H))) := by
  have hh : -(1/4:ℝ)<H := by linarith
  obtain ⟨_,G,hG,hvar,hlim⟩ := solution_exact_moments_lt_one W hh hu hs
  have he := hvar.unique (variationalConstant_positive_scaling_lt_one hh hu).2.1
  rw [physicalVariationalValue_eq hl hu,← he]
  exact (limit_iff hh hG _).mpr (hlim x)

omit [IsProbabilityMeasure P] in
/-- The physical p-th absolute moment and the log Lᵖ norm differ by the
factor p in (1.10) and (1.11). This includes a zero sample. -/
theorem log_absolute_moment {f : Ω → ℝ} {p : ℝ} (hp : 0<p) (hf : AEStronglyMeasurable f P) :
    log (∫ ω, |f ω|^p ∂P) = p * log (lpNorm f (ENNReal.ofReal p) P) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  let M := ∫ ω, |f ω|^p ∂P
  have hm : 0≤M := integral_nonneg fun ω => rpow_nonneg (abs_nonneg _) _
  change log M = p*log (M^p⁻¹)
  rcases hm.eq_or_lt with h | h
  · rw [←h,zero_rpow (inv_ne_zero hp.ne'),log_zero,mul_zero]
  · rw [log_rpow h,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

/-- The two fixed-parameter limits in BCC22 (1.10) and (1.11), stated for
the expected absolute p-th power, with p itself in the high-order denominator. -/
theorem absolute_moment_limits (hl : 1/2≤H) (hu : H<1) {δ : GaussianDivergence W}
    {u : SquareIntegrableField P} (hs : IsSkorokhodSolutionOn ⊤ W δ u) (x : ℝ) :
    let α := 2-2*H
    let K := rate α (physicalVariationalValue H)
    (∀ p : ℝ, 2≤p → Tendsto (fun t : ℝ => log (∫ ω, |u.sample t x ω|^p ∂P)/t^((4-α)/(3-α)))
      atTop (𝓝 (p*(p-1)^(1/(3-α))*K))) ∧
    (∀ t : ℝ, 0<t → Tendsto (fun p : ℝ => log (∫ ω, |u.sample t x ω|^p ∂P)/p^((4-α)/(3-α)))
      atTop (𝓝 (t^((4-α)/(3-α))*K))) := by
  intro α K
  have h : -(1/4:ℝ)<H := by linarith
  obtain ⟨G,hG,hv,hlim⟩ := solution_moment_corollary_lt_one W h hu hs
  have hK : K = leadingConstant H G := by
    dsimp [K,α]
    rw [physicalVariationalValue_eq hl hu,←hv.unique (variationalConstant_positive_scaling_lt_one h hu).2.1,rate_eq h hG]
  let a := 1/(2*H+1)
  let q := (2*H+2)/(2*H+1)
  have hb : 3-α = 2*H+1 := by dsimp [α]; ring
  have hc : (4-α)/(3-α) = q := by rw [hb]; dsimp [α,q]; ring
  have hq : q=a+1 := by
    dsimp [q,a]
    have hn : 2*H+1≠0 := by linarith
    field_simp [hn]
    <;> ring
  have hm {p : ℝ} (hp : 0<p) (t : ℝ) :
      log (∫ ω, |u.sample t x ω|^p ∂P) = p*u.logMoment x p t := by
    exact log_absolute_moment hp (u.memLp t x).aestronglyMeasurable
  rw [hc,hb,hK]
  constructor
  · intro p hp
    have he := ((hlim x).1 p hp).const_mul p
    convert he using 1
    · funext t; rw [hm (by linarith : 0<p)]; ring
    · ring
  · intro t ht
    have ratio : Tendsto (fun p : ℝ => (p-1)/p) atTop (𝓝 1) := by
      have he : Tendsto (fun p : ℝ => 1-p⁻¹) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at he
      apply he.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
      field_simp [hp.ne']
    have hr : Tendsto (fun p : ℝ => ((p-1)/p)^a) atTop (𝓝 1) := by
      simpa only [Function.comp_def,one_rpow] using ((continuousAt_rpow_const (1:ℝ) a (Or.inl one_ne_zero)).tendsto.comp ratio)
    have he := ((hlim x).2 t ht).mul hr
    rw [mul_one,mul_comm (leadingConstant H G)] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with p hp
    have hp' : 0<p := by linarith
    have hp₁ : 0<p-1 := by linarith
    change (u.logMoment x p t/(p-1)^a)*(((p-1)/p)^a) = _
    rw [hm hp',hq,div_rpow hp₁.le hp'.le,rpow_add_one hp'.ne']
    field_simp [(rpow_pos_of_pos hp₁ a).ne',(rpow_pos_of_pos hp' a).ne',hp'.ne']

end BCC
end WXZ
