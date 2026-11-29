import WXZ.ScoreDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Recover a square-root primitive across the zero set of a nonnegative
density. The regularized derivatives are dominated by the proposed derivative. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace WXZ.Occupation

private theorem interval_of_local {d : ℝ → ℝ} (hd : LocallyIntegrable d volume) (a b : ℝ) :
    IntervalIntegrable d volume a b :=
  intervalIntegrable_iff.mpr ((hd.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private theorem primitive_regular {w d : ℝ → ℝ} (hd : LocallyIntegrable d volume)
    (hp : ∀ a b, w b-w a = ∫ x in a..b, d x) :
    (∀ a b, AbsolutelyContinuousOnInterval w a b) ∧ ∀ᵐ x, HasDerivAt w (d x) x := by
  have he (a : ℝ) : w = fun t => w a + ∫ x in a..t, d x := by
    funext t; linarith only [hp a t]
  constructor
  · intro a b
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => w a) a b :=
      (contDiffOn_const : ContDiffOn ℝ 1 _ _).absolutelyContinuousOnInterval
    exact he a ▸ hc.add ((interval_of_local hd a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  · filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hd] with x hx
    simpa only [← he 0] using (hx 0).const_add (w 0)

theorem squareRoot_primitive {w s : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hs : Measurable s) (hi : LocallyIntegrable (fun x => -(w x*s x)) volume)
    (hprim : ∀ a b, w b-w a = ∫ x in a..b, -(w x*s x))
    (hd : LocallyIntegrable (fun x => -(s x*√(w x))/2) volume) (a b : ℝ) :
    √(w b)-√(w a) = ∫ x in a..b, -(s x*√(w x))/2 := by
  let d := fun x => -(s x*√(w x))/2
  let F := fun e x => d x * (√(w x)/√(w x+e))
  obtain ⟨hac,hder⟩ := primitive_regular hi hprim
  have hreg (e : ℝ) (he : 0 < e) :
      (∫ x in a..b, F e x) = √(w b+e)-√(w a+e) := by
    obtain ⟨B,hB⟩ := isCompact_uIcc.bddAbove_image (hw.continuousOn (s := uIcc a b))
    have hφ : ContDiffOn ℝ 1 (fun t : ℝ => √(t+e)) (Icc 0 B) :=
      (contDiffOn_id.add contDiffOn_const).sqrt (fun t ht => (add_pos_of_nonneg_of_pos ht.1 he).ne')
    obtain ⟨K,hK⟩ := hφ.exists_lipschitzOnWith (by decide) (convex_Icc ..) isCompact_Icc
    have hc := hK.comp_absolutelyContinuousOnInterval (g := w)
      (fun x hx => ⟨hp x,hB ⟨x,hx,rfl⟩⟩) (hac a b)
    calc
      _ = ∫ x in a..b, deriv (fun t => √(w t+e)) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hder] with x hx _
        rw [((hx.add_const e).sqrt (add_pos_of_nonneg_of_pos (hp x) he).ne').deriv]
        dsimp [F,d]; ring_nf; rw [Real.sq_sqrt (hp x)]
      _ = _ := hc.integral_deriv_eq_sub
  let e := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have he (n) : 0 < e n := by dsimp [e]; positivity
  have hl : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hr (x) : Tendsto (fun n => √(w x+e n)) atTop (𝓝 (√(w x))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := w x) |>.add hl).sqrt
  have hlim : Tendsto (fun n => ∫ x in a..b, F (e n) x) atTop (𝓝 (∫ x in a..b, d x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => ‖d x‖)
    · exact .of_forall fun n => by
        apply Measurable.aestronglyMeasurable
        exact ((hs.mul hw.sqrt.measurable).neg.div_const 2).mul
          (hw.sqrt.measurable.div ((hw.add continuous_const).sqrt.measurable))
    · refine .of_forall fun n => .of_forall fun x _ => ?_
      have hnn := Real.sqrt_nonneg (w x)
      have hlt := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hp x) (he n))
      rw [show ‖F (e n) x‖ = ‖d x‖ * |√(w x)/√(w x+e n)| from norm_mul ..,
        abs_of_nonneg (div_nonneg hnn hlt.le)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hlt).mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (he n).le)))
    · exact (interval_of_local hd a b).norm
    · refine .of_forall fun x _ => ?_
      by_cases h : w x = 0
      · simp [F,d,h]
      · have hx := tendsto_const_nhds (x := √(w x)) |>.div (hr x) (Real.sqrt_pos.2 (lt_of_le_of_ne (hp x) (Ne.symm h))).ne'
        simpa only [F,Pi.div_apply,div_self (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hp x) (Ne.symm h))),mul_one] using (tendsto_const_nhds (x := d x)).mul hx
  apply tendsto_nhds_unique ((hr b).sub (hr a))
  exact hlim.congr (fun n => hreg (e n) (he n))

theorem weakDerivative_of_primitive {g d : ℝ → ℝ} (hd : LocallyIntegrable d volume)
    (hp : ∀ a b, g b-g a = ∫ x in a..b, d x)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ x, g x*deriv q x) = -(∫ x, d x*q x) := by
  obtain ⟨R,hR,hbound⟩ := hc.isBounded.exists_pos_norm_le
  let A := -(R+1)
  let B := R+1
  have hab : A ≤ B := by dsimp [A,B]; linarith
  have hsub {x} (hx : x ∈ tsupport q) : A < x ∧ x < B := by
    have h := abs_le.mp (hbound x hx); dsimp [A,B]; constructor <;> linarith [h.1,h.2]
  have hqa : q A = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl _ (hsub hx).1))
  have hqb : q B = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl _ (hsub hx).2))
  have he {x} (hx : x ∉ Ioc A B) : x ∉ tsupport q :=
    fun h => hx ⟨(hsub h).1,(hsub h).2.le⟩
  have hleft {x} (hx : x ∉ Ioc A B) : g x*deriv q x=0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => he hx (tsupport_deriv_subset h)),mul_zero]
  have hright {x} (hx : x ∉ Ioc A B) : d x*q x=0 := by
    rw [image_eq_zero_of_notMem_tsupport (he hx),mul_zero]
  obtain ⟨hg,hder⟩ := primitive_regular hd hp
  have h := (hg A B).integral_mul_deriv_eq_deriv_mul
    ((hq.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval (a := A) (b := B))
  have heq : (∫ x in A..B, deriv g x*q x) = ∫ x in A..B, d x*q x :=
    intervalIntegral.integral_congr_ae (hder.mono fun x hx _ => by rw [hx.deriv])
  rw [heq,hqa,hqb,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hleft hx),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hright hx)] at h
  simpa using h

end WXZ.Occupation
