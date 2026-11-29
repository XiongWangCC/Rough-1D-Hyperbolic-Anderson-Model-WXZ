import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Endpoint calculus for the one-dimensional wave cone on the full time line. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
namespace WXZ

private theorem param_fixed {F P : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) (hP : Continuous P.uncurry)
    (hd : ∀ q s, HasDerivAt (F · s) (P q s) q) (a b t : ℝ) :
    HasDerivAt (fun q => ∫ s in a..b, F q s) (∫ s in a..b, P t s) t := by
  have hc (q : ℝ) : Continuous (F q) := hF.comp (continuous_const.prodMk continuous_id)
  have hp (q : ℝ) : Continuous (P q) := hP.comp (continuous_const.prodMk continuous_id)
  let K := Icc (t-1) (t+1) ×ˢ uIcc a b
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image (hP.norm.continuousOn (s := K))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := P)
    (s := Icc (t-1) (t+1)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith)) (.of_forall fun q => (hc q).aestronglyMeasurable)
    ((hc t).intervalIntegrable a b) (hp t).aestronglyMeasurable _ intervalIntegrable_const _).2
  · exact .of_forall fun s hs q hq => hC ⟨(q,s), ⟨hq,uIoc_subset_uIcc hs⟩, rfl⟩
  · exact .of_forall fun s _ q _ => hd q s

private theorem param_moving {F P : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) (hP : Continuous P.uncurry)
    (hd : ∀ q s, HasDerivAt (F · s) (P q s) q) (a t : ℝ) :
    HasDerivAt (fun q => ∫ s in a..q, F q s) ((∫ s in a..t, P t s) + F t t) t := by
  let A (q : ℝ) := ∫ r in (0:ℝ)..1, F q ((q-t)*r+t)
  have hA : Continuous A := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hF.comp (continuous_fst.prodMk (((continuous_fst.sub continuous_const).mul continuous_snd).add continuous_const))
  have he (q : ℝ) : (q-t)*A q = ∫ s in t..q, F q s := by
    simpa only [A, smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
      intervalIntegral.smul_integral_comp_mul_add (F q) (a := (0:ℝ)) (b := 1) (q-t) t
  have ht : A t = F t t := by simp [A]
  have ht' : HasDerivAt (fun q => ∫ s in t..q, F q s) (F t t) t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    rw [← ht]
    apply ((hA.tendsto t).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [slope_def_field, intervalIntegral.integral_same, sub_zero, ← he]
    exact (mul_div_cancel_left₀ (A q) (sub_ne_zero.mpr hq)).symm
  apply ((param_fixed hF hP hd a t t).add ht').congr_of_eventuallyEq
  filter_upwards with q
  have hc : Continuous (F q) := hF.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a t) (hc.intervalIntegrable t q)).symm

/-- Integral of the source along a right- or left-moving characteristic. -/
def waveRay (Q : ℝ → ℝ → ℝ) (e t x : ℝ) : ℝ :=
  ∫ s in 0..t, Q s (x + e*(t-s))

/-- The oriented light cone integral. It has a classical extension to negative time. -/
def waveCone (Q : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1/2 : ℝ) * ∫ s in 0..t, ∫ z in x-(t-s)..x+(t-s), Q s z

theorem continuous_waveRay {Q : ℝ → ℝ → ℝ} (hQ : Continuous Q.uncurry) (e : ℝ) :
    Continuous (fun p : ℝ × ℝ => waveRay Q e p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_fst
  exact hQ.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2 + e*(p.1.1-p.2))) (by fun_prop)

private def waveWindow (Q : ℝ → ℝ → ℝ) (t x s : ℝ) := ∫ z in x-(t-s)..x+(t-s), Q s z

private theorem window_eq (Q : ℝ → ℝ → ℝ) (hQ : Continuous Q.uncurry) (t x s : ℝ) :
    waveWindow Q t x s = (∫ z in 0..x+(t-s), Q s z) - ∫ z in 0..x-(t-s), Q s z := by
  have hc : Continuous (Q s) := hQ.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm

private theorem continuous_window {Q : ℝ → ℝ → ℝ} (hQ : Continuous Q.uncurry) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => waveWindow Q p.1.1 p.1.2 p.2) := by
  simp_rw [window_eq _ hQ]
  apply Continuous.sub <;> apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  all_goals fun_prop

private theorem window_hasDeriv {Q : ℝ → ℝ → ℝ} (hQ : Continuous Q.uncurry)
    {f g : ℝ → ℝ} {a b c : ℝ} (h : HasDerivAt f a c) (k : HasDerivAt g b c) (s : ℝ) :
    HasDerivAt (fun r => waveWindow Q (f r) (g r) s)
      (Q s (g c+(f c-s)) * (b+a) - Q s (g c-(f c-s)) * (b-a)) c := by
  have hc : Continuous (Q s) := hQ.comp (continuous_const.prodMk continuous_id)
  have d (y : ℝ) : HasDerivAt (fun v => ∫ z in 0..v, Q s z) (Q s y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [window_eq _ hQ, Function.comp_def, Pi.sub_def, Pi.add_def] using ((d _).comp c (k.add (h.sub_const s))).sub
    ((d _).comp c (k.sub (h.sub_const s)))

/-- Spatial derivative of the cone integral from the two characteristic traces. -/
theorem waveCone_hasSpaceDeriv {Q : ℝ → ℝ → ℝ} (hQ : Continuous Q.uncurry) (t x : ℝ) :
    HasDerivAt (waveCone Q t) ((1/2:ℝ) * (waveRay Q 1 t x - waveRay Q (-1) t x)) x := by
  let F (q s : ℝ) := waveWindow Q t q s
  let P (q s : ℝ) := Q s (q+(t-s)) - Q s (q-(t-s))
  have hF : Continuous F.uncurry := (continuous_window hQ).comp
    (f := fun p : ℝ × ℝ => ((t,p.1),p.2)) (by fun_prop)
  have hP : Continuous P.uncurry := (hQ.comp (f := fun p : ℝ × ℝ => (p.2,p.1+(t-p.2))) (by fun_prop)).sub
    (hQ.comp (f := fun p : ℝ × ℝ => (p.2,p.1-(t-p.2))) (by fun_prop))
  have hd (q s : ℝ) : HasDerivAt (F · s) (P q s) q := by
    simpa only [F,P, id_eq,add_zero,sub_zero,mul_one] using
      window_hasDeriv hQ (hasDerivAt_const q t) (hasDerivAt_id q) s
  have hi (e : ℝ) : Continuous (fun s => Q s (x+e*(t-s))) :=
    hQ.comp (f := fun s => (s,x+e*(t-s))) (by fun_prop)
  have he : (∫ s in 0..t, P x s) = waveRay Q 1 t x - waveRay Q (-1) t x := by
    unfold waveRay
    rw [← intervalIntegral.integral_sub ((hi 1).intervalIntegrable _ _) ((hi (-1)).intervalIntegrable _ _)]
    simp only [P,one_mul,neg_one_mul,sub_eq_add_neg]
  rw [← he]
  exact (param_fixed hF hP hd 0 t x).const_mul (1/2:ℝ)

/-- Time derivative of the cone integral; the contribution of the cone tip vanishes. -/
theorem waveCone_hasTimeDeriv {Q : ℝ → ℝ → ℝ} (hQ : Continuous Q.uncurry) (t x : ℝ) :
    HasDerivAt (waveCone Q · x) ((1/2:ℝ) * (waveRay Q 1 t x + waveRay Q (-1) t x)) t := by
  let F (q s : ℝ) := waveWindow Q q x s
  let P (q s : ℝ) := Q s (x+(q-s)) + Q s (x-(q-s))
  have hF : Continuous F.uncurry := (continuous_window hQ).comp
    (f := fun p : ℝ × ℝ => ((p.1,x),p.2)) (by fun_prop)
  have hP : Continuous P.uncurry := (hQ.comp (f := fun p : ℝ × ℝ => (p.2,x+(p.1-p.2))) (by fun_prop)).add
    (hQ.comp (f := fun p : ℝ × ℝ => (p.2,x-(p.1-p.2))) (by fun_prop))
  have hd (q s : ℝ) : HasDerivAt (F · s) (P q s) q := by
    simpa [F,P] using window_hasDeriv hQ (hasDerivAt_id q) (hasDerivAt_const q x) s
  have hi (e : ℝ) : Continuous (fun s => Q s (x+e*(t-s))) :=
    hQ.comp (f := fun s => (s,x+e*(t-s))) (by fun_prop)
  have he : (∫ s in 0..t, P t s) + F t t = waveRay Q 1 t x + waveRay Q (-1) t x := by
    unfold waveRay
    rw [← intervalIntegral.integral_add ((hi 1).intervalIntegrable _ _) ((hi (-1)).intervalIntegrable _ _)]
    simp [P,F,waveWindow,sub_eq_add_neg]
  rw [← he]
  exact (param_moving hF hP hd 0 t).const_mul (1/2:ℝ)

/-- Both characteristic endpoints move at unit speed under spatial translation. -/
theorem waveRay_hasSpaceDeriv {Q Qx : ℝ → ℝ → ℝ}
    (hQ : Continuous Q.uncurry) (hQx : Continuous Qx.uncurry)
    (hd : ∀ s y, HasDerivAt (Q s) (Qx s y) y) (e t x : ℝ) :
    HasDerivAt (waveRay Q e t) (waveRay Qx e t x) x := by
  let Φ (p : ℝ × ℝ) := (p.2,p.1+e*(t-p.2))
  have hc : Continuous Φ := by dsimp [Φ]; fun_prop
  exact param_fixed (F := fun q s => Q s (q+e*(t-s))) (P := fun q s => Qx s (q+e*(t-s)))
    (hQ.comp hc) (hQx.comp hc) (fun q s => by
      simpa only [mul_one, Function.comp_def, id_eq] using (hd s _).comp q ((hasDerivAt_id q).add_const (e*(t-s)))) 0 t x

/-- At the moving time endpoint a ray contributes the source itself. -/
theorem waveRay_hasTimeDeriv {Q Qx : ℝ → ℝ → ℝ}
    (hQ : Continuous Q.uncurry) (hQx : Continuous Qx.uncurry)
    (hd : ∀ s y, HasDerivAt (Q s) (Qx s y) y) (e t x : ℝ) :
    HasDerivAt (waveRay Q e · x) (e * waveRay Qx e t x + Q t x) t := by
  let Φ (p : ℝ × ℝ) := (p.2,x+e*(p.1-p.2))
  have hc : Continuous Φ := by dsimp [Φ]; fun_prop
  have h := param_moving (F := fun q s => Q s (x+e*(q-s))) (P := fun q s => e*Qx s (x+e*(q-s)))
    (hQ.comp hc) (continuous_const.mul (hQx.comp hc)) (fun q s => by
      simpa only [mul_one, one_mul, mul_comm e, Function.comp_def, id_eq] using (hd s _).comp q (((hasDerivAt_id q).sub_const s).const_mul e |>.const_add x)) 0 t
  simpa only [waveRay, intervalIntegral.integral_const_mul, sub_self, mul_zero, add_zero] using h

end WXZ
