import WXZ.GammaAsymptotic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-! The factorial-power series of Lemma 2.5(ii). Write its argument as
`(t²)^a` and turn the sum into an integral of a step function on mesh 1/t. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace WXZ
namespace FactorialSeries

private def mass (t : ℝ) (n : ℕ) :=
  sqrt (2*π) * t * exp (-(t^2)) * (t^2)^n / n.factorial

private theorem mass_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < mass t n := by
  unfold mass
  positivity

private def indexAt (t z : ℝ) := ⌊t^2+t*z⌋₊

private theorem cell_nonneg (z : ℝ) : ∀ᶠ t : ℝ in atTop, 0 ≤ t^2+t*z := by
  filter_upwards [eventually_ge_atTop (max 1 (-z))] with t ht
  have h := mul_nonneg (show 0 ≤ t by linarith [le_max_left 1 (-z)]) (show 0 ≤ t+z by linarith [le_max_right 1 (-z)])
  linarith only [show t^2+t*z = t*(t+z) by ring,h]

private theorem index_center (z : ℝ) :
    Tendsto (fun t : ℝ => ((indexAt t z:ℝ)-t^2)/t) atTop (𝓝 z) := by
  have hl : Tendsto (fun t : ℝ => z-t⁻¹) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    apply (le_div_iff₀ ht).mpr
    have h := Nat.lt_floor_add_one (t^2+t*z)
    rw [sub_mul,inv_mul_cancel₀ ht.ne']
    change _ ≤ (⌊t^2+t*z⌋₊:ℝ)-t^2
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ), cell_nonneg z] with t ht h
    apply (div_le_iff₀ ht).mpr
    have hf := Nat.floor_le h
    dsimp [indexAt]
    linarith

private theorem log_cubic {u : ℝ} (h : |u| ≤ 1/2) :
    |log (1+u)-u+u^2/2| ≤ 2*|u|^3 := by
  have e := abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ,abs_neg] at e
  rw [show log (1+u)-u+u^2/2 = -u+u^2/2+log (1+u) by ring]
  refine e.trans ((div_le_iff₀ (by linarith : 0 < 1-|u|)).mpr ?_)
  nlinarith [mul_nonneg (pow_nonneg (abs_nonneg u) 3) (show 0 ≤ 1-2*|u| by linarith)]

/-- The normalized coefficient on the mesh cell containing z converges to
the standard Gaussian profile, for every real center t² tending to infinity. -/
private theorem mass_local (z : ℝ) :
    Tendsto (fun t => mass t (indexAt t z)) atTop (𝓝 (exp (-z^2/2))) := by
  let N := fun t : ℝ => (indexAt t z : ℝ)
  let v := fun t : ℝ => (N t-t^2)/t
  let r := fun t : ℝ => N t/t^2
  let u := fun t : ℝ => (t^2-N t)/N t
  have hv : Tendsto v atTop (𝓝 z) := index_center z
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := (hv.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_add 1
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [r,v]; field_simp; ring
  have hN : Tendsto N atTop atTop := by
    apply (hr.pos_mul_atTop (by norm_num : (0:ℝ)<1) (tendsto_pow_atTop (by decide : 2 ≠ 0))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [r]; field_simp
  have hi : Tendsto (fun t => indexAt t z) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact (hN.eventually_ge_atTop (n:ℝ)).mono fun t h => Nat.cast_le.mp h
  have good := (eventually_gt_atTop (0:ℝ)).and (hN.eventually_gt_atTop 0)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := ((hv.neg.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).div hr one_ne_zero)
    simp only [mul_zero,zero_div] at h
    apply h.congr'
    filter_upwards [good] with t ht
    dsimp [v,u,r]; field_simp [ht.1.ne',ht.2.ne']; ring
  have hq : Tendsto (fun t => N t*(u t)^2) atTop (𝓝 (z^2)) := by
    have h := (hv.pow 2).div hr one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [good] with t ht
    dsimp [v,u,r]; field_simp [ht.1.ne',ht.2.ne']; ring
  have herr : Tendsto (fun t => N t*(log (1+u t)-u t+(u t)^2/2)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (hq.mul hu.abs).const_mul 2
    simp only [abs_zero,mul_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => norm_nonneg _)
    filter_upwards [good,hu.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1/2)] with t ht hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht.2]
    refine (mul_le_mul_of_nonneg_left (log_cubic hb) ht.2.le).trans_eq ?_
    rw [pow_succ (|u t|) 2,sq_abs]; ring
  let L := log (2*π)/2
  have hf := log_factorial_stirling_limit.comp hi
  have hlog := (continuousAt_log one_ne_zero).tendsto.comp hr
  rw [log_one] at hlog
  have hlim := (((tendsto_const_nhds (x := L)).sub hf).sub (hlog.div_const 2)).add
    (herr.sub (hq.div_const 2))
  have hl : Tendsto (fun t => log (mass t (indexAt t z))) atTop (𝓝 (-z^2/2)) := by
    rw [show L-log (2*π)/2-0/2+(0-z^2/2) = -z^2/2 by dsimp [L]; ring] at hlim
    apply hlim.congr'
    filter_upwards [good] with t ht
    have ht' := ht.1
    have hn := ht.2
    have hy : 1+u t = t^2/N t := by dsimp [u]; field_simp; ring
    have hc : N t*u t = t^2-N t := by dsimp [u]; field_simp
    dsimp only [Function.comp_apply,L]
    rw [hy,log_div (by positivity) hn.ne']
    simp (disch := positivity) only [mass,log_div,log_mul,log_exp,log_sqrt,log_pow,r]
    dsimp [N] at hc hn ⊢
    nlinarith only [hc]
  have h := Real.continuous_exp.continuousAt.tendsto.comp hl
  apply h.congr'
  filter_upwards [good] with t ht
  exact exp_log (mass_pos ht.1 _)

private theorem mass_succ (t : ℝ) (n : ℕ) :
    mass t (n+1) * ((n:ℝ)+1) = mass t n * t^2 := by
  simp only [mass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

private theorem mass_le_mode {t : ℝ} (ht : 0 < t) (n : ℕ) :
    mass t n ≤ mass t ⌊t^2⌋₊ := by
  let m := ⌊t^2⌋₊
  have inc (k : ℕ) (hk : k < m) : mass t k ≤ mass t (k+1) := by
    have hk' : (k:ℝ)+1 ≤ t^2 := (show (k:ℝ)+1 ≤ m by exact_mod_cast hk).trans (Nat.floor_le (sq_nonneg t))
    apply (mul_le_mul_iff_left₀ (show 0 < (k:ℝ)+1 by positivity)).mp
    rw [mass_succ]
    exact mul_le_mul_of_nonneg_left hk' (mass_pos ht _).le
  have dec (k : ℕ) (hk : m ≤ k) : mass t (k+1) ≤ mass t k := by
    apply (mul_le_mul_iff_left₀ (show 0 < (k:ℝ)+1 by positivity)).mp
    rw [mass_succ]
    apply mul_le_mul_of_nonneg_left _ (mass_pos ht _).le
    have hmk : (m:ℝ) ≤ k := by exact_mod_cast hk
    exact (Nat.lt_floor_add_one (t^2)).le.trans (add_le_add_left hmk _)
  rcases le_total n m with h | h
  · have bound (k : ℕ) (hnk : n ≤ k) : k ≤ m → mass t n ≤ mass t k := by
      induction k,hnk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih => intro hk; exact (ih (by omega)).trans (inc k (by omega))
    exact bound m h le_rfl
  · induction n,h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (dec k hk).trans ih

private theorem eventually_mass_bound : ∀ᶠ t : ℝ in atTop, ∀ n, mass t n ≤ 2 := by
  have hm := (mass_local 0).eventually_le_const (show exp (-(0:ℝ)^2/2) < 2 by norm_num)
  filter_upwards [hm,eventually_gt_atTop (0:ℝ)] with t h ht n
  exact (mass_le_mode ht n).trans (by simpa [indexAt] using h)

private theorem tilt (q : ℝ) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    log (mass t n) = log (mass (t*exp (q/2)) n) +
      (t^2*(exp q-1)-n*q-q/2) := by
  have he : (exp (q/2))^2 = exp q := by rw [sq,← exp_add]; congr 1; ring
  simp (disch := positivity) only [mass, log_div,log_mul,log_pow,log_exp]
  rw [mul_pow,he]; ring

private theorem tilt_bound (b : ℝ) (hb : |b| = 1) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ,
      mass t n ≤ 2*exp (2-b*((n:ℝ)-t^2)/t) := by
  have hq : Tendsto (fun t : ℝ => b/t/2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul b).div_const 2
  have hs : Tendsto (fun t : ℝ => t*exp (b/t/2)) atTop atTop := by
    exact tendsto_id.atTop_mul_pos (exp_pos 0) (continuous_exp.continuousAt.tendsto.comp hq)
  filter_upwards [hs.eventually eventually_mass_bound,eventually_ge_atTop (1:ℝ)] with t h ht n
  let q := b/t
  have ht' : 0<t := by linarith
  have hab : |q| ≤ 1 := by
    rw [show |q| = 1/t by rw [abs_div,hb,abs_of_pos ht']]
    exact (div_le_one ht').mpr ht
  have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le hab)).2
  have hb2 : b^2 = 1 := by rw [←sq_abs,hb,one_pow]
  have hq2 : t^2*q^2=1 := by dsimp [q]; rw [div_pow]; field_simp [ht'.ne']; exact hb2
  have hprod := mul_le_mul_of_nonneg_left hx (sq_nonneg t)
  have htq : b*((n:ℝ)-t^2)/t = n*q-t^2*q := by dsimp [q]; ring
  have hc : t^2*(exp q-1)-n*q-q/2 ≤ 2-b*((n:ℝ)-t^2)/t := by
    rw [htq]; nlinarith only [hprod,hq2,(abs_le.mp hab).1]
  rw [← exp_log (mass_pos ht' n),tilt q t ht' n,exp_add,exp_log (mass_pos (mul_pos ht' (exp_pos _)) _)]
  exact mul_le_mul (h n) (exp_le_exp.mpr hc) (exp_pos _).le (by norm_num)

private def cellMass (t z : ℝ) : ℝ :=
  if 0 ≤ t^2+t*z then mass t (indexAt t z) else 0

private theorem cellMass_bound : ∀ᶠ t : ℝ in atTop, ∀ z : ℝ,
    cellMass t z ≤ 2*exp (3-|z|) := by
  filter_upwards [tilt_bound 1 (by norm_num),tilt_bound (-1) (by norm_num),
    eventually_ge_atTop (1:ℝ)] with t hplus hminus ht z
  unfold cellMass
  split_ifs with hc
  · have ht' : 0<t := by linarith
    have hf := Nat.floor_le hc
    have hg := Nat.lt_floor_add_one (t^2+t*z)
    by_cases hz : 0 ≤ z
    · apply (hplus _).trans
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
      rw [abs_of_nonneg hz,one_mul]
      have hh : z-1 ≤ ((indexAt t z:ℝ)-t^2)/t := by
        apply (le_div_iff₀ ht').mpr; dsimp [indexAt]; nlinarith
      linarith
    · apply (hminus _).trans
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
      rw [abs_of_neg (lt_of_not_ge hz),neg_one_mul,neg_div,sub_neg_eq_add]
      have hh : ((indexAt t z:ℝ)-t^2)/t ≤ z := by
        apply (div_le_iff₀ ht').mpr; dsimp [indexAt]; nlinarith
      linarith
  · positivity

private theorem cell_integral_limit {a : ℝ} (ha : 0<a) :
    Tendsto (fun t : ℝ => ∫ z : ℝ, (cellMass t z)^a) atTop (𝓝 (sqrt (π/(a/2)))) := by
  let bound := fun z : ℝ => ((2:ℝ)*exp 3)^a * exp (-a*|z|)
  have hi : Integrable (fun z : ℝ => exp (-a*|z|)) := by
    rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ))]
    apply IntegrableOn.union
    · apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
      intro z hz
      change exp (a*z) = exp (-a*|z|)
      rw [abs_of_nonpos (show z ≤ 0 from hz),neg_mul_neg]
    · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun _ measurableSet_Ioi
      intro z hz
      change exp (-a*z) = exp (-a*|z|)
      rw [abs_of_pos (show 0 < z from hz)]
  rw [← integral_gaussian (a/2)]
  apply tendsto_integral_filter_of_dominated_convergence bound _ _ (hi.const_mul _) _
  · refine .of_forall fun t => Measurable.aestronglyMeasurable ?_
    have hm : Measurable (fun z : ℝ => indexAt t z) := by exact Nat.measurable_floor.comp (show Measurable (fun z : ℝ => t^2+t*z) by fun_prop)
    have hf : Measurable (fun z : ℝ => cellMass t z) := by
      unfold cellMass
      apply Measurable.ite (measurableSet_le measurable_const (by fun_prop)) _ measurable_const
      exact (measurable_of_countable (mass t)).comp hm
    fun_prop
  · filter_upwards [cellMass_bound,eventually_gt_atTop (0:ℝ)] with t hb ht
    refine .of_forall fun z => ?_
    have hc : 0 ≤ cellMass t z := by unfold cellMass; split_ifs <;> first | exact (mass_pos ht _).le | rfl
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hc _)]
    apply (rpow_le_rpow hc (hb z) ha.le).trans_eq
    dsimp [bound]
    rw [exp_sub,← mul_div_assoc,div_rpow (by positivity) (exp_pos _).le,← exp_mul,div_eq_mul_inv]
    congr 1
    rw [← exp_neg]; congr 1; ring
  · refine .of_forall fun z => ?_
    have h := (mass_local z).rpow_const (p := a) (.inl (exp_pos _).ne')
    rw [← exp_mul,show -z^2/2*a = -(a/2)*z^2 by ring] at h
    exact h.congr' ((cell_nonneg z).mono fun t ht => by simp [cellMass,ht])

private def step (f : ℕ → ℝ) (x : ℝ) := if 0 ≤ x then f ⌊x⌋₊ else 0

private theorem integral_step {f : ℕ → ℝ} (hf : Summable f) (hp : ∀ n, 0 ≤ f n) :
    (∫ x : ℝ, step f x) = ∑' n, f n := by
  let cell := fun n : ℕ => Ico (n:ℝ) (n+1)
  let F := fun n : ℕ => (cell n).indicator (fun _ => f n)
  have hi (n : ℕ) : Integrable (F n) := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)
  have hval (n : ℕ) : ∫ x, F n x = f n := by
    rw [show (∫ x, F n x) = _ from integral_indicator measurableSet_Ico,setIntegral_const,
      Real.volume_real_Ico_of_le (by linarith : (n:ℝ) ≤ n+1)]
    simp
  have hn (n : ℕ) (x : ℝ) : ‖F n x‖ = F n x :=
    abs_of_nonneg (indicator_nonneg (fun _ _ => hp n) _)
  have hs : Summable (fun n => ∫ x, ‖F n x‖) := by simpa only [hn,hval] using hf
  rw [← (tsum_congr hval : (∑' n, ∫ x, F n x) = _),integral_tsum_of_summable_integral_norm hi hs]
  apply integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : 0 ≤ x
  · rw [tsum_eq_single ⌊x⌋₊]
    · have hc : x ∈ cell ⌊x⌋₊ := ⟨Nat.floor_le hx,Nat.lt_floor_add_one _⟩
      simp [step,hx,F,hc]
    intro n hn'
    exact indicator_of_notMem (s := cell n) (fun h => hn' ((Nat.floor_eq_iff hx).mpr h).symm) (fun _ : ℝ => f n)
  · have hz (n : ℕ) : F n x = 0 := indicator_of_notMem (fun h => hx ((Nat.cast_nonneg n).trans h.1)) _
    simp [step,hx,hz]

private theorem integral_cells {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ z : ℝ, (cellMass t z)^a) =
      t⁻¹ * (sqrt (2*π)*t*exp (-(t^2)))^a *
        ∑' n : ℕ, ((t^2)^n/(n.factorial:ℝ))^a := by
  let f := fun n : ℕ => (mass t n)^a
  let c := sqrt (2*π)*t*exp (-(t^2))
  have hc : 0 < c := by dsimp [c]; positivity
  have eqf (n : ℕ) : f n = c^a * ((t^2)^n/(n.factorial:ℝ))^a := by
    dsimp [f,mass,c]; rw [mul_div_assoc, mul_rpow hc.le (by positivity)]
  have hf : Summable f := by
    simp_rw [funext eqf]
    exact ((factorial_power_series_bound ha (by norm_num : (1:ℝ)<2) (sq_nonneg t)).1).mul_left _
  have eqc (z : ℝ) : (cellMass t z)^a = step f (t^2+t*z) := by
    unfold cellMass step indexAt
    split_ifs <;> simp [f,ha.ne']
  simp_rw [eqc]
  rw [show (∫ z : ℝ, step f (t^2+t*z)) = _ from
    Measure.integral_comp_mul_left (fun w => step f (t^2+w)) t,
    integral_add_left_eq_self,smul_eq_mul,abs_of_pos (inv_pos.mpr ht),integral_step hf
      (fun n => rpow_nonneg (mass_pos ht n).le _)]
  simp_rw [eqf,tsum_mul_left]
  ring

/-- The exact factorial-series equivalent in Lemma 2.5(ii), with the
original argument x and the full leading constant. -/
theorem factorial_series_asymptotic {a : ℝ} (ha : 0<a) :
    Tendsto (fun x : ℝ => (∑' n : ℕ, x^n/(n.factorial:ℝ)^a) /
      ((2*π)^((1-a)/2)/sqrt a * x^((1-a)/(2*a))*exp (a*x^(1/a))))
      atTop (𝓝 1) := by
  let t := fun x : ℝ => x^(1/(2*a))
  have ht : Tendsto t atTop atTop := tendsto_rpow_atTop (by positivity)
  have hG : 0 < sqrt (π/(a/2)) := by positivity
  have h := ((cell_integral_limit ha).comp ht).div_const (sqrt (π/(a/2)))
  rw [div_self hG.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have ht' : 0 < t x := rpow_pos_of_pos hx _
  have hs : (t x)^2 = x^(1/a) := by
    dsimp only [t]; rw [← rpow_mul_natCast hx.le]; congr 1; push_cast; field_simp
  have hy : ((t x)^2)^a = x := by rw [hs,← rpow_mul hx.le,one_div_mul_cancel ha.ne',rpow_one]
  have he (n : ℕ) : (((t x)^2)^n/(n.factorial:ℝ))^a = x^n/(n.factorial:ℝ)^a := by
    rw [div_rpow (by positivity) (by positivity),←rpow_pow_comm (sq_nonneg _),hy]
  dsimp only [Function.comp_apply]
  rw [integral_cells ha ht']
  simp_rw [he]
  have hcoeff : (t x)⁻¹ * (sqrt (2*π)*t x*exp (-(t x)^2))^a / sqrt (π/(a/2)) =
      ((2*π)^((1-a)/2)/sqrt a * x^((1-a)/(2*a))*exp (a*x^(1/a)))⁻¹ := by
    apply Real.log_injOn_pos
    · simp only [mem_Ioi]; positivity
    · simp only [mem_Ioi]; positivity
    rw [hs]
    simp (disch := positivity) only [log_inv,log_mul,log_div,log_rpow,log_sqrt,log_exp,t]
    field_simp
    ring
  calc
    _ = ((t x)⁻¹ * (sqrt (2*π)*t x*exp (-(t x)^2))^a / sqrt (π/(a/2))) *
        (∑' n : ℕ, x^n/(n.factorial:ℝ)^a) := by ring
    _ = _ := by rw [hcoeff]; ring

end FactorialSeries
end WXZ
