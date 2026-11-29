import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! Exponential tail estimates for a positive square-integrable solution of the
one-dimensional ground-state equation. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal SchwartzMap ContDiff
namespace WXZ

private theorem monotone_ray {u du : ℝ → ℝ} {R : ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hs : ∀ x ≥ R, 0 ≤ du x) : MonotoneOn u (Ici R) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt).continuousOn
    (fun x _ => (hu x).hasDerivWithinAt) (fun x hx => hs x (interior_subset hx))

private theorem antitone_ray {u du : ℝ → ℝ} {R : ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hs : ∀ x ≥ R, du x ≤ 0) : AntitoneOn u (Ici R) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt).continuousOn
    (fun x _ => (hu x).hasDerivWithinAt) (fun x hx => hs x (interior_subset hx))

private theorem hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun y => Real.exp (a*y)) (Real.exp (a*x)*a) x := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul a).exp)

/-- A positive square-integrable function with `u″ ≥ b²u` on a right half-line
decays there at rate `b`; its derivative satisfies the same estimate one unit later. -/
theorem groundState_decay_right {u du ddu : ℝ → ℝ} {R b : ℝ} (hb : 0 < b)
    (hu : ∀ x, HasDerivAt u (du x) x) (hd : ∀ x, HasDerivAt du (ddu x) x)
    (hpos : ∀ x, 0 < u x) (hL : MemLp u 2 volume)
    (hineq : ∀ x ≥ R, b^2 * u x ≤ ddu x) :
    (∀ x ≥ R, u x ≤ Real.exp (b*R) * u R * Real.exp (-b*x)) ∧
    (∀ x ≥ R+1, |du x| ≤ Real.exp (b*R) * u R * Real.exp b * Real.exp (-b*x)) := by
  have hmono : MonotoneOn du (Ici R) :=
    monotone_ray hd (fun x hx => (mul_nonneg (sq_nonneg _) (hpos x).le).trans (hineq x hx))
  have hneg (x : ℝ) (hx : R ≤ x) : du x ≤ 0 := by
    by_contra! hbad
    have hg : MonotoneOn u (Ici x) := monotone_ray hu
      (fun y hy => hbad.le.trans (hmono hx (hx.trans hy) hy))
    let ε : ℝ≥0 := ⟨u x, (hpos x).le⟩
    have hε : ε ≠ 0 := fun h => (hpos x).ne' (congrArg NNReal.toReal h)
    have fin := hL.meas_ge_lt_top (by norm_num) (by norm_num) hε
    have hsub : Ici x ⊆ {y | ε ≤ ‖u y‖₊} := by
      intro y hy
      change ε ≤ ‖u y‖₊
      exact_mod_cast (show u x ≤ ‖u y‖ by rw [Real.norm_of_nonneg (hpos y).le]; exact hg (show x ∈ Ici x from le_refl x) hy hy)
    exact (not_lt_of_ge (by simp : (⊤ : ℝ≥0∞) ≤ (volume : Measure ℝ) (Ici x)))
      ((measure_mono hsub).trans_lt fin)
  have hdec := antitone_ray hu hneg
  let A (x : ℝ) := Real.exp (-b*x) * (du x + b*u x)
  have hA (x : ℝ) : HasDerivAt A (Real.exp (-b*x) * (ddu x - b^2*u x)) x := by
    convert (hasDerivAt_exp_mul (-b) x).mul ((hd x).add ((hu x).const_mul b)) using 1
    simp only [Pi.add_apply]
    ring
  have hAm : MonotoneOn A (Ici R) := monotone_ray hA
    (fun x hx => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hineq x hx)))
  have hsl (x : ℝ) (hx : R ≤ x) : du x + b*u x ≤ 0 := by
    have he : Tendsto (fun y : ℝ => Real.exp (-b*y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
    have hlim : Tendsto (fun y : ℝ => Real.exp (-b*y) * (b*u R)) atTop (𝓝 0) := by
      simpa only [zero_mul] using he.mul_const (b*u R)
    have hAx : A x ≤ 0 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      filter_upwards [eventually_ge_atTop x] with y hy
      have hyR := hx.trans hy
      refine (hAm hx hyR hy).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have hyu := hdec (le_refl R) hyR hyR
      linarith [hneg y hyR, mul_le_mul_of_nonneg_left hyu hb.le]
    exact nonpos_of_mul_nonpos_right hAx (Real.exp_pos _)
  have hB (x : ℝ) : HasDerivAt (fun y => Real.exp (b*y) * u y)
      (Real.exp (b*x) * (du x + b*u x)) x := by
    convert (hasDerivAt_exp_mul b x).mul (hu x) using 1
    ring
  have hBm := antitone_ray hB fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hsl x hx)
  have hval (x : ℝ) (hx : R ≤ x) : u x ≤ Real.exp (b*R) * u R * Real.exp (-b*x) := by
    have h := hBm (le_refl R) hx hx
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm (u x)] using h
  refine ⟨hval, fun x hx => ?_⟩
  have hxr : R ≤ x-1 := by linarith
  have hlt : x-1 < x := by linarith
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope u hlt
    (continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt).continuousOn
    (fun y _ => (hu y).differentiableAt.differentiableWithinAt)
  rw [(hu z).deriv, show x-(x-1)=1 by ring, div_one] at he
  have hdx := hmono (hxr.trans hz.1.le) (hxr.trans hlt.le) hz.2.le
  rw [abs_of_nonpos (hneg x (hxr.trans hlt.le))]
  calc
    -du x ≤ u (x-1) := by linarith [hpos x]
    _ ≤ _ := (hval (x-1) hxr).trans_eq (by rw [show -b*(x-1) = b + (-b*x) by ring, Real.exp_add]; ring)

private theorem decay_sum_right {u du ddu : ℝ → ℝ} {R b K : ℝ} (hb : 0 < b)
    (hu : ∀ x, HasDerivAt u (du x) x) (hd : ∀ x, HasDerivAt du (ddu x) x)
    (hpos : ∀ x, 0 < u x) (hL : MemLp u 2 volume)
    (hineq : ∀ x ≥ R, b^2 * u x ≤ ddu x) (hK : 0 ≤ K) (hmag : ∀ x, |ddu x| ≤ K*u x) :
    ∃ C : ℝ, ∀ x ≥ R+1, |u x| + |du x| + |ddu x| ≤ C * Real.exp (-b*x) := by
  obtain ⟨h0,h1⟩ := groundState_decay_right hb hu hd hpos hL hineq
  let A := Real.exp (b*R)*u R
  refine ⟨A + A*Real.exp b + K*A, fun x hx => ?_⟩
  have h0x := h0 x (by linarith)
  have h2x := (hmag x).trans (mul_le_mul_of_nonneg_left h0x hK)
  rw [abs_of_pos (hpos x)]
  exact (add_le_add (add_le_add h0x (h1 x hx)) h2x).trans_eq (by dsimp [A]; ring)

/-- For every decay rate below `√Λ`, the state and its first two derivatives have a common
two-sided exponential majorant. A positive square-integrable solution of the ODE suffices. -/
theorem groundState_exponential_decay (V : 𝓢(ℝ, ℝ)) {Λ b : ℝ} (hb : 0 < b) (hgap : b^2 < Λ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) (hL : MemLp u 2 volume)
    (heq : ∀ x, deriv (deriv u) x = (Λ - V x)*u x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| + |deriv u x| + |deriv (deriv u) x|
      ≤ C * Real.exp (-b*|x|) := by
  let du := deriv u
  let w := deriv du
  have hu' (x : ℝ) : HasDerivAt u (du x) x := (hu.differentiable (by norm_num) x).hasDerivAt
  have hd (x : ℝ) : HasDerivAt du (w x) x :=
    (((show ContDiff ℝ 1 du from hu.deriv').differentiable one_ne_zero) x).hasDerivAt
  let K := |Λ| + SchwartzMap.seminorm ℝ 0 0 V
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (apply_nonneg _ _)
  have hmag (x : ℝ) : |w x| ≤ K * u x := by
    rw [show w x = _ from heq x, abs_mul, abs_of_pos (hpos x)]
    apply mul_le_mul_of_nonneg_right _ (hpos x).le
    exact (abs_sub _ _).trans (add_le_add le_rfl (SchwartzMap.norm_le_seminorm ℝ V x))
  have hright : Tendsto V atTop (𝓝 0) := V.tendsto_cocompact.mono_left atTop_le_cocompact
  have hleft : Tendsto (fun x : ℝ => V (-x)) atTop (𝓝 0) :=
    (V.tendsto_cocompact.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp (hright.eventually_lt_const (by linarith : 0 < Λ-b^2))
  obtain ⟨r₂,hr₂⟩ := eventually_atTop.mp (hleft.eventually_lt_const (by linarith : 0 < Λ-b^2))
  let R := max 0 (max r₁ r₂)
  have hR0 : 0 ≤ R := le_max_left _ _
  have hr₁R : r₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hr₂R : r₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₁,hC₁⟩ := decay_sum_right (R := R) hb hu' hd hpos hL (fun x hx => by
    rw [show w x = _ from heq x]
    exact mul_le_mul_of_nonneg_right (by linarith [hr₁ x (hr₁R.trans hx)]) (hpos x).le) hK hmag
  have hur (x : ℝ) : HasDerivAt (fun y => u (-y)) (-du (-x)) x := by
    simpa using! (hu' (-x)).comp x (hasDerivAt_neg x)
  have hdr (x : ℝ) : HasDerivAt (fun y => -du (-y)) (w (-x)) x := by
    simpa using! ((hd (-x)).comp x (hasDerivAt_neg x)).neg
  have hLr : MemLp (fun x : ℝ => u (-x)) 2 volume := hL.comp_measurePreserving (Measure.measurePreserving_neg volume)
  obtain ⟨C₂,hC₂⟩ := decay_sum_right (R := R) hb hur hdr (fun x => hpos (-x)) hLr (fun x hx => by
    rw [show w (-x) = _ from heq (-x)]
    exact mul_le_mul_of_nonneg_right (by linarith [hr₂ x (hr₂R.trans hx)]) (hpos (-x)).le) hK (fun x => hmag (-x))
  let S (x : ℝ) := |u x| + |du x| + |w x|
  have hS : Continuous S := (hu.continuous.abs.add (hu.continuous_deriv (by norm_num)).abs).add
    ((show ContDiff ℝ 1 du from hu.deriv').continuous_deriv le_rfl).abs
  have hcomp := isCompact_Icc (α := ℝ) (a := -(R+1)) (b := R+1)
  let F (x : ℝ) := S x / Real.exp (-b*|x|)
  have hF : Continuous F := hS.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨C₀,hC₀⟩ := (hcomp.image hF).bddAbove
  let C := max 1 (max C₀ (max C₁ C₂))
  have hC₀' : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁' : C₁ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  change S x ≤ C * Real.exp (-b*|x|)
  by_cases hx : R+1 ≤ x
  · rw [abs_of_nonneg (by linarith : 0 ≤ x)]
    exact (hC₁ x hx).trans (mul_le_mul_of_nonneg_right hC₁' (Real.exp_pos _).le)
  by_cases hl : R+1 ≤ -x
  · rw [abs_of_nonpos (by linarith : x ≤ 0)]
    have h := hC₂ (-x) hl
    simp only [neg_neg, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₂' (Real.exp_pos _).le)
  · apply (div_le_iff₀ (Real.exp_pos _)).mp
    exact (hC₀ (mem_image_of_mem F (show x ∈ Icc (-(R+1)) (R+1) from ⟨by linarith, by linarith⟩))).trans hC₀'

private theorem integrable_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-b*|x|)) volume := by
  apply integrableOn_univ.mp
  rw [← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hb 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

private theorem exists_groundState_envelope (V : 𝓢(ℝ, ℝ)) {Λ : ℝ} (hΛ : 0 < Λ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) (hL : MemLp u 2 volume)
    (heq : ∀ x, deriv (deriv u) x = (Λ - V x)*u x) :
    ∃ b > 0, ∃ C : ℝ, ∀ x, |u x| + |deriv u x| + |deriv (deriv u) x| ≤
      C * Real.exp (-b*|x|) := by
  let b := Real.sqrt Λ / 2
  have hb : 0 < b := half_pos (Real.sqrt_pos.mpr hΛ)
  have hgap : b^2 < Λ := by dsimp [b]; nlinarith [Real.sq_sqrt hΛ.le]
  obtain ⟨C, _, hC⟩ := groundState_exponential_decay V hb hgap hu hpos hL heq
  exact ⟨b,hb,C,hC⟩

/-- For a strictly positive spectral value, a positive square-integrable classical solution has
integrable state, slope, and second derivative on the whole real line. -/
theorem groundState_integrable (V : 𝓢(ℝ, ℝ)) {Λ : ℝ} (hΛ : 0 < Λ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) (hL : MemLp u 2 volume)
    (heq : ∀ x, deriv (deriv u) x = (Λ - V x)*u x) :
    Integrable u volume ∧ Integrable (deriv u) volume ∧ Integrable (deriv (deriv u)) volume := by
  obtain ⟨b,hb,C,hC⟩ := exists_groundState_envelope V hΛ hu hpos hL heq
  have hm := (integrable_exp_neg_abs hb).const_mul C
  have hd : ContDiff ℝ 1 (deriv u) := hu.deriv'
  refine ⟨hm.mono' hu.continuous.aestronglyMeasurable ?_,
    hm.mono' hd.continuous.aestronglyMeasurable ?_,
    hm.mono' (hd.continuous_deriv le_rfl).aestronglyMeasurable ?_⟩
  all_goals
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    linarith [hC x, abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv (deriv u) x)]

/-- The state, its slope, and its second derivative tend to zero at both ends of the line. -/
theorem groundState_tendsto_zero (V : 𝓢(ℝ, ℝ)) {Λ : ℝ} (hΛ : 0 < Λ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) (hL : MemLp u 2 volume)
    (heq : ∀ x, deriv (deriv u) x = (Λ - V x)*u x) :
    Tendsto u (cocompact ℝ) (𝓝 0) ∧ Tendsto (deriv u) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (deriv (deriv u)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨b,hb,C,hC⟩ := exists_groundState_envelope V hΛ hu hpos hL heq
  have he : Tendsto (fun y : ℝ => Real.exp (-b*y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have hh : Tendsto (fun x : ℝ => C * Real.exp (-b*|x|)) (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero, Real.norm_eq_abs] using! (he.comp (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul C
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hh
    rw [Real.norm_eq_abs]
    linarith [hC x, abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv (deriv u) x)]

end WXZ
