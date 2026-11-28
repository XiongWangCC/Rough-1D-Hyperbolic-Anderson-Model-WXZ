import WXZ.PotentialPicard
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Testing the full-line wave field against an integrable positive ground state. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Asymptotics
namespace WXZ

/-- The scalar ground-state ODE on the time half-line, using only right-hand
derivatives there. The translated hyperbolic invariant compares the two endpoints. -/
theorem wavePairing_eq_cosh_of_ode {F D : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hF : ∀ s, 0 ≤ s → HasDerivWithinAt F (D s) (Ici 0) s)
    (hD : ∀ s, 0 ≤ s → HasDerivWithinAt D (Λ * F s) (Ici 0) s)
    (hD₀ : D 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    F t = F 0 * Real.cosh (t * Real.sqrt Λ) := by
  let k := Real.sqrt Λ
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr hΛ).ne'
  have hk₂ : k^2 = Λ := Real.sq_sqrt hΛ.le
  let A (s : ℝ) := F s * Real.cosh ((t-s)*k) + D s * Real.sinh ((t-s)*k) / k
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt A 0 (Ici 0) s := by
    have harg : HasDerivAt (fun s : ℝ => (t-s)*k) (-k) s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).mul_const k
    convert ((hF s hs).mul harg.cosh.hasDerivWithinAt).add
      (((hD s hs).mul harg.sinh.hasDerivWithinAt).div_const k) using 1
    rw [← hk₂]
    field_simp
    ring
  have eqn := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := A)
    (fun s hs => ((hd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht,le_rfl⟩
  simpa only [A, sub_self, zero_mul, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero,
    zero_div, add_zero, sub_zero, hD₀] using eqn

/-- A classical integrable eigenfunction transfers the spatial wave operator
onto its eigenvalue. The L¹ conditions on the three eigenfunction derivatives
and uniform bounds on the spatial slice justify both integrations by parts. -/
theorem groundState_spatial_pairing {ψ ψ' ψ'' u u' u'' V : ℝ → ℝ} {Λ : ℝ}
    (hψ : Integrable ψ) (hdψ : Integrable ψ') (hddψ : Integrable ψ'')
    (dψ : ∀ x, HasDerivAt ψ (ψ' x) x) (ddψ : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (du : ∀ x, HasDerivAt u (u' x) x) (ddu : ∀ x, HasDerivAt u' (u'' x) x)
    (mu'' : AEStronglyMeasurable u'' volume) (mV : AEStronglyMeasurable V volume)
    {A B C M : ℝ} (bu : ∀ x, ‖u x‖ ≤ A) (bu' : ∀ x, ‖u' x‖ ≤ B)
    (bu'' : ∀ x, ‖u'' x‖ ≤ C) (bV : ∀ x, ‖V x‖ ≤ M)
    (he : ∀ᵐ x ∂volume, ψ'' x = (Λ - V x) * ψ x) :
    (∫ x, ψ x * (u'' x + V x * u x)) = Λ * ∫ x, ψ x * u x := by
  have mu : AEStronglyMeasurable u volume :=
    (show Continuous u from continuous_iff_continuousAt.mpr fun x => (du x).continuousAt).aestronglyMeasurable
  have mu' : AEStronglyMeasurable u' volume :=
    (show Continuous u' from continuous_iff_continuousAt.mpr fun x => (ddu x).continuousAt).aestronglyMeasurable
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => dψ x) (fun x _ => ddu x)
    (hψ.mul_bdd mu'' (.of_forall bu'')) (hdψ.mul_bdd mu' (.of_forall bu'))
    (hψ.mul_bdd mu' (.of_forall bu'))
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => ddψ x) (fun x _ => du x)
    (hdψ.mul_bdd mu' (.of_forall bu')) (hddψ.mul_bdd mu (.of_forall bu))
    (hdψ.mul_bdd mu (.of_forall bu))
  have hv := hψ.mul_bdd mV (.of_forall bV)
  have iV : Integrable (fun x => ψ x * (V x * u x)) := by
    simpa only [mul_assoc] using hv.mul_bdd mu (.of_forall bu)
  calc
    _ = (∫ x, ψ x * u'' x) + ∫ x, ψ x * (V x * u x) := by
      simp_rw [mul_add]; exact integral_add (hψ.mul_bdd mu'' (.of_forall bu'')) iV
    _ = ∫ x, ψ'' x * u x + ψ x * (V x * u x) := by
      rw [h₁, h₂, neg_neg, integral_add (hddψ.mul_bdd mu (.of_forall bu)) iV]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]; ring

/-- Differentiation against an integrable weight on a closed time half-line.
A stripwise spatial bound controls the difference quotients, including at time zero. -/
theorem hasDerivWithinAt_weighted_wave_pairing {ψ : ℝ → ℝ} {u du : ℝ → ℝ → ℝ}
    (hψ : Integrable ψ) (hi : ∀ s, 0 ≤ s → Integrable (fun x => ψ x * u s x))
    (hd : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun r => u r x) (du s x) (Ici 0) s)
    (hb : ∀ T, 0 ≤ T → ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ x, ‖du s x‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun r => ∫ x, ψ x * u r x)
      (∫ x, ψ x * du t x) (Ici 0) t := by
  let l := 𝓝[Ici 0 \ {t}] t
  let Q (s x : ℝ) := (ψ x * u s x - ψ x * u t x) / (s-t)
  have hem : ∀ᶠ s in l, s ∈ Ici 0 \ {t} := self_mem_nhdsWithin
  have hlt : ∀ᶠ s in l, s < t+1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : t < t+1))
  obtain ⟨C, hC⟩ := hb (t+1) (by linarith)
  have hm : ∀ᶠ s in l, AEStronglyMeasurable (Q s) volume :=
    hem.mono fun s hs => ((hi s hs.1).sub (hi t ht) |>.div_const (s-t)).aestronglyMeasurable
  have bound : ∀ᶠ s in l, ∀ᵐ x ∂volume, ‖Q s x‖ ≤ ‖ψ x‖ * C := by
    filter_upwards [hem, hlt] with s hs hs'
    filter_upwards with x
    have hds : 0 < ‖s-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs.2)
    have hst := (convex_Icc (0:ℝ) (t+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr.1 x).mono Icc_subset_Ici_self)
      (fun r hr => hC r hr x) (show t ∈ Icc 0 (t+1) from ⟨ht,by linarith⟩) ⟨hs.1,hs'.le⟩
    dsimp only [Q]
    rw [← mul_sub, mul_div_assoc, norm_mul, norm_div]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hds).mpr hst) (norm_nonneg _)
  have lim : ∀ᵐ x ∂volume, Tendsto (fun s => Q s x) l (𝓝 (ψ x * du t x)) := by
    filter_upwards with x
    apply (hasDerivWithinAt_iff_tendsto_slope.mp ((hd t ht x).const_mul (ψ x))).congr
    intro s
    exact slope_def_field _ t s
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply (tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖ * C) hm bound
    (hψ.norm.mul_const C) lim).congr'
  filter_upwards [hem] with s hs
  rw [slope_def_field, ← integral_sub (hi s hs.1) (hi t ht), ← integral_div]

/-- Physical pairing used to test the deterministic Picard field. -/
def groundStateWavePairing (ψ V : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, ψ x * potentialPicard V t x

@[simp] theorem groundStateWavePairing_zero (ψ V : ℝ → ℝ) :
    groundStateWavePairing ψ V 0 = ∫ x, ψ x := by simp [groundStateWavePairing]

/-- Removing the constant term from both Picard's series and its positive
majorant gives the quadratic small-time estimate, uniformly in space. -/
theorem potentialPicard_sub_one_le {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ x, ‖V x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖potentialPicard V t x - 1‖ ≤ Real.cosh (t * Real.sqrt M) - 1 := by
  let a (n : ℕ) := potentialPicardTerm V n t x
  let c (n : ℕ) := M^n * t^(2*n) / (2*n).factorial
  have ha : Summable (fun n => ‖a n‖) := potentialPicardTerm_summable_norm hV hM ht x
  have hc : HasSum c (Real.cosh (t * Real.sqrt M)) :=
    hasSum_potentialPicard_majorant ((norm_nonneg _).trans (hM 0)) t
  have h := ha.of_norm.sum_add_tsum_nat_add 1
  have h' := hc.summable.sum_add_tsum_nat_add 1
  have h₀ : a 0 = 1 := potentialPicardTerm_zero V t x
  have hc₀ : c 0 = 1 := by simp [c]
  rw [Finset.sum_range_one, h₀] at h
  rw [Finset.sum_range_one, hc₀, hc.tsum_eq] at h'
  have hs : Summable (fun n => ‖a (n+1)‖) := (summable_nat_add_iff 1).mpr ha
  have hs' : Summable (fun n => c (n+1)) := (summable_nat_add_iff 1).mpr hc.summable
  have bound : (∑' n, ‖a (n+1)‖) ≤ ∑' n, c (n+1) :=
    hs.tsum_le_tsum (fun n => potentialPicardTerm_norm_le hV hM (n+1) ht x) hs'
  have ht₁ : potentialPicard V t x - 1 = ∑' n, a (n+1) := by
    change (∑' n, a n) - 1 = _
    linarith only [h]
  have ht₂ : Real.cosh (t * Real.sqrt M) - 1 = ∑' n, c (n+1) := by linarith only [h']
  rw [ht₁, ht₂]
  exact (norm_tsum_le_tsum_norm hs).trans bound

/-- The pairing has zero initial right velocity for every L¹ weight,
directly from the nonconstant Picard terms. -/
theorem groundStateWavePairing_initialVelocity {V ψ : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ x, ‖V x‖ ≤ M) (hψ : Integrable ψ) :
    HasDerivWithinAt (groundStateWavePairing ψ V) 0 (Ici 0) 0 := by
  let k := Real.sqrt M
  have major : (fun t : ℝ => Real.cosh (t*k) - 1) =o[𝓝[Ici 0] 0] fun t => t := by
    have h : HasDerivWithinAt (fun t : ℝ => Real.cosh (t*k)) 0 (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const k).cosh.hasDerivWithinAt (s := Ici 0))
    simpa only [zero_mul, Real.cosh_zero, smul_zero, sub_zero] using h.isLittleO
  apply HasDerivWithinAt.of_isLittleO
  simp only [smul_zero, sub_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _ major
  apply Asymptotics.IsBigO.of_bound (∫ x, ‖ψ x‖)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hw : Measurable (potentialPicard V t) :=
    (potentialPicard_measurable hV).comp (f := fun x : ℝ => (t,x)) (by fun_prop)
  have hi : Integrable (fun x => ψ x * potentialPicard V t x) :=
    hψ.mul_bdd hw.aestronglyMeasurable (.of_forall (potentialPicard_norm_le_cosh hV hM ht))
  rw [groundStateWavePairing_zero, groundStateWavePairing, ← integral_sub hi hψ,
    ← integral_mul_const, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
  apply norm_integral_le_of_norm_le (hψ.norm.mul_const _)
  filter_upwards with x
  rw [← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (potentialPicard_sub_one_le hV hM ht x) (norm_nonneg _)

/-- From the actual pairing ODE and zero initial velocity, the positive
ground state supplies the lower bound on the spatial supremum. -/
theorem potentialPicard_cosh_le_sup_of_pairing_ode {V ψ D : ℝ → ℝ} {Λ M : ℝ}
    (hV : Measurable V) (hM : ∀ x, ‖V x‖ ≤ M) (hΛ : 0 < Λ)
    (hψ : Integrable ψ) (hψ₀ : ∀ᵐ x ∂volume, 0 ≤ ψ x) (hmass : 0 < ∫ x, ψ x)
    (hF : ∀ s, 0 ≤ s → HasDerivWithinAt (groundStateWavePairing ψ V) (D s) (Ici 0) s)
    (hD : ∀ s, 0 ≤ s → HasDerivWithinAt D (Λ * groundStateWavePairing ψ V s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh (t * Real.sqrt Λ) ≤ ⨆ x : ℝ, ‖potentialPicard V t x‖ := by
  let S := ⨆ x : ℝ, ‖potentialPicard V t x‖
  have hbd : BddAbove (range (fun x => ‖potentialPicard V t x‖)) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact potentialPicard_norm_le_cosh hV hM ht x⟩
  have hw : Measurable (potentialPicard V t) :=
    (potentialPicard_measurable hV).comp (f := fun x : ℝ => (t,x)) (by fun_prop)
  have hi : Integrable (fun x => ψ x * potentialPicard V t x) :=
    hψ.mul_bdd hw.aestronglyMeasurable (.of_forall (potentialPicard_norm_le_cosh hV hM ht))
  have h := integral_mono_ae hi (hψ.mul_const S)
    (hψ₀.mono fun x hx => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (le_ciSup hbd x)) hx)
  change groundStateWavePairing ψ V t ≤ _ at h
  have hD₀ : D 0 = 0 := (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _
    (hF 0 le_rfl) (groundStateWavePairing_initialVelocity hV hM hψ)
  rw [integral_mul_const, wavePairing_eq_cosh_of_ode hΛ hF hD hD₀ ht, groundStateWavePairing_zero] at h
  exact le_of_mul_le_mul_left h hmass

/-- Ground-state testing of the actual physical series given its classical
wave equation and the stripwise derivative bounds. Neither derivative of the
integrated pairing nor its initial conditions are additional hypotheses. -/
theorem potentialPicard_cosh_le_sup_of_classical_eigenfunction
    {V ψ ψ' ψ'' : ℝ → ℝ} {wt wtt wx wxx : ℝ → ℝ → ℝ} {Λ M : ℝ}
    (hV : Measurable V) (hM : ∀ x, ‖V x‖ ≤ M) (hΛ : 0 < Λ)
    (hψ : Integrable ψ) (hdψ : Integrable ψ') (hddψ : Integrable ψ'')
    (hψ₀ : ∀ᵐ x ∂volume, 0 ≤ ψ x) (hmass : 0 < ∫ x, ψ x)
    (dψ : ∀ x, HasDerivAt ψ (ψ' x) x) (ddψ : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (heigen : ∀ᵐ x ∂volume, ψ'' x = (Λ - V x) * ψ x)
    (dt : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (potentialPicard V · x) (wt s x) (Ici 0) s)
    (dtt : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (wt · x) (wtt s x) (Ici 0) s)
    (dx : ∀ s, 0 ≤ s → ∀ x, HasDerivAt (potentialPicard V s) (wx s x) x)
    (dxx : ∀ s, 0 ≤ s → ∀ x, HasDerivAt (wx s) (wxx s x) x)
    (mwt : ∀ s, 0 ≤ s → AEStronglyMeasurable (wt s) volume)
    (mwxx : ∀ s, 0 ≤ s → AEStronglyMeasurable (wxx s) volume)
    (hb : ∀ T, 0 ≤ T → ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ x,
      ‖wt s x‖ ≤ C ∧ ‖wtt s x‖ ≤ C ∧ ‖wx s x‖ ≤ C ∧ ‖wxx s x‖ ≤ C)
    (hpde : ∀ s, 0 ≤ s → ∀ x, wtt s x = wxx s x + V x * potentialPicard V s x)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh (t * Real.sqrt Λ) ≤ ⨆ x : ℝ, ‖potentialPicard V t x‖ := by
  apply potentialPicard_cosh_le_sup_of_pairing_ode (D := fun s => ∫ x, ψ x * wt s x)
    hV hM hΛ hψ hψ₀ hmass _ _ ht
  · intro s hs
    refine hasDerivWithinAt_weighted_wave_pairing hψ ?_ dt ?_ hs
    · intro r hr
      have hm : Measurable (potentialPicard V r) :=
        (potentialPicard_measurable hV).comp (f := fun x : ℝ => (r,x)) (by fun_prop)
      exact hψ.mul_bdd hm.aestronglyMeasurable (.of_forall (potentialPicard_norm_le_cosh hV hM hr))
    · intro T hT
      obtain ⟨C,hC⟩ := hb T hT
      exact ⟨C,fun r hr x => (hC r hr x).1⟩
  · intro s hs
    have hI (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => ψ x * wt r x) := by
      obtain ⟨C,hC⟩ := hb r hr
      exact hψ.mul_bdd (mwt r hr) (.of_forall fun x => (hC r ⟨hr,le_rfl⟩ x).1)
    have hbtt (T : ℝ) (hT : 0 ≤ T) : ∃ C : ℝ, ∀ r ∈ Icc 0 T, ∀ x, ‖wtt r x‖ ≤ C := by
      obtain ⟨C,hC⟩ := hb T hT
      exact ⟨C,fun r hr x => (hC r hr x).2.1⟩
    have hd := hasDerivWithinAt_weighted_wave_pairing hψ hI dtt hbtt hs
    obtain ⟨C,hC⟩ := hb s hs
    have hinner := groundState_spatial_pairing hψ hdψ hddψ dψ ddψ (dx s hs) (dxx s hs)
      (mwxx s hs) hV.aestronglyMeasurable (potentialPicard_norm_le_cosh hV hM hs)
      (fun x => (hC s ⟨hs,le_rfl⟩ x).2.2.1) (fun x => (hC s ⟨hs,le_rfl⟩ x).2.2.2) hM heigen
    simpa only [groundStateWavePairing, hpde s hs, hinner] using hd

end WXZ
