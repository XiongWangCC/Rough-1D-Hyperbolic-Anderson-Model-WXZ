import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second-chaos obstruction

The deterministic integral in WXZ, equation `phi`, on the positive-frequency strip
used in the nonexistence proof. Formulas involving division by a frequency are used
only away from zero. Tail divergence is stated using the extended nonnegative integral.
-/

namespace WXZ.SecondChaos

open MeasureTheory Set Real
open scoped ENNReal

/-- The integrand in equation `phi`, at scalar frequencies `a` and `b`. -/
noncomputable def integrand (t a b s : ℝ) : ℝ :=
  Real.sin ((t - s) * b) / b * ((1 - Real.cos (a * s)) / a ^ 2)

/-- The unsymmetrized Fourier kernel after the first time integration, at x = 0. -/
noncomputable def kernel (t a b : ℝ) : ℝ :=
  ∫ s in 0..t, integrand t a b s

private theorem sine_argument_le {t b s : ℝ} (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1 / t) (hs : s ∈ Icc 0 t) :
    (t - s) * b ≤ Real.pi / 2 := by
  have htb : b * t ≤ 1 := (le_div_iff₀ ht).mp hb'
  have hsmall := mul_le_mul_of_nonneg_right (show t - s ≤ t by linarith [hs.1]) hb.le
  nlinarith [Real.two_le_pi]

private theorem integrand_nonneg {t b s : ℝ} (a : ℝ) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1 / t) (hs : s ∈ Icc 0 t) :
    0 ≤ integrand t a b s := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (sub_nonneg.mpr hs.2) hb.le)
    (show (t - s) * b ≤ Real.pi by linarith [sine_argument_le ht hb hb' hs, Real.pi_pos])
  exact mul_nonneg (div_nonneg hsin hb.le)
    (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg a))

/-- Both summands of the symmetrized Fourier kernel are nonnegative on the strip. -/
theorem kernel_nonneg {t b : ℝ} (a : ℝ) (ht : 0 < t) (hb : 0 < b) (hb' : b ≤ 1 / t) :
    0 ≤ kernel t a b :=
  intervalIntegral.integral_nonneg ht.le fun _ hs => integrand_nonneg a ht hb hb' hs

/-- The pointwise lower bound in the proof of `thm_ham`, valid on a slightly larger strip. -/
theorem kernel_lower {t a b : ℝ} (ht : 0 < t) (ha : 4 / t ≤ a)
    (hb : 0 < b) (hb' : b ≤ 1 / t) :
    t ^ 2 / (4 * Real.pi * a ^ 2) ≤ kernel t a b := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity : 0 < 4 / t) ha
  have hat : 4 ≤ a * t := (div_le_iff₀ ht).mp ha
  have hhalf : 0 ≤ t / 2 := by positivity
  have hcoef : 0 ≤ t / (Real.pi * a ^ 2) := by positivity
  have hend : t / 4 ≤ t / 2 - a⁻¹ * Real.sin (a * (t / 2)) := by
    have hinv : a⁻¹ ≤ t / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ ha0]
      nlinarith
    have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one (a * (t / 2))) (inv_nonneg.mpr ha0.le)
    linarith
  let f : ℝ → ℝ := fun s => 1 - Real.cos (a * s)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous (integrand t a b) := by unfold integrand; fun_prop
  have hint : (∫ s in 0..t / 2, f s) = t / 2 - a⁻¹ * Real.sin (a * (t / 2)) := by
    unfold f
    have hc : Continuous (fun s : ℝ => Real.cos (a * s)) := by fun_prop
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => Real.cos (a * s))
      (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..),
      intervalIntegral.integral_const,
      intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) ha0.ne', integral_cos]
    simp [smul_eq_mul]
  calc
    t ^ 2 / (4 * Real.pi * a ^ 2) = t / (Real.pi * a ^ 2) * (t / 4) := by
      field_simp [ne_of_gt Real.pi_pos, ha0.ne']
    _ ≤ t / (Real.pi * a ^ 2) * ∫ s in 0..t / 2, f s := by
      rw [hint]
      exact mul_le_mul_of_nonneg_left hend hcoef
    _ = ∫ s in 0..t / 2, t / (Real.pi * a ^ 2) * f s :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in 0..t / 2, integrand t a b s := by
      apply intervalIntegral.integral_mono_on hhalf
        ((continuous_const.mul hf).intervalIntegrable ..) (hg.intervalIntegrable ..)
      intro s hs
      have hs' : s ∈ Icc 0 t := ⟨hs.1, by linarith [hs.2]⟩
      have hsine := Real.mul_le_sin (mul_nonneg (sub_nonneg.mpr hs'.2) hb.le)
        (sine_argument_le ht hb hb' hs')
      have hlow : t / Real.pi ≤ Real.sin ((t - s) * b) / b := by
        rw [le_div_iff₀ hb]
        refine le_trans ?_ hsine
        have htime : t ≤ 2 * (t - s) := by linarith [hs.2]
        calc
          t / Real.pi * b ≤ (2 * (t - s)) / Real.pi * b :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htime Real.pi_pos.le) hb.le
          _ = _ := by ring
      have hw : 0 ≤ f s / a ^ 2 :=
        div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg a)
      calc
        t / (Real.pi * a ^ 2) * f s = t / Real.pi * (f s / a ^ 2) := by
          field_simp [ne_of_gt Real.pi_pos, ha0.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hlow hw
    _ ≤ kernel t a b := by
      refine intervalIntegral.integral_mono_interval le_rfl hhalf (by linarith)
        ?_ (hg.intervalIntegrable ..)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact integrand_nonneg a ht hb hb' ⟨hs.1.le, hs.2⟩

/-- Sharp integrability criterion for the tail after the frequency-strip reduction. -/
theorem tail_integrable_iff {t : ℝ} (ht : 0 < t) (H : ℝ) :
    IntegrableOn (fun a : ℝ => a ^ (-2 - 4 * H)) (Ioi (4 / t)) ↔ -(1 / 4 : ℝ) < H := by
  rw [integrableOn_Ioi_rpow_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The lower bound diverges also at the endpoint, where the integrand is 1/a. -/
theorem tail_lintegral_eq_top {t H : ℝ} (ht : 0 < t) (hH : H ≤ -(1 / 4 : ℝ)) :
    ∫⁻ a : ℝ in Ioi (4 / t), ENNReal.ofReal (a ^ (-2 - 4 * H)) = ⊤ := by
  by_contra hfinite
  apply (not_lt_of_ge hH)
  apply (tail_integrable_iff ht H).mp
  refine ⟨(by fun_prop : Measurable fun a : ℝ => a ^ (-2 - 4 * H)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact lt_top_iff_ne_top.mpr hfinite
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact Real.rpow_nonneg (le_of_lt (lt_trans (by positivity : 0 < 4 / t) ha)) _

/-- The squared symmetrized kernel on a frequency slice, up to the positive
constant 1 / (4 (2π)²) coming from symmetrization and the spectral measure. -/
noncomputable def spectralIntegrand (H t a b : ℝ) : ℝ :=
  (kernel t a b + kernel t (b - a) b) ^ 2 * |a| ^ (1 - 2 * H) * |b - a| ^ (1 - 2 * H)

/-- Uniform weighted lower bound along the strip from the nonexistence proof. -/
theorem spectralIntegrand_lower {H t a b : ℝ} (hH : H < 1 / 2)
    (ht : 0 < t) (ha : 4 / t ≤ a) (hb : 0 < b) (hb' : b ≤ 1 / t) :
    (t ^ 2 / (4 * Real.pi)) ^ 2 * (3 / 4 : ℝ) ^ (1 - 2 * H) * a ^ (-2 - 4 * H)
      ≤ spectralIntegrand H t a b := by
  let q := 1 - 2 * H
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity : 0 < 4 / t) ha
  have hgap : (3 / 4 : ℝ) * a ≤ a - b := by
    have hb4 : 4 * b ≤ a := calc
      4 * b ≤ 4 * (1 / t) := mul_le_mul_of_nonneg_left hb' (by norm_num)
      _ = 4 / t := by ring
      _ ≤ a := ha
    linarith
  have hgap0 : 0 ≤ a - b := le_trans (by positivity) hgap
  have hweight := Real.rpow_le_rpow (by positivity : 0 ≤ (3 / 4 : ℝ) * a) hgap hq
  rw [Real.mul_rpow (by norm_num : 0 ≤ (3 / 4 : ℝ)) ha0.le] at hweight
  have hk := kernel_lower ht ha hb hb'
  have hsum : t ^ 2 / (4 * Real.pi * a ^ 2) ≤ kernel t a b + kernel t (b - a) b :=
    hk.trans (le_add_of_nonneg_right (kernel_nonneg _ ht hb hb'))
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 2 / (4 * Real.pi * a ^ 2)) hsum 2
  have hpow : a ^ (-2 - 4 * H) = a ^ q * a ^ q / a ^ (4 : ℕ) := by
    rw [show -2 - 4 * H = (q + q) - (4 : ℕ) by dsimp [q]; ring,
      Real.rpow_sub ha0, Real.rpow_add ha0, Real.rpow_natCast]
  unfold spectralIntegrand
  rw [abs_of_pos ha0, abs_of_nonpos (by linarith : b - a ≤ 0), neg_sub, hpow]
  change _ ≤ (kernel t a b + kernel t (b - a) b) ^ 2 * a ^ q * (a - b) ^ q
  calc
    _ = (t ^ 2 / (4 * Real.pi * a ^ 2)) ^ 2 * a ^ q * ((3 / 4 : ℝ) ^ q * a ^ q) := by
      change (t ^ 2 / (4 * Real.pi)) ^ 2 * (3 / 4 : ℝ) ^ q * _ = _
      field_simp [ha0.ne', Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg ha0.le q))
      hweight (mul_nonneg (Real.rpow_nonneg (by norm_num) q) (Real.rpow_nonneg ha0.le q))
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ha0.le q))

/-- For each positive b ≤ 1/t, the whole second-chaos spectral slice has infinite mass
in the high-frequency tail when H ≤ -1/4. -/
theorem spectral_slice_eq_top {H t b : ℝ} (hH : H ≤ -(1 / 4 : ℝ)) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1 / t) :
    ∫⁻ a : ℝ in Ioi (4 / t), ENNReal.ofReal (spectralIntegrand H t a b) = ⊤ := by
  let C := (t ^ 2 / (4 * Real.pi)) ^ 2 * (3 / 4 : ℝ) ^ (1 - 2 * H)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ᵐ a ∂volume.restrict (Ioi (4 / t)),
      ENNReal.ofReal C * ENNReal.ofReal (a ^ (-2 - 4 * H)) ≤
        ENNReal.ofReal (spectralIntegrand H t a b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (spectralIntegrand_lower (by linarith) ht (le_of_lt ha) hb hb')
  have h := lintegral_mono_ae hbound
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tail_lintegral_eq_top ht hH] at h
  rw [ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hC))] at h
  exact top_unique h

/-- Divergence on the positive-measure strip from the nonexistence proof,
as an iterated extended integral in the coordinates b = ξ₁ + ξ₂ and a = ξ₁. -/
theorem spectral_strip_eq_top {H t : ℝ} (ht : 0 < t) (hH : H ≤ -(1 / 4 : ℝ)) :
    (∫⁻ b : ℝ in Ioc (1 / (2 * t)) (1 / t),
      ∫⁻ a : ℝ in Ioi (4 / t), ENNReal.ofReal (spectralIntegrand H t a b)) = ⊤ := by
  have hwidth : 0 < 1 / t - 1 / (2 * t) := by
    exact sub_pos.mpr (one_div_lt_one_div_of_lt ht (by linarith))
  calc
    _ = ∫⁻ _b : ℝ in Ioc (1 / (2 * t)) (1 / t), (⊤ : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact spectral_slice_eq_top hH ht
        (lt_trans (by positivity : 0 < 1 / (2 * t)) hb.1) hb.2
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc,
        ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hwidth))]

/-- The Fourier time simplex, in a and b coordinates. The sinc convention makes
both wave multipliers valid even when a frequency vanishes. -/
noncomputable def orderedKernel (t a b : ℝ) : ℝ :=
  ∫ s in 0..t, ((t - s) * Real.sinc ((t - s) * b)) *
    ∫ r in 0..s, r * Real.sinc (r * a)

private theorem multiplier_of_ne_zero {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    r * Real.sinc (r * a) = Real.sin (a * r) / a := by
  by_cases hr : r = 0
  · simp [hr]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hr ha), mul_comm a r]
  field_simp [hr, ha]

private theorem integratedMultiplier {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    (∫ r in 0..s, r * Real.sinc (r * a)) = (1 - Real.cos (a * s)) / a ^ 2 := by
  simp_rw [multiplier_of_ne_zero ha]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_left Real.sin ha, integral_sin]
  simp only [mul_zero, Real.cos_zero, smul_eq_mul]
  field_simp [ha]

theorem orderedKernel_eq_kernel {a b : ℝ} (t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    orderedKernel t a b = kernel t a b := by
  unfold orderedKernel kernel integrand
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [multiplier_of_ne_zero hb, integratedMultiplier ha, mul_comm b (t - s)]

/-- The symmetrized second Fourier coefficient at x = 0 in the original frequencies.
The time integral has already removed the first simplex variable by the change r = s − s₁. -/
noncomputable def symmetricCoefficient (t ξ η : ℝ) : ℝ :=
  (orderedKernel t ξ (ξ + η) + orderedKernel t η (ξ + η)) / 2

private theorem measurable_spectralIntegrand {t : ℝ} (ht : 0 < t) (H : ℝ) :
    Measurable (fun p : ℝ × ℝ => spectralIntegrand H t p.1 p.2) := by
  have hk : Measurable fun p : ℝ × ℝ => kernel t p.1 p.2 := by
    have hm : Measurable fun z : (ℝ × ℝ) × ℝ => integrand t z.1.1 z.1.2 z.2 := by
      unfold integrand
      fun_prop
    simp only [kernel, intervalIntegral.integral_of_le ht.le]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 t))).measurable
  have hk' : Measurable fun p : ℝ × ℝ => kernel t (p.2 - p.1) p.2 :=
    hk.comp ((measurable_snd.sub measurable_fst).prodMk measurable_snd)
  unfold spectralIntegrand
  fun_prop

/-- Divergence in the *original* frequency coordinates, with the factor 1/2 from
symmetrization and the factor 1/(2π) from each spectral measure. This is the
deterministic Fourier energy used in the nonexistence implication. -/
theorem symmetricCoefficient_energy_eq_top {H t : ℝ} (ht : 0 < t) (hH : H ≤ -(1 / 4 : ℝ)) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (((symmetricCoefficient t p.1 p.2) ^ 2 * |p.1| ^ (1 - 2 * H) *
        |p.2| ^ (1 - 2 * H)) / (2 * Real.pi) ^ 2)
      ∂(volume.prod volume)) = ⊤ := by
  let S := Ioi (4 / t) ×ˢ Ioc (1 / (2 * t)) (1 / t)
  let w := fun z : ℝ × ℝ => ENNReal.ofReal (spectralIntegrand H t z.1 z.2)
  let F := S.indicator w
  let c : ℝ := 1 / (4 * (2 * Real.pi) ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioc
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_spectralIntegrand ht H)
  have hmass : (∫⁻ z, F z ∂(volume.prod volume)) = ⊤ := by
    calc
      _ = ∫⁻ z in S, w z ∂(volume.prod volume) := lintegral_indicator hs w
      _ = ∫⁻ b in Ioc (1 / (2 * t)) (1 / t), ∫⁻ a in Ioi (4 / t), w (a, b) := by
        dsimp only [S]
        rw [← Measure.prod_restrict, lintegral_prod_symm _ hw.aemeasurable]
      _ = _ := spectral_strip_eq_top ht hH
  have hmap := (measurePreserving_prod_add (volume : Measure ℝ) volume).lintegral_comp
    (hw.indicator hs)
  have hscaled : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal c * F (z.1, z.1 + z.2)
      ∂(volume.prod volume)) = ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal c * (∫⁻ z : ℝ × ℝ, S.indicator w (z.1, z.1 + z.2)
      ∂(volume.prod volume)) = ⊤
    rw [hmap, hmass, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))]
  apply top_unique
  rw [← hscaled]
  apply lintegral_mono
  intro p
  by_cases hp : (p.1, p.1 + p.2) ∈ S
  · have ha : 4 / t < p.1 := hp.1
    have hb0 : 1 / (2 * t) < p.1 + p.2 := hp.2.1
    have hb1 : p.1 + p.2 ≤ 1 / t := hp.2.2
    have hξ : 0 < p.1 := lt_trans (by positivity : 0 < 4 / t) ha
    have hsum : 0 < p.1 + p.2 := lt_trans (by positivity : 0 < 1 / (2 * t)) hb0
    have hη : p.2 < 0 := by
      have hsplit : 1 / t < 4 / t := div_lt_div_of_pos_right (by norm_num) ht
      linarith
    simp only [F, indicator_of_mem hp, w, ← ENNReal.ofReal_mul hc.le]
    apply le_of_eq
    congr 1
    unfold c spectralIntegrand symmetricCoefficient
    rw [orderedKernel_eq_kernel t hξ.ne' hsum.ne', orderedKernel_eq_kernel t hη.ne hsum.ne',
      add_sub_cancel_left]
    field_simp [Real.pi_ne_zero]
    ring
  · simp [F, indicator_of_notMem hp]

end WXZ.SecondChaos
