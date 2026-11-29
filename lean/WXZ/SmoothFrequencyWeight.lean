import WXZ.SmoothSpectrum

/-! Convolution of the temporal Cauchy weight with an integrably singular
one-dimensional Riesz spectral density. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace WXZ.BrownianModel
theorem integrable_frequency_envelope {a : ℝ} (ha : a < 1) :
    Integrable (fun ω : ℝ => (1+|ω|)^a / (1+ω^2)) := by
  have h : Integrable (fun ω : ℝ => (1+‖ω‖)^(-(2-a))) :=
    integrable_one_add_norm (by simp; linarith : (Module.finrank ℝ ℝ : ℝ) < 2-a)
  refine (h.const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω => ?_)
  have hpos : 0 < 1+|ω| := by positivity
  have hb : (1+|ω|)^2 ≤ 2*(1+ω^2) := by nlinarith [sq_nonneg (|ω|-1),sq_abs ω]
  change ‖(1+|ω|)^a / (1+ω^2)‖ ≤ 2*(1+|ω|)^(-(2-a))
  rw [Real.norm_of_nonneg (by positivity),show -(2-a) = a-2 by ring,Real.rpow_sub hpos,
    Real.rpow_two]
  apply (div_le_iff₀ (by positivity)).2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hpos.le a)]

/-- A temporal translation costs a fixed factor after integration, uniformly
in the distinguished spatial frequency. The exceptional point has zero
Lebesgue mass in every coordinate. -/
theorem cauchy_riesz_weight {b : ℝ} (hb : 0≤b) (hu : b<1) :
    ∃ C : ℝ, 0<C ∧ ∀ {x : ℝ}, x ≠ 0 →
      (∫⁻ ω : ℝ, ENNReal.ofReal (|x-ω|^(-b)/(1+ω^2))) ≤ ENNReal.ofReal (C*|x|^(-b)) := by
  let w (x : ℝ) := |x|^(-b)
  let low := (Icc (-1:ℝ) 1).indicator w
  let k (ω : ℝ) := (1+|ω|)^b / (1+ω^2)
  have hk : Integrable k := integrable_frequency_envelope hu
  have hi : Integrable low := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    have h := (spectralDensity_integrableOn_Icc (H := (b+1)/2) (by linarith) (-1) 1).mul_const (2*π)
    have he (z : ℝ) : spectralDensity ((b+1)/2) z * (2*π) = w z := by
      dsimp [w,spectralDensity]
      rw [show 1-2*((b+1)/2) = -b by ring]
      field_simp [Real.pi_ne_zero]
    simpa only [he,IntegrableOn] using h
  have hw (z) : 0 ≤ w z := rpow_nonneg (abs_nonneg _) _
  have hl (z) : 0 ≤ low z := indicator_nonneg (fun z _ => hw z) _
  let C := 1+(∫ ω, k ω)+2*(∫ z,low z)
  have hC : 0<C := by
    have := integral_nonneg (μ := volume) (f := k) (fun z => by dsimp [k]; positivity)
    have := integral_nonneg (μ := volume) (f := low) hl
    dsimp [C]; linarith
  refine ⟨C,hC,fun {x} hx => ?_⟩
  let F (ω : ℝ) := w (x-ω)/(1+ω^2)
  have hpos : 0 < |x| := abs_pos.mpr hx
  have hxp : 0 < |x|^b := rpow_pos_of_pos hpos _
  have hm : Measurable F := by dsimp [F,w]; fun_prop
  have hF (ω) : 0 ≤ F ω := div_nonneg (hw _) (by positivity)
  have point (ω : ℝ) : |x|^b * F ω ≤ k ω + 2*low (x-ω) := by
    have ht : |x| ≤ |x-ω|+|ω| := by simpa using abs_add_le (x-ω) ω
    have hden : 0<1+ω^2 := by positivity
    have hω : 1 ≤ 1+|ω| := by linarith [abs_nonneg ω]
    have hk₀ : 0 ≤ k ω := by dsimp [k]; positivity
    by_cases h : |x-ω| ≤ 1
    · have hmem : x-ω ∈ Icc (-1:ℝ) 1 := abs_le.mp h
      have hxw : |x|^b ≤ 2*(1+ω^2) := calc
        _ ≤ (1+|ω|)^b := rpow_le_rpow hpos.le (by linarith) hb
        _ ≤ (1+|ω|)^((1:ℝ)) := rpow_le_rpow_of_exponent_le hω hu.le
        _ ≤ _ := by rw [rpow_one]; nlinarith [sq_nonneg (|ω|-1),sq_abs ω]
      have h' := mul_le_mul_of_nonneg_right hxw (hw (x-ω))
      rw [show low (x-ω) = w (x-ω) from indicator_of_mem hmem _]
      apply (show |x|^b*F ω ≤ 2*w (x-ω) from ?_).trans (le_add_of_nonneg_left hk₀)
      dsimp only [F]; rw [←mul_div_assoc,div_le_iff₀ hden]; nlinarith only [h']
    · have hz : 0 < |x-ω| := by linarith
      have hv : |x| ≤ (1+|ω|)*|x-ω| := by nlinarith [mul_nonneg (abs_nonneg ω) (sub_nonneg.mpr (le_of_not_ge h))]
      have h' := rpow_le_rpow hpos.le hv hb
      rw [mul_rpow (by positivity) hz.le] at h'
      apply (show |x|^b*F ω ≤ k ω from ?_).trans (le_add_of_nonneg_right (by positivity [hl (x-ω)]))
      dsimp only [F,k,w]; rw [rpow_neg hz.le,←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hden.le
      rwa [← div_eq_mul_inv,div_le_iff₀ (rpow_pos_of_pos hz _)]
  have hlow := hi.comp_sub_left x
  have hbound := hk.add (hlow.const_mul 2)
  have hI : Integrable (fun ω => |x|^b * F ω) := hbound.mono_nonneg
    (hm.const_mul _).aestronglyMeasurable (.of_forall fun ω => mul_nonneg hxp.le (hF ω)) (.of_forall point)
  have hIf : Integrable F := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hxp.ne') F).mp hI
  have h := integral_mono hI hbound point
  change (∫ ω, |x|^b * F ω) ≤ ∫ ω, k ω + 2*low (x-ω) at h
  rw [integral_const_mul,integral_add hk (hlow.const_mul _),integral_const_mul,integral_sub_left_eq_self] at h
  change (∫⁻ ω, ENNReal.ofReal (F ω)) ≤ _
  rw [←ofReal_integral_eq_lintegral_ofReal hIf (.of_forall hF)]
  apply ENNReal.ofReal_le_ofReal
  rw [rpow_neg hpos.le,←div_eq_mul_inv,le_div_iff₀ hxp,mul_comm]
  dsimp [C]; linarith

/-- Translate one coordinate of an arbitrary nonnegative spatial integrand,
then integrate the temporal Cauchy weight. Tonelli transfers the scalar
inequality to every tensor order with the same constant. -/
theorem cauchy_riesz_coordinate {b C : ℝ} (hC : 0<C)
    (hc : ∀ {x : ℝ}, x ≠ 0 → (∫⁻ ω : ℝ, ENNReal.ofReal (|x-ω|^(-b)/(1+ω^2))) ≤
      ENNReal.ofReal (C*|x|^(-b))) {n : ℕ} (j : Fin n)
    (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω : ℝ, ∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (|ξ j|^(-b)/(1+ω^2)) *
      g (ξ+Pi.single j ω)) ≤ ENNReal.ofReal C * ∫⁻ ξ, ENNReal.ofReal (|ξ j|^(-b))*g ξ := by
  let Q (ω : ℝ) (ξ : Fin n → ℝ) := ENNReal.ofReal (|ξ j-ω|^(-b)/(1+ω^2))*g ξ
  have shift (ω : ℝ) : (∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (|ξ j|^(-b)/(1+ω^2))*g (ξ+Pi.single j ω)) =
      ∫⁻ ξ, Q ω ξ := by
    rw [← lintegral_add_right_eq_self (Q ω) (Pi.single j ω)]
    simp [Q]
  simp_rw [shift]
  have hQ : Measurable (Function.uncurry Q) := by
    apply Measurable.mul _ (hg.comp measurable_snd)
    fun_prop
  rw [lintegral_lintegral_swap hQ.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hne : ∀ᵐ ξ : Fin n → ℝ ∂volume, ξ j ≠ 0 := by
    rw [volume_pi]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) j).ae (volume.ae_ne (0:ℝ))
  filter_upwards [hne] with ξ hx
  change (∫⁻ ω : ℝ, ENNReal.ofReal (|ξ j-ω|^(-b)/(1+ω^2))*g ξ) ≤ _
  rw [lintegral_mul_const (g ξ) (show Measurable (fun ω : ℝ => ENNReal.ofReal (|ξ j-ω|^(-b)/(1+ω^2))) by fun_prop)]
  rw [←mul_assoc,← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_left (hc hx) _

end WXZ.BrownianModel
