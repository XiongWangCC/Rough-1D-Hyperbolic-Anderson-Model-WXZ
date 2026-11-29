import WXZ.OrderedSpectralKernel
import WXZ.RandomField

/-! Positive frequency dilation for the WXZ product spectral measure and its kernel energy. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ

theorem spectralDensity_mul_pos (H : ℝ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    spectralDensity H (c*ξ) = c ^ (1-2*H) * spectralDensity H ξ := by
  rw [spectralDensity, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _), spectralDensity]
  ring

/-- Dilation uses measurability of the spectral weight, including its locally singular range. -/
theorem spectralMeasure_map_mul_pos {H c : ℝ} (hc : 0 < c) :
    (spectralMeasure H).map (fun x => c*x) = ENNReal.ofReal (c ^ (2*H-2)) • spectralMeasure H := by
  have hm : MeasurePreserving (fun x : ℝ => c*x) volume (ENNReal.ofReal c⁻¹ • volume) :=
    ⟨measurable_const.mul measurable_id, by simpa [abs_of_pos (inv_pos.mpr hc)] using Real.map_volume_mul_left hc.ne'⟩
  let w := fun y => ENNReal.ofReal (spectralDensity H (c⁻¹*y))
  have hw : Measurable w := by unfold w spectralDensity; fun_prop
  ext s hs
  rw [Measure.map_apply hm.measurable hs, Measure.smul_apply, spectralMeasure,
    withDensity_apply _ (hm.measurable hs), withDensity_apply _ hs]
  have he := hm.setLIntegral_comp_preimage hs hw
  simp only [w, inv_mul_cancel_left₀ hc.ne', Measure.restrict_smul, lintegral_smul_measure] at he
  rw [he]
  simp_rw [spectralDensity_mul_pos H (inv_pos.mpr hc), ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ ^ (1-2*H))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le, ← Real.rpow_neg_one, ← Real.rpow_add hc]
  rw [show -1 + -(1 - 2 * H) = 2 * H - 2 by ring]

theorem spectralMeasure_map_dilate {H c : ℝ} (hH : H < 1/2) (hc : 0 < c) :
    (spectralMeasure H).map (fun x => c*x) = ENNReal.ofReal (c ^ (2*H-2)) • spectralMeasure H :=
  spectralMeasure_map_mul_pos hc

theorem spectralMeasure_pi_map_mul_pos {H c : ℝ} (hc : 0 < c) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => spectralMeasure H)).map (fun ξ i => c * ξ i) =
    ENNReal.ofReal (c ^ (2*H-2)) ^ n • Measure.pi (fun _ : Fin n => spectralMeasure H) := by
  have : SigmaFinite (ENNReal.ofReal (c ^ (2*H-2)) • spectralMeasure H) :=
    inferInstanceAs (SigmaFinite (Real.toNNReal (c ^ (2*H-2)) • spectralMeasure H))
  have : SigmaFinite ((spectralMeasure H).map (fun x => c*x)) := by
    rw [spectralMeasure_map_mul_pos hc]
    infer_instance
  rw [Measure.pi_map_pi (f := fun _ : Fin n => fun x : ℝ => c*x) (fun i => (measurable_const.mul measurable_id).aemeasurable)]
  simp_rw [spectralMeasure_map_mul_pos hc]
  apply Measure.pi_eq
  intro s hs
  simp [Measure.smul_apply, Measure.pi_pi, Finset.prod_mul_distrib, smul_eq_mul]

theorem spectralMeasure_pi_map_dilate {H c : ℝ} (hH : H < 1/2) (hc : 0 < c) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => spectralMeasure H)).map (fun ξ i => c * ξ i) =
    ENNReal.ofReal (c ^ (2*H-2)) ^ n • Measure.pi (fun _ : Fin n => spectralMeasure H) :=
  spectralMeasure_pi_map_mul_pos hc n

theorem orderedSpectralKernel_dilate {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) (ξ : Fin n → ℝ) :
    orderedSpectralKernel n (c*t) ξ = (c : ℂ)^(2*n) * orderedSpectralKernel n t (c • ξ) := by
  simp only [orderedSpectralKernel, orderedWave_dilate _ hc, List.length_reverse, List.length_ofFn,
    List.map_reverse, List.map_ofFn, map_smul]
  rfl

/-- Squared Fourier energy on the product spectral measure. The statement is valid
even if this integral is infinite. -/
def spectralSquareEnergy (H : ℝ) {n : ℕ} (K : (Fin n → ℝ) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (‖K ξ‖^2) ∂Measure.pi (fun _ : Fin n => spectralMeasure H)

theorem spectralSquareEnergy_dilate_pos {H c : ℝ} (hc : 0 < c) {n : ℕ}
    (K : (Fin n → ℝ) → ℂ) :
    spectralSquareEnergy H (fun ξ => (c : ℂ)^(2*n) * K (c • ξ)) =
      ENNReal.ofReal (c^((2*H+2)*n)) * spectralSquareEnergy H K := by
  let μ := Measure.pi (fun _ : Fin n => spectralMeasure H)
  let f := fun ξ => ENNReal.ofReal (‖K ξ‖^2)
  have emb : MeasurableEmbedding (fun ξ : Fin n → ℝ => c • ξ) := measurableEmbedding_const_smul₀ hc.ne'
  have hm := spectralMeasure_pi_map_mul_pos (H := H) hc n
  change μ.map (fun ξ => c • ξ) = _ at hm
  have changeVars := emb.lintegral_map (μ := μ) f
  rw [hm, lintegral_smul_measure] at changeVars
  have hpow : (c ^ (2*n))^2 * (c ^ (2*H-2))^n = c^((2*H+2)*n) := by
    rw [← pow_mul, ← Real.rpow_natCast c, ← Real.rpow_mul_natCast hc.le, ← Real.rpow_add hc]
    congr 1
    push_cast
    ring
  unfold spectralSquareEnergy
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal ((c^(2*n))^2) * (∫⁻ ξ, f (c • ξ) ∂μ) = _
  rw [← changeVars, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_pow (Real.rpow_nonneg hc.le _),
    ← ENNReal.ofReal_mul (sq_nonneg _), hpow]

theorem spectralSquareEnergy_dilate {H c : ℝ} (hH : H < 1/2) (hc : 0 < c) {n : ℕ}
    (K : (Fin n → ℝ) → ℂ) :
    spectralSquareEnergy H (fun ξ => (c : ℂ)^(2*n) * K (c • ξ)) =
      ENNReal.ofReal (c^((2*H+2)*n)) * spectralSquareEnergy H K :=
  spectralSquareEnergy_dilate_pos hc K

theorem orderedSpectralEnergy_dilate_pos {H c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    orderedSpectralEnergy H n (c*t) =
      ENNReal.ofReal (c ^ ((2*H+2)*n)) * orderedSpectralEnergy H n t := by
  change spectralSquareEnergy H (orderedSpectralKernel n (c*t)) = _
  simp_rw [show orderedSpectralKernel n (c*t) = _ from funext (orderedSpectralKernel_dilate hc n t)]
  exact spectralSquareEnergy_dilate_pos hc _

theorem orderedSpectralEnergy_dilate {H c : ℝ} (hH : H < 1/2) (hc : 0 < c) (n : ℕ) (t : ℝ) :
    orderedSpectralEnergy H n (c*t) =
      ENNReal.ofReal (c ^ ((2*H+2)*n)) * orderedSpectralEnergy H n t :=
  orderedSpectralEnergy_dilate_pos hc n t

end WXZ
