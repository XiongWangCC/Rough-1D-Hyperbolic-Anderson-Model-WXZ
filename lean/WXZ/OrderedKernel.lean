import WXZ.WaveLaplace
import Mathlib.Analysis.Convolution

/-! Ordered Fourier kernels at x=0. The list contains cumulative spatial
frequencies in reverse time order. Unfolding one positive-time convolution
adds one outer integration in the time simplex of (four_ker). -/

noncomputable section

open MeasureTheory Complex Set

namespace WXZ

/-- Add the wave multiplier at the next time gap. The empty kernel is the
constant initial displacement. -/
def orderedWave : List ℝ → ℝ → ℂ
  | [] => fun _ => 1
  | ξ :: tail => posConvolution (orderedWave tail)
      (fun r => ((r * Real.sinc (r * ξ) : ℝ) : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)

private def dampedOrdered (z : ℂ) : List ℝ → ℝ → ℂ
  | [] => fun t => exp (-z * t)
  | ξ :: tail => posConvolution (dampedOrdered z tail)
      (dampedWaveMultiplier z ξ) (ContinuousLinearMap.mul ℝ ℂ)

private theorem dampedOrdered_eq (z : ℂ) (freqs : List ℝ) (t : ℝ) :
    dampedOrdered z freqs t = exp (-z * t) * orderedWave freqs t := by
  induction freqs generalizing t with
  | nil => simp [dampedOrdered, orderedWave]
  | cons ξ tail ih =>
    simp only [dampedOrdered, orderedWave, posConvolution]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht, ContinuousLinearMap.mul_apply']
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      rw [ih, dampedWaveMultiplier]
      have he : exp (-z * (s : ℂ)) * exp (-z * ((t - s : ℝ) : ℂ)) = exp (-z * t) := by
        rw [← exp_add]
        congr 1
        push_cast
        ring
      rw [← he]
      ring
    · simp [indicator_of_notMem ht]

private theorem dampedOrdered_integrableOn {z : ℂ} (hz : 0 < z.re) (freqs : List ℝ) :
    IntegrableOn (dampedOrdered z freqs) (Ioi 0) := by
  induction freqs with
  | nil => exact integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  | cons ξ tail ih =>
    exact (integrable_posConvolution ih (dampedWaveMultiplier_integrableOn z hz ξ)
      (ContinuousLinearMap.mul ℝ ℂ)).integrableOn

/-- Absolute integrability of the ordered kernel in the Laplace half-plane. -/
theorem orderedWave_damped_integrableOn {z : ℂ} (hz : 0 < z.re) (freqs : List ℝ) :
    IntegrableOn (fun t : ℝ => exp (-z * t) * orderedWave freqs t) (Ioi 0) := by
  simpa only [← dampedOrdered_eq] using dampedOrdered_integrableOn hz freqs

/-- Each time integration contributes two powers to a polynomial majorant,
one from the interval length and one from the wave multiplier. -/
theorem orderedWave_norm_le (freqs : List ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖orderedWave freqs t‖ ≤ t^(2*freqs.length) := by
  induction freqs generalizing t with
  | nil => simp [orderedWave]
  | cons ξ tail ih =>
    rw [orderedWave, posConvolution]
    by_cases hpos : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from hpos)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := t^(2*tail.length) * t) ?_).trans ?_
      · intro s hs
        rw [uIoc_of_le ht] at hs
        simp only [ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        apply mul_le_mul _ _ (mul_nonneg (sub_nonneg.mpr hs.2) (abs_nonneg _)) (by positivity)
        · exact (ih hs.1.le).trans (pow_le_pow_left₀ hs.1.le hs.2 _)
        · exact (mul_le_of_le_one_right (sub_nonneg.mpr hs.2) (Real.abs_sinc_le_one _)).trans
            (sub_le_self _ hs.1.le)
      · simp only [sub_zero, abs_of_nonneg ht, List.length_cons, Nat.mul_succ, pow_add]
        apply le_of_eq
        ring
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from hpos), norm_zero]
      exact pow_nonneg ht _

/-- The extra 1/z is the Laplace transform of the empty initial time gap.
No positivity or estimate on the oscillating factors is required. -/
theorem orderedWave_laplace {z : ℂ} (hz : 0 < z.re) (freqs : List ℝ) :
    (∫ t : ℝ in Ioi 0, exp (-z * t) * orderedWave freqs t) =
      (1 / z) * (freqs.map (fun ξ => 1 / (z ^ 2 + (ξ : ℂ) ^ 2))).prod := by
  simp_rw [← dampedOrdered_eq]
  induction freqs with
  | nil =>
    simp only [dampedOrdered]
    rw [integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz)]
    simp
  | cons ξ tail ih =>
    have h := integral_posConvolution (dampedOrdered_integrableOn hz tail)
      (dampedWaveMultiplier_integrableOn z hz ξ) (ContinuousLinearMap.mul ℝ ℂ)
    change (∫ t in Ioi 0, (posConvolution _ _ _ _) t) = _
    rw [posConvolution, setIntegral_indicator measurableSet_Ioi]
    simpa [ih, wave_laplace z hz, ContinuousLinearMap.mul_apply', mul_assoc,
      mul_comm, mul_left_comm] using h

/-- Dilation in the time simplex of (four_ker), including zero time.
Every additional wave factor contributes one power from the multiplier
and one from the change of time variable. -/
theorem orderedWave_dilate (freqs : List ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    orderedWave freqs (c*t) =
      (c : ℂ)^(2*freqs.length) * orderedWave (freqs.map (fun ξ => c*ξ)) t := by
  induction freqs generalizing t with
  | nil => simp [orderedWave]
  | cons ξ tail ih =>
    simp only [List.map_cons, List.length_cons, orderedWave, posConvolution]
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show c * t ∈ Ioi (0 : ℝ) from mul_pos hc ht),
        indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
      simp only [ContinuousLinearMap.mul_apply']
      let f := fun s : ℝ => orderedWave tail s *
        (((c*t-s) * Real.sinc ((c*t-s)*ξ) : ℝ) : ℂ)
      have changeTime := intervalIntegral.smul_integral_comp_mul_left
        (a := (0:ℝ)) (b := t) f c
      rw [mul_zero] at changeTime
      change (∫ s in 0..c*t, f s) = _
      rw [← changeTime, Complex.real_smul]
      have hpoint (s : ℝ) : f (c*s) = (c:ℂ)^(2*tail.length) * c *
          (orderedWave (tail.map (fun x => c*x)) s *
          (((t-s)*Real.sinc ((t-s)*(c*ξ)) : ℝ) : ℂ)) := by
        dsimp [f]
        rw [ih, ← mul_sub, show c*(t-s)*ξ = (t-s)*(c*ξ) by ring]
        push_cast
        ring
      simp_rw [hpoint, intervalIntegral.integral_const_mul]
      rw [Nat.mul_succ, pow_add]
      ring
    · have hct : c*t ∉ Ioi (0:ℝ) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt ht))
      simp [indicator_of_notMem hct, indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]

end WXZ
