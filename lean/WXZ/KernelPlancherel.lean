import WXZ.Plancherel
import WXZ.OrderedKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Pointwise-in-frequency Plancherel identity in the proof of Lemma 4.1. -/

noncomputable section

open MeasureTheory Complex Set

namespace WXZ

private def dampedSignal (freqs : List ℝ) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator (fun t : ℝ => exp (-(t : ℂ)) * orderedWave freqs t)

private theorem dampedSignal_integrable (freqs : List ℝ) : Integrable (dampedSignal freqs) := by
  apply (integrable_indicator_iff measurableSet_Ioi).2
  simpa using orderedWave_damped_integrableOn (z := 1) (by simp) freqs

private theorem dampedSignal_memLp (freqs : List ℝ) : MemLp (dampedSignal freqs) 2 := by
  have hmeas := (dampedSignal_integrable freqs).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  let d := 2 * freqs.length
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t^(2*d)) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := ((2*d : ℕ) : ℝ) + 1) (by positivity)
  apply ((integrable_indicator_iff measurableSet_Ioi).2 hG).mono' (hmeas.norm.pow _)
  filter_upwards with t
  change ‖‖dampedSignal freqs t‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases ht : 0 < t
  · simp only [dampedSignal, indicator_of_mem (show t ∈ Ioi 0 from ht),
      norm_mul, norm_exp, neg_re, ofReal_re, mul_pow]
    have he : Real.exp (-t)^2 ≤ Real.exp (-t) := by
      rw [sq]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    have hg := pow_le_pow_left₀ (norm_nonneg _) (orderedWave_norm_le freqs ht.le) 2
    rw [mul_comm 2 d, pow_mul]
    exact mul_le_mul he hg (sq_nonneg _) (Real.exp_pos _).le
  · simp [dampedSignal, indicator_of_notMem (show t ∉ Ioi 0 from ht)]

private theorem dampedSignal_fourier (freqs : List ℝ) (ω : ℝ) :
    fourierPositive (dampedSignal freqs) ω =
      (1/(1-I*ω)) * (freqs.map (fun ξ => 1/((1-I*ω)^2 + (ξ:ℂ)^2))).prod := by
  have hz : 0 < (1-I*(ω:ℂ)).re := by simp
  rw [← orderedWave_laplace hz freqs]
  unfold fourierPositive
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0:ℝ)
  · simp only [dampedSignal, indicator_of_mem ht, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  · simp [dampedSignal, indicator_of_notMem ht]

private theorem dampedSignal_norm_sq {t : ℝ} (ht : 0 < t) (freqs : List ℝ) :
    ‖dampedSignal freqs t‖ ^ 2 = Real.exp (-(2*t)) * ‖orderedWave freqs t‖ ^ 2 := by
  simp only [dampedSignal, indicator_of_mem (show t ∈ Ioi 0 from ht), norm_mul, norm_exp,
    neg_re, ofReal_re, mul_pow, sq (Real.exp (-t)), ← Real.exp_add]
  rw [show -(2*t) = -t + -t by ring]

/-- The damped time energy at each frequency list is a finite Bochner integral. -/
theorem orderedWave_damped_sq_integrableOn (freqs : List ℝ) :
    IntegrableOn (fun t => Real.exp (-(2*t)) * ‖orderedWave freqs t‖ ^ 2) (Ioi 0) := by
  have h := dampedSignal_memLp freqs
  apply ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).integrableOn.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact dampedSignal_norm_sq ht freqs

/-- The time Fourier integral equals the squared norm of the explicit
Laplace resolvent with the paper's angular normalization. -/
theorem orderedWave_plancherel (freqs : List ℝ) :
    (∫ t in Ioi (0:ℝ), Real.exp (-(2*t)) * ‖orderedWave freqs t‖^2) =
    (2*Real.pi)⁻¹ * ∫ ω : ℝ, ‖(1/(1-I*ω)) *
      (freqs.map (fun ξ => 1/((1-I*ω)^2 + (ξ:ℂ)^2))).prod‖^2 := by
  have h := fourierPositive_plancherel (dampedSignal_integrable freqs) (dampedSignal_memLp freqs)
  simp_rw [dampedSignal_fourier] at h
  rw [← h, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), dampedSignal_norm_sq ht]
  · simp [dampedSignal, indicator_of_notMem ht]
end WXZ
