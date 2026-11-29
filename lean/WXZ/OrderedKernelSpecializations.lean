import WXZ.PhysicalOrderedFourier

/-! Boundary values and the identification with the order-two kernel used for nonexistence. -/
noncomputable section
open MeasureTheory Set
namespace WXZ

theorem orderedSpectralKernel_zero_frequency (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    orderedSpectralKernel n t 0 = ((t^(2*n) / (2*n).factorial : ℝ) : ℂ) := by
  have h := spatialFourier_physicalOrderedKernel n t 0 0
  simpa [spatialFourier, spatialPhase, angularPhase, integral_complex_ofReal,
    physicalOrderedKernel_mass n ht] using h.symm

private theorem orderedWave_one_eq (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    orderedWave [a] s = ((∫ r in 0..s, r * Real.sinc (r*a) : ℝ) : ℂ) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [orderedWave, posConvolution]
  rw [orderedWave, posConvolution, indicator_of_mem (show s ∈ Ioi 0 from hs)]
  simp only [orderedWave, ContinuousLinearMap.mul_apply', one_mul]
  rw [intervalIntegral.integral_ofReal]
  exact congrArg Complex.ofReal (by simpa using
    (intervalIntegral.integral_comp_sub_left (fun r : ℝ => r * Real.sinc (r*a)) (a := 0) (b := s) s))

theorem orderedSpectralKernel_two {t : ℝ} (ht : 0 ≤ t) (ξ : Fin 2 → ℝ) :
    orderedSpectralKernel 2 t ξ = (SecondChaos.orderedKernel t (ξ 0) (ξ 0 + ξ 1) : ℂ) := by
  have hlist : (List.ofFn (cumulativeFrequency ξ)).reverse = [ξ 0 + ξ 1, ξ 0] := by
    simp [List.ofFn_succ, cumulativeFrequency_apply, Fin.sum_univ_two]
  rw [orderedSpectralKernel, hlist, SecondChaos.orderedKernel, orderedWave, posConvolution]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [indicator_of_mem (show t ∈ Ioi 0 from ht), ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.le] at hs
  dsimp only
  rw [orderedWave_one_eq _ hs.1]
  simp [mul_comm]

end WXZ
