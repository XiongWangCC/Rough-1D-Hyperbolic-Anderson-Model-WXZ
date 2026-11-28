import WXZ.PhysicalOrderedKernel
import WXZ.OrderedSpectralKernel
import WXZ.SecondWaveTransform

/-! Positive angular Fourier transform of the ordered wave kernel in every
spatial coordinate. -/

noncomputable section

open MeasureTheory Set

namespace WXZ

/-- Joint Fourier character with the paper's positive angular convention. -/
def spatialPhase {n : ℕ} (ξ y : Fin n → ℝ) : ℂ :=
  Complex.exp (((∑ i, ξ i * y i : ℝ) : ℂ) * Complex.I)

/-- Unnormalised spatial Fourier integral on the n-fold product of Lebesgue measures. -/
def spatialFourier {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) : ℂ :=
  ∫ y, spatialPhase ξ y * (f y : ℂ)

private theorem spatialPhase_snoc {n : ℕ} (ξ : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (z : ℝ) :
    spatialPhase ξ (Fin.snoc y z) = angularPhase (ξ (Fin.last n)) z * spatialPhase (Fin.init ξ) y := by
  simp only [spatialPhase, angularPhase, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.init, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem spatialPhase_norm {n : ℕ} (ξ y : Fin n → ℝ) : ‖spatialPhase ξ y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem cumulativeFrequency_init {n : ℕ} (ξ : Fin (n+1) → ℝ) (j : Fin n) :
    cumulativeFrequency ξ j.castSucc = cumulativeFrequency (Fin.init ξ) j := by
  simp [cumulativeFrequency_apply, Fin.sum_univ_castSucc, Fin.init, not_le.mpr j.castSucc_lt_last]

private theorem cumulativeFrequency_last {n : ℕ} (ξ : Fin (n+1) → ℝ) :
    cumulativeFrequency ξ (Fin.last n) = ∑ i, ξ i := by
  simp [cumulativeFrequency_apply, Fin.le_last]

private theorem orderedSpectralKernel_succ {n : ℕ} (t : ℝ) (ξ : Fin (n+1) → ℝ) :
    orderedSpectralKernel (n+1) t ξ =
      orderedWave ((∑ i, ξ i) :: (List.ofFn (cumulativeFrequency (Fin.init ξ))).reverse) t := by
  rw [orderedSpectralKernel, List.ofFn_succ']
  simp only [List.concat_eq_append, List.reverse_concat, cumulativeFrequency_init, cumulativeFrequency_last]

/-- Splitting off the last spatial coordinate writes product Lebesgue measure as
one-dimensional Lebesgue measure times the remaining product. -/
private theorem integral_snoc {n : ℕ} (f : (Fin (n+1) → ℝ) → ℂ) (hf : Integrable f) :
    ∫ y, f y = ∫ z : ℝ, ∫ y : Fin n → ℝ, f (Fin.snoc y z) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  rw [← mp.integral_comp' f, Measure.volume_eq_prod, integral_prod]
  · congr 1
    funext z
    congr 1
    funext y
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
  · exact mp.integrable_comp_of_integrable hf

/-- Interchange the spatial Fourier integral and a time integral using the
absolute integrability of the unmodulated kernel. -/
private theorem spatialFourier_integral {n : ℕ} {μ : Measure ℝ} [SFinite μ]
    (K : ℝ → (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ)
    (hK : Integrable (Function.uncurry K) (μ.prod volume)) :
    spatialFourier (fun y => ∫ s, K s y ∂μ) ξ = ∫ s, spatialFourier (K s) ξ ∂μ := by
  let F := fun (s : ℝ) (y : Fin n → ℝ) => spatialPhase ξ y * (K s y : ℂ)
  have hmeas : Measurable (fun p : ℝ × (Fin n → ℝ) => spatialPhase ξ p.2) := by
    unfold spatialPhase
    fun_prop
  have hF : Integrable (Function.uncurry F) (μ.prod volume) :=
    (hK.ofReal (𝕜 := ℂ)).bdd_mul hmeas.aestronglyMeasurable
      (.of_forall fun p => (spatialPhase_norm ξ p.2).le)
  calc
    _ = ∫ y, ∫ s, F s y ∂μ := by
      unfold spatialFourier
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_complex_ofReal, ← integral_const_mul]
    _ = _ := (integral_integral_swap hF).symm

/-- One wave factor adds the last raw frequency to all the previous ones in
the outermost multiplier. -/
private theorem spatialFourier_wave_step {n : ℕ} (ξ : Fin (n+1) → ℝ)
    (K : ℝ → (Fin n → ℝ) → ℝ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) (A : ℂ)
    (hK : ∀ z, spatialFourier (K z) (Fin.init ξ) = angularPhase (∑ i, Fin.init ξ i) z * A)
    (hint : Integrable (fun y : Fin (n+1) → ℝ =>
      waveKernel r (x-y (Fin.last n)) * K (y (Fin.last n)) (Fin.init y))) :
    spatialFourier (fun y : Fin (n+1) → ℝ =>
      waveKernel r (x-y (Fin.last n)) * K (y (Fin.last n)) (Fin.init y)) ξ =
      angularPhase (∑ i, ξ i) x * (A * ((r * Real.sinc (r * ∑ i, ξ i) : ℝ) : ℂ)) := by
  let F := fun y : Fin (n+1) → ℝ =>
    spatialPhase ξ y * ((waveKernel r (x-y (Fin.last n)) * K (y (Fin.last n)) (Fin.init y) : ℝ) : ℂ)
  have hmeas : Measurable (fun y => spatialPhase ξ y) := by
    unfold spatialPhase
    fun_prop
  have hF : Integrable F :=
    (hint.ofReal (𝕜 := ℂ)).bdd_mul hmeas.aestronglyMeasurable
      (.of_forall fun y => (spatialPhase_norm ξ y).le)
  have inner (z : ℝ) : (∫ y, F (Fin.snoc y z)) =
      (angularPhase (∑ i, ξ i) z * (waveKernel r (x-z) : ℂ)) * A := by
    have point (y : Fin n → ℝ) : F (Fin.snoc y z) =
        (angularPhase (ξ (Fin.last n)) z * (waveKernel r (x-z) : ℂ)) *
        (spatialPhase (Fin.init ξ) y * (K z y : ℂ)) := by
      simp only [F, spatialPhase_snoc, Fin.snoc_last, Fin.init_snoc, Complex.ofReal_mul]
      ring
    simp_rw [point]
    rw [integral_const_mul]
    change (_ * _) * spatialFourier (K z) (Fin.init ξ) = _
    rw [hK z]
    have hs : angularPhase (ξ (Fin.last n)) z * angularPhase (∑ i, Fin.init ξ i) z =
        angularPhase (∑ i, ξ i) z := by
      rw [Fin.sum_univ_castSucc ξ]
      unfold angularPhase
      rw [← Complex.exp_add]
      congr 1
      simp only [Fin.init]
      push_cast
      ring
    rw [← hs]
    ring
  change (∫ y, F y) = _
  rw [integral_snoc F hF]
  simp_rw [inner]
  rw [integral_mul_const, shifted_wave_transform hr]
  ring

/-- Equation `four_ker` at arbitrary order and observation point. Each wave
duration carries the cumulative frequency up to that spatial variable. -/
theorem spatialFourier_physicalOrderedKernel (n : ℕ) (t x : ℝ) (ξ : Fin n → ℝ) :
    spatialFourier (physicalOrderedKernel n t x) ξ =
      angularPhase (∑ i, ξ i) x * orderedSpectralKernel n t ξ := by
  induction n generalizing t x with
  | zero =>
    simp [spatialFourier, spatialPhase, physicalOrderedKernel, angularPhase,
      orderedSpectralKernel, orderedWave, measureReal_def, volume_pi]
  | succ n ih =>
    rw [orderedSpectralKernel_succ, orderedWave, posConvolution]
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), intervalIntegral.integral_of_le ht.le]
      let K := fun (s : ℝ) (y : Fin (n+1) → ℝ) =>
        waveKernel (t-s) (x-y (Fin.last n)) * physicalOrderedKernel n s (y (Fin.last n)) (Fin.init y)
      have hK : Integrable (Function.uncurry K) ((volume.restrict (Ioc 0 t)).prod volume) :=
        physicalOrderedKernel_step_integrable n ht.le x
      change spatialFourier (fun y => ∫ s in Ioc 0 t, K s y) ξ = _
      rw [spatialFourier_integral K ξ hK, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hK.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs hst
      exact spatialFourier_wave_step ξ (physicalOrderedKernel n s) (sub_nonneg.mpr hst.2) x
        (orderedSpectralKernel n s (Fin.init ξ)) (fun z => ih s z _) hs
    · simp [spatialFourier, physicalOrderedKernel, Ioc_eq_empty_of_le (not_lt.mp ht),
        indicator_of_notMem (show t ∉ Ioi 0 from ht)]

end WXZ
