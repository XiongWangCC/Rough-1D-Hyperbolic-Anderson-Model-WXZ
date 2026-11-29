import WXZ.OrderedPlancherel
import WXZ.OrderedTimeMass
import WXZ.ResolventTimeBound

/-! Product spectral measure, the cumulative-frequency substitution, and the damped
squared norm of the ordered frequency-space wave kernel. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WXZ

private theorem measurable_density {H : ℝ} (hH : H < 1 / 2) :
    Measurable (fun x : ℝ => ENNReal.ofReal (spectralDensity H x)) :=
  (ENNReal.continuous_ofReal.comp (continuous_spectralDensity hH)).measurable

private theorem measurable_coordinate_prod {n : ℕ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : Fin n → ℝ => ∏ j, f (x j)) :=
  Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)

private theorem lintegral_coordinate_prod {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : Fin n → ℝ, (∏ i, f (x i)) ∂Measure.pi μ = ∏ i, ∫⁻ x, f x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : ℝ × (Fin n → ℝ), f x.1 * ∏ i, f (x.2 i)
          ∂(μ 0).prod (Measure.pi fun i => μ i.succ) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurableEmbedding]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = _ := by
        rw [lintegral_prod_mul hf.aemeasurable (measurable_coordinate_prod hf).aemeasurable,
          ih, Fin.prod_univ_succ]

/-- The product of n spectral measures has the product spectral density. -/
theorem pi_spectralMeasure_eq_withDensity {H cap : ℝ} (hH : H < cap) (n : ℕ) :
    Measure.pi (fun _ : Fin n => spectralMeasure H) =
      volume.withDensity (fun ξ : Fin n → ℝ => ∏ j, ENNReal.ofReal (spectralDensity H (ξ j))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  simp only [spectralMeasure, withDensity_apply']
  exact lintegral_coordinate_prod _ (fun x => ENNReal.ofReal (spectralDensity H x)) (by unfold spectralDensity; fun_prop)

private theorem measurable_kernelWeight {n : ℕ} (a : ℝ) :
    Measurable (fun η : Fin n → ℝ => kernelWeight a η) := by
  unfold kernelWeight
  apply Finset.measurable_prod
  intro j _
  by_cases hj : j.val = 0 <;> simp [previousFrequency, hj] <;> fun_prop

private theorem spectralDensity_prod {n : ℕ} (H : ℝ) (ξ : Fin n → ℝ) :
    (∏ j, ENNReal.ofReal (spectralDensity H (ξ j))) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) ^ n *
        ENNReal.ofReal (kernelWeight (1 - 2 * H) (cumulativeFrequency ξ)) := by
  simp only [kernelWeight, difference_cumulativeFrequency, spectralDensity, div_eq_inv_mul,
    ENNReal.ofReal_mul (show 0 ≤ (2 * Real.pi)⁻¹ by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]

/-- The lower triangular cumulative-frequency map transfers the product spectral
measure to the increment weight with Jacobian one. -/
theorem lintegral_spectral_cumulative {H : ℝ} (hH : H < 1 / 2) {n : ℕ}
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ξ, F (cumulativeFrequency ξ) ∂Measure.pi (fun _ : Fin n => spectralMeasure H)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) ^ n *
        ∫⁻ η, ENNReal.ofReal (kernelWeight (1 - 2 * H) η) * F η := by
  rw [pi_spectralMeasure_eq_withDensity hH,
    lintegral_withDensity_eq_lintegral_mul
      (g := fun ξ : Fin n → ℝ => F (cumulativeFrequency ξ)) volume
      (measurable_coordinate_prod (measurable_density hH))
      (hF.comp (cumulativeFrequency_measurePreserving n).measurable)]
  simp only [Pi.mul_apply, spectralDensity_prod, mul_assoc]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  congr 1
  exact (cumulativeFrequency_measurePreserving n).lintegral_comp
    ((measurable_kernelWeight _).ennreal_ofReal.mul hF)

/-- Spatial substitution in the resolvent energy at a fixed time frequency. -/
theorem lintegral_spectral_resolvent {H : ℝ} (hH : H < 1 / 2) (n : ℕ) (ω : ℝ) :
    (∫⁻ ξ, ENNReal.ofReal (1 / ∏ j, resolventDenominator ω (cumulativeFrequency ξ j))
      ∂Measure.pi (fun _ : Fin n => spectralMeasure H)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) ^ n *
        ∫⁻ η : Fin n → ℝ, ENNReal.ofReal
          (kernelWeight (1 - 2 * H) η / ∏ j, resolventDenominator ω (η j)) := by
  rw [lintegral_spectral_cumulative hH
    (fun η : Fin n → ℝ => ENNReal.ofReal (1 / ∏ j, resolventDenominator ω (η j))) (by
      apply Measurable.ennreal_ofReal
      apply Measurable.div measurable_const
      exact Finset.measurable_prod _ (fun j _ => by unfold resolventDenominator; fun_prop))]
  congr 1
  apply lintegral_congr
  intro η
  rw [← ENNReal.ofReal_mul (show 0 ≤ kernelWeight (1 - 2 * H) η from
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _), mul_one_div]

/-- The damped ordered spectral energy equals the resolvent time-frequency integral.
Both exchanges of integration are Tonelli identities in the extended nonnegative reals. -/
theorem orderedSpectralEnergy_damped_eq {H : ℝ} (hH : H < 1 / 2) (n : ℕ) :
    (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(2*t))) * orderedSpectralEnergy H n t) =
      resolventTimeEnergy H n := by
  let μ := Measure.pi (fun _ : Fin n => spectralMeasure H)
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (-(2*t)))
  let d (ω : ℝ) := ENNReal.ofReal (1 / (1+ω^2))
  let k (t : ℝ) (ξ : Fin n → ℝ) := ENNReal.ofReal (‖orderedSpectralKernel n t ξ‖^2)
  let q (ξ : Fin n → ℝ) (ω : ℝ) := ENNReal.ofReal
    (1 / ∏ j, resolventDenominator ω (cumulativeFrequency ξ j))
  let a := ENNReal.ofReal ((2 * Real.pi)⁻¹)
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have htk : Measurable (Function.uncurry fun t ξ => w t * k t ξ) := by
    change Measurable (fun p : ℝ × (Fin n → ℝ) =>
      ENNReal.ofReal (Real.exp (-(2*p.1))) * ENNReal.ofReal (‖orderedSpectralKernel n p.1 p.2‖^2))
    exact Measurable.mul (by fun_prop) ((measurable_orderedSpectralKernel n).norm.pow_const 2).ennreal_ofReal
  have hq : Measurable (Function.uncurry fun ξ ω => d ω * q ξ ω) := by
    change Measurable (fun p : (Fin n → ℝ) × ℝ => ENNReal.ofReal (1 / (1+p.2^2)) *
      ENNReal.ofReal (1 / ∏ j, resolventDenominator p.2 (cumulativeFrequency p.1 j)))
    have hd : Measurable (fun p : (Fin n → ℝ) × ℝ => ENNReal.ofReal (1 / (1+p.2^2))) := by
      fun_prop
    have hprod : Measurable (fun p : (Fin n → ℝ) × ℝ =>
        ∏ j, resolventDenominator p.2 (cumulativeFrequency p.1 j)) := by
      apply Finset.measurable_prod
      intro j _
      have hc : Measurable (fun p : (Fin n → ℝ) × ℝ => cumulativeFrequency p.1 j) :=
        (measurable_pi_apply j).comp
          ((cumulativeFrequency_measurePreserving n).measurable.comp measurable_fst)
      unfold resolventDenominator
      fun_prop (disch := assumption)
    exact hd.mul (measurable_const.div hprod).ennreal_ofReal
  change (∫⁻ t in Set.Ioi 0, w t * ∫⁻ ξ, k t ξ ∂μ) = _
  calc
    _ = ∫⁻ ξ, (∫⁻ t in Set.Ioi 0, w t * k t ξ) ∂μ := by
      simp_rw [← lintegral_const_mul' (w _) _ ENNReal.ofReal_ne_top]
      exact lintegral_lintegral_swap htk.aemeasurable
    _ = a * ∫⁻ ξ, (∫⁻ ω : ℝ, d ω * q ξ ω) ∂μ := by
      simp_rw [show ∀ ξ, (∫⁻ t in Set.Ioi 0, w t * k t ξ) = a * ∫⁻ ω, d ω * q ξ ω from
        orderedSpectralKernel_lplancherel n]
      exact lintegral_const_mul' _ _ ha
    _ = a * ∫⁻ ω, d ω * ∫⁻ ξ, q ξ ω ∂μ := by
      congr 1
      rw [lintegral_lintegral_swap hq.aemeasurable]
      apply lintegral_congr
      intro ω
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      let Q (ω : ℝ) := ∫⁻ η : Fin n → ℝ, ENNReal.ofReal
        (kernelWeight (1-2*H) η / ∏ j, resolventDenominator ω (η j))
      have hsp (ω : ℝ) : (∫⁻ ξ, q ξ ω ∂μ) = a ^ n * Q ω :=
        lintegral_spectral_resolvent hH n ω
      simp_rw [hsp, mul_left_comm (d _) (a ^ n)]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ha)]
      change a * (a ^ n * _) = a ^ (n+1) * _
      rw [pow_succ', mul_assoc]

/-- A single constant bounds all orders of the ordered kernel for H in (−1/4, 1/2). -/
theorem orderedSpectralEnergy_damped_bound (H : ℝ) (hlo : -(1 / 4 : ℝ) < H) (hhi : H < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(2*t))) * orderedSpectralEnergy H n t) ≤
        ENNReal.ofReal (C ^ n) := by
  obtain ⟨C, hC, h⟩ := resolventTimeEnergy_bound H hlo hhi
  exact ⟨C, hC, fun n => (orderedSpectralEnergy_damped_eq hhi n).trans_le (h n)⟩

end WXZ
