import WXZ.SymmetricTimePlancherel
import WXZ.PhysicalTensorPower

/-! The exact time-one Gamma identity in Lemma 5.6. The n spatial noise
densities, time Plancherel and two permutation averages keep their constants. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
open BrownianModel

private def permutationMass {n : ℕ} (ω : ℝ) (ξ : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖∑ σ, frequencyAmplitude ω ξ σ‖^2)

private theorem measurable_permutationMass (n : ℕ) :
    Measurable (Function.uncurry (permutationMass (n := n))) :=
  ((Finset.measurable_sum _ fun σ _ => measurable_frequencyAmplitude σ).norm.pow_const 2).ennreal_ofReal

private theorem spatial_permutationMass {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (n : ℕ) [NeZero n] (ω : ℝ) :
    (∫⁻ ξ, permutationMass ω ξ ∂Measure.pi (fun _ : Fin n => spectralMeasure H)) =
      ENNReal.ofReal ((2*Real.pi)⁻¹)^n * ENNReal.ofReal (frequencyIntegral H n ω) := by
  let d : ℝ := (2*Real.pi)⁻¹
  let w := fun ξ : Fin n → ℝ => ∏ j, |ξ j|^(1-2*H)
  have hw (ξ) : 0 ≤ w ξ := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hd (ξ : Fin n → ℝ) : (∏ j, ENNReal.ofReal (spectralDensity H (ξ j))) =
      ENNReal.ofReal d^n * ENNReal.ofReal (w ξ) := by
    simp only [spectralDensity,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi)⁻¹),
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,w,d,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
  have hm : Measurable (permutationMass (n := n) ω) :=
    (measurable_permutationMass n).comp (f := fun ξ : Fin n → ℝ => (ω,ξ)) (measurable_const.prodMk measurable_id)
  rw [pi_spectralMeasure_eq_withDensity hhi,lintegral_withDensity_eq_lintegral_mul volume
    (show Measurable (fun ξ : Fin n → ℝ => ∏ j, ENNReal.ofReal (spectralDensity H (ξ j))) from Finset.measurable_prod Finset.univ fun j _ => ((spectralDensity_measurable H).comp (measurable_pi_apply j)).ennreal_ofReal) hm]
  simp only [Pi.mul_apply,hd,mul_assoc]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  congr 1
  rw [frequencyIntegral,ofReal_integral_eq_lintegral_ofReal (spatial_frequency_integrable_lt_one hlo (hhi.trans_le Fact.out) n ω)
    (.of_forall fun ξ => mul_nonneg (hw ξ) (sq_nonneg _))]
  exact lintegral_congr fun ξ => (ENNReal.ofReal_mul (hw ξ)).symm

/-- Integration of the full symmetric time identity against the physical spectrum. -/
theorem physicalSymmetricEnergy_damped_frequency {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (n : ℕ) [NeZero n] :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(2*t))) * physicalSymmetricEnergy H n t 0) =
    ENNReal.ofReal (((2*Real.pi)⁻¹)^(n+1) * ((n.factorial:ℝ)^2)⁻¹) *
      ENNReal.ofReal (∫ ω : ℝ, frequencyIntegral H n ω / (1+ω^2)) := by
  let μ := Measure.pi (fun _ : Fin n => spectralMeasure H)
  let w := fun t : ℝ => ENNReal.ofReal (Real.exp (-(2*t)))
  let d := fun ω : ℝ => ENNReal.ofReal ((1+ω^2)⁻¹)
  let k := fun (t : ℝ) (ξ : Fin n → ℝ) => ENNReal.ofReal (‖symmetrizedSpectralKernel n t ξ‖^2)
  let a := ENNReal.ofReal ((2*Real.pi)⁻¹ * ((n.factorial:ℝ)^2)⁻¹)
  let z := ENNReal.ofReal ((2*Real.pi)⁻¹)^n
  have htk : Measurable (Function.uncurry fun t ξ => w t * k t ξ) :=
    Measurable.mul (by dsimp [w,Function.uncurry]; fun_prop) ((measurable_symmetrizedSpectralKernel n).norm.pow_const 2).ennreal_ofReal
  have hq : Measurable (Function.uncurry fun (ξ : Fin n → ℝ) ω => d ω * permutationMass ω ξ) :=
    Measurable.mul (by dsimp [d,Function.uncurry]; fun_prop) ((measurable_permutationMass n).comp measurable_swap)
  simp_rw [physicalSymmetricEnergy_eq]
  change (∫⁻ t in Ioi (0:ℝ), w t * ∫⁻ ξ, k t ξ ∂μ) = _
  calc
    _ = ∫⁻ ξ, (∫⁻ t in Ioi (0:ℝ), w t * k t ξ) ∂μ := by
      simp_rw [← lintegral_const_mul' (w _) _ ENNReal.ofReal_ne_top]
      exact lintegral_lintegral_swap htk.aemeasurable
    _ = a * ∫⁻ ξ, (∫⁻ ω, d ω * permutationMass ω ξ) ∂μ := by
      simp_rw [show ∀ ξ : Fin n → ℝ, (∫⁻ t in Ioi (0:ℝ), w t * k t ξ) =
        a * ∫⁻ ω, d ω * permutationMass ω ξ from symmetricSpectralKernel_time_lplancherel]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = a * (z * ∫⁻ ω, d ω * ENNReal.ofReal (frequencyIntegral H n ω)) := by
      congr 1
      rw [lintegral_lintegral_swap hq.aemeasurable]
      simp_rw [lintegral_const_mul' (d _) _ ENNReal.ofReal_ne_top,
        show ∀ ω, (∫⁻ ξ, permutationMass ω ξ ∂μ) = z * ENNReal.ofReal (frequencyIntegral H n ω) from spatial_permutationMass hlo hhi n,
        mul_left_comm (d _) z]
      exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ = _ := by
      have hF (ω) : 0 ≤ frequencyIntegral H n ω := integral_nonneg fun ξ => by positivity
      obtain ⟨_,_,h⟩ := frequency_moment_comparison_lt_one hlo (hhi.trans_le Fact.out)
      rw [← mul_assoc, ofReal_integral_eq_lintegral_ofReal (h n).1 (.of_forall fun ω => div_nonneg (hF ω) (by positivity))]
      congr 1
      · dsimp [a,z]
        rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (2*Real.pi)⁻¹),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      · apply lintegral_congr
        intro ω
        rw [div_eq_inv_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (1+ω^2)⁻¹)]

/-- The Gamma-weighted squared norm of the actual time-one symmetric tensor
equals the full temporal integral in (gamma_id). -/
theorem symmetricTensor_gamma_frequency {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (n : ℕ) [NeZero n] :
    (1/2:ℝ)^((2*H+2)*n+1) * Real.Gamma ((2*H+2)*n+1) *
      ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 =
    ((2*Real.pi)⁻¹)^(n+1) * ((n.factorial:ℝ)^2)⁻¹ *
      ∫ ω : ℝ, frequencyIntegral H n ω / (1+ω^2) := by
  have hb : 0 < (2*H+2)*(n:ℝ) := mul_pos (by linarith) (Nat.cast_pos.2 (NeZero.pos n))
  have h := physicalSymmetricEnergy_damped_frequency hlo hhi n
  rw [damped_energy_eq_gamma (by linarith : -1 < (2*H+2)*(n:ℝ))
    (fun t => physicalSymmetricEnergy H n t 0) (fun t ht => by simpa only [mul_one] using physicalSymmetricEnergy_dilate_pos (H := H) ht n 1 0)] at h
  have hg := Real.Gamma_pos_of_pos (show 0 < (2*H+2)*n+1 by linarith)
  have hF (ω) : 0 ≤ frequencyIntegral H n ω := integral_nonneg fun ξ => by positivity
  rw [physicalSymmetricTensor_norm_sq]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1/2:ℝ)^((2*H+2)*n+1) * Real.Gamma ((2*H+2)*n+1)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2*Real.pi)⁻¹)^(n+1) * ((n.factorial:ℝ)^2)⁻¹),
    ENNReal.toReal_ofReal (integral_nonneg (μ := volume) fun ω => div_nonneg (hF ω) (by positivity : 0 ≤ 1+ω^2))] using congrArg ENNReal.toReal h

end WXZ
