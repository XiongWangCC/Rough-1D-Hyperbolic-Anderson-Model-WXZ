import WXZ.FrequencyMomentComparison
import WXZ.ProfileFrequencyInterpolation
import WXZ.PhysicalSymmetricFourier

/-! Fixed spatial frequency in Lemma 5.6. Apply time Plancherel after
permutation averaging, so that every cross term and both factorials survive. -/
noncomputable section
open MeasureTheory Set Complex
namespace WXZ
open BrownianModel

private def permutationSignal {n : ℕ} (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :=
  dampedSignal (List.ofFn (cumulativeFrequency (ξ ∘ σ))).reverse

private def symmetricSignal {n : ℕ} (ξ : Fin n → ℝ) (t : ℝ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * ∑ σ, permutationSignal ξ σ t

private theorem permutationSignal_fourier {n : ℕ} (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (ω : ℝ) :
    fourierPositive (permutationSignal ξ σ) ω = (1-Complex.I*ω)⁻¹ * frequencyAmplitude ω ξ σ := by
  rw [permutationSignal,dampedSignal_fourier]
  simp_rw [resolvent_map_real]
  simp only [frequencyAmplitude, List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn,
    one_div, Function.comp_def]

private theorem symmetricSignal_fourier {n : ℕ} (ξ : Fin n → ℝ) (ω : ℝ) :
    fourierPositive (symmetricSignal ξ) ω =
      (n.factorial:ℂ)⁻¹ * (1-Complex.I*ω)⁻¹ * ∑ σ, frequencyAmplitude ω ξ σ := by
  let char := fun t : ℝ => Complex.exp ((ω*t:ℝ)*Complex.I)
  have hi (σ : Equiv.Perm (Fin n)) : Integrable (fun t => char t * permutationSignal ξ σ t) :=
    (dampedSignal_integrable _).bdd_mul (by dsimp [char]; fun_prop)
      (.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  calc
    _ = ∫ t, (n.factorial:ℂ)⁻¹ * ∑ σ, char t * permutationSignal ξ σ t := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [symmetricSignal,← Finset.mul_sum,char,mul_left_comm]
    _ = (n.factorial:ℂ)⁻¹ * ∑ σ, fourierPositive (permutationSignal ξ σ) ω := by
      rw [integral_const_mul,integral_finsetSum _ (fun σ _ => hi σ)]
      rfl
    _ = _ := by simp_rw [permutationSignal_fourier]; rw [← Finset.mul_sum,mul_assoc]

private theorem symmetricSignal_integrable {n : ℕ} (ξ : Fin n → ℝ) : Integrable (symmetricSignal ξ) := by
  have h (σ : Equiv.Perm (Fin n)) : Integrable (permutationSignal ξ σ) := dampedSignal_integrable _
  exact (integrable_finsetSum Finset.univ (fun σ _ => h σ)).const_mul _

private theorem symmetricSignal_memLp {n : ℕ} (ξ : Fin n → ℝ) : MemLp (symmetricSignal ξ) 2 := by
  have h (σ : Equiv.Perm (Fin n)) : MemLp (permutationSignal ξ σ) 2 := dampedSignal_memLp _
  exact (memLp_finsetSum Finset.univ (fun σ _ => h σ)).const_mul _

private theorem symmetricSignal_time {n : ℕ} (ξ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    symmetricSignal ξ t = Complex.exp (-(t:ℂ)) * symmetrizedSpectralKernel n t ξ := by
  simp only [symmetricSignal,permutationSignal,dampedSignal,indicator_of_mem (show t ∈ Ioi 0 from ht),
    symmetrizedSpectralKernel,orderedSpectralKernel,← Finset.mul_sum,Function.comp_def]
  ring

private theorem symmetricSignal_norm_fourier {n : ℕ} (ξ : Fin n → ℝ) (ω : ℝ) :
    ‖fourierPositive (symmetricSignal ξ) ω‖^2 =
      ((n.factorial:ℝ)^2)⁻¹ * ((1+ω^2)⁻¹ * ‖∑ σ, frequencyAmplitude ω ξ σ‖^2) := by
  have hfirst : ‖1-I*(ω:ℂ)‖^2 = 1+ω^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, sq]
  simp only [symmetricSignal_fourier,norm_mul,mul_pow,norm_inv,inv_pow,hfirst,Complex.norm_natCast,mul_assoc]

theorem symmetricSpectralKernel_time_plancherel {n : ℕ} (ξ : Fin n → ℝ) :
    (∫ t in Ioi (0:ℝ), Real.exp (-(2*t))*‖symmetrizedSpectralKernel n t ξ‖^2) =
    (2*Real.pi)⁻¹ * ((n.factorial:ℝ)^2)⁻¹ * ∫ ω : ℝ, (1+ω^2)⁻¹ * ‖∑ σ, frequencyAmplitude ω ξ σ‖^2 := by
  have h := fourierPositive_plancherel (symmetricSignal_integrable ξ) (symmetricSignal_memLp ξ)
  simp_rw [symmetricSignal_norm_fourier] at h
  rw [integral_const_mul, ← mul_assoc] at h
  rw [← h,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem ht,symmetricSignal_time ξ ht,norm_mul,mul_pow,norm_exp,neg_re,ofReal_re,
      sq (Real.exp (-t)), ← Real.exp_add]
    ring_nf
  · simp [symmetricSignal,permutationSignal,dampedSignal,ht]

/-- Tonelli form of the symmetric time identity, valid pointwise in space. -/
theorem symmetricSpectralKernel_time_lplancherel {n : ℕ} (ξ : Fin n → ℝ) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(2*t))) * ENNReal.ofReal (‖symmetrizedSpectralKernel n t ξ‖^2)) =
    ENNReal.ofReal ((2*Real.pi)⁻¹ * ((n.factorial:ℝ)^2)⁻¹) *
      ∫⁻ ω : ℝ, ENNReal.ofReal ((1+ω^2)⁻¹) * ENNReal.ofReal (‖∑ σ, frequencyAmplitude ω ξ σ‖^2) := by
  have hmem := symmetricSignal_memLp ξ
  have hI := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hi : IntegrableOn (fun t => Real.exp (-(2*t))*‖symmetrizedSpectralKernel n t ξ‖^2) (Ioi (0:ℝ)) := by
    apply hI.integrableOn.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [symmetricSignal_time ξ ht,norm_mul,mul_pow,norm_exp,neg_re,ofReal_re,
      sq (Real.exp (-t)), ← Real.exp_add]
    ring_nf
  have hf := integrable_fourierPositive_sq (symmetricSignal_integrable ξ) hmem
  let f := fun ω : ℝ => (1+ω^2)⁻¹ * ‖∑ σ, frequencyAmplitude ω ξ σ‖^2
  have hg : Integrable f := by
    have h := hf.const_mul ((n.factorial:ℝ)^2)
    apply h.congr
    filter_upwards with ω
    rw [symmetricSignal_norm_fourier,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have eq := congrArg ENNReal.ofReal (symmetricSpectralKernel_time_plancherel ξ)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi)⁻¹ * ((n.factorial:ℝ)^2)⁻¹),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun t => by positivity),
    ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun ω => by dsimp [f]; positivity)] at eq
  have hω (ω v : ℝ) : ENNReal.ofReal ((1+ω^2)⁻¹*v) = ENNReal.ofReal ((1+ω^2)⁻¹)*ENNReal.ofReal v := ENNReal.ofReal_mul (by positivity)
  simpa only [f, ENNReal.ofReal_mul (Real.exp_pos _).le,
    hω ] using eq


end WXZ
