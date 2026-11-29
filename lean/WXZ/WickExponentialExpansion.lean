import WXZ.PhysicalCandidateField
import WXZ.WienerItoDecomposition
import WXZ.ChaosSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! The Wick exponential of the given isonormal field as an actual L²
chaos series. The coefficients are pure symmetric powers divided by n!. -/

noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology NNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- The exponential generating function of the variance-adjusted real
Hermite polynomials, evaluated at unit parameter. -/
theorem Hermite.hasSum_varianceHermite_exp (v x : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (Hermite.varianceHermite v n).eval x)
      (Real.exp (x-v/2)) := by
  let L (z : ℂ) := (x : ℂ)-(v : ℂ)*z
  let F (z : ℂ) := Complex.exp ((x : ℂ)*z-(v : ℂ)*z^2/2)
  have hL (z : ℂ) : HasDerivAt L (-(v : ℂ)) z := by
    simpa [L] using (((hasDerivAt_id z).const_mul (v : ℂ)).const_sub (x : ℂ))
  have hF (z : ℂ) : HasDerivAt F (F z * L z) z := by
    have h := (((hasDerivAt_id z).const_mul (x : ℂ)).sub
      (((hasDerivAt_pow 2 z).const_mul (v : ℂ)).div_const 2)).cexp
    apply h.congr_deriv
    change F z * ((x : ℂ)*1 - (v : ℂ)*((2:ℂ)*z^1)/2) = F z * L z
    dsimp only [L]
    ring
  have hD (n : ℕ) : iteratedDeriv n F = fun z => aeval (L z) (Hermite.varianceHermite v n) * F z := by
    induction n with
    | zero => funext z; simp [Hermite.varianceHermite]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      have hp := ((Hermite.varianceHermite v n).hasDerivAt_aeval (L z)).comp z (hL z)
      apply (hp.mul (hF z)).deriv.trans
      rw [Hermite.derivative_varianceHermite,
        Hermite.varianceHermite_succ]
      simp only [map_mul, map_sub, aeval_X, aeval_C, map_natCast]
      simp only [Function.comp_apply, show (algebraMap ℝ ℂ) v = (v : ℂ) from rfl]
      ring
  have ht := Complex.hasSum_taylorSeries_of_entire (fun z => (hF z).differentiableAt) 0 1
  have he (n : ℕ) : iteratedDeriv n F 0 = ((↑((Hermite.varianceHermite v n).eval x) : ℂ)) := by
    rw [hD]
    simp only [L, F, mul_zero, sub_zero, zero_pow two_ne_zero, zero_div, Complex.exp_zero, mul_one]
    exact aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x _
  apply Complex.hasSum_ofReal.mp
  convert ht using 1
  · funext n
    rw [he]
    simp
  · simp [F, Complex.ofReal_exp]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- The Wick exponential defines a finite second moment on this probability space. -/
theorem wickExponential_memLp_two (h : spectralSpace H) : MemLp (wickExponential W h) 2 P := by
  have hm : Measurable (wickExponential W h) :=
    Real.measurable_exp.comp ((W.measurable h).sub measurable_const)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  by_contra hi
  have he := wickExponential_moment W h 2
  simp only [Real.rpow_two, integral_undef hi] at he
  exact (Real.exp_pos _).ne' he.symm

def wickExponentialL2 (h : spectralSpace H) : Lp ℝ 2 P :=
  (wickExponential_memLp_two W h).toLp _

theorem wickExponentialL2_ae (h : spectralSpace H) :
    ⇑(wickExponentialL2 W h) =ᵐ[P] wickExponential W h :=
  (wickExponential_memLp_two W h).coeFn_toLp

/-- The pure Wick series converges absolutely in the probability L² norm. -/
theorem wickPowerLp_factorial_summable_norm (h : spectralSpace H) :
    Summable (fun n : ℕ => ‖(n.factorial : ℝ)⁻¹ • wickPowerLp W h n‖) := by
  convert summable_pow_div_factorial_rpow (norm_nonneg h) (by norm_num : 0 < (1/2 : ℝ)) using 1
  funext n
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn : ‖wickPowerLp W h n‖ = Real.sqrt n.factorial * ‖h‖^n := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, inner_wickPowerLp_self_direction, ite_eq_left rfl, mul_pow,
      Real.sq_sqrt hfac.le, pow_right_comm]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac.le), hn, ← Real.sqrt_eq_rpow]
  have hp := Real.sq_sqrt hfac.le
  have hs := Real.sqrt_pos.mpr hfac
  field_simp
  rw [hp]

/-- The limit of the actual L² chaos partial sums is the Wick exponential
itself, with the Hermite generating function identifying the limit samplewise. -/
theorem wickPowerLp_hasSum_wickExponential (h : spectralSpace H) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • wickPowerLp W h n) (wickExponentialL2 W h) := by
  let a := fun n : ℕ => (n.factorial : ℝ)⁻¹ • wickPowerLp W h n
  have hs : Summable (fun n => ‖a n‖) := wickPowerLp_factorial_summable_norm W h
  have hrep (n : ℕ) : ⇑(a n) =ᵐ[P] fun ω => (n.factorial : ℝ)⁻¹ * wickPower W h n ω := by
    filter_upwards [Lp.coeFn_smul (n.factorial : ℝ)⁻¹ (wickPowerLp W h n), wickPowerLp_ae W h n]
      with ω h₁ h₂
    change ((n.factorial : ℝ)⁻¹ • wickPowerLp W h n) ω = _
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
  have he : (∑' n, a n) = wickExponentialL2 W h := by
    apply Lp.ext
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hs),
      ae_all_iff.mpr hrep, wickExponentialL2_ae W h] with ω Hsum Hrep Hexp
    rw [Hexp]
    exact (Hsum.congr_fun (fun n => (Hrep n).symm)).unique
      (Hermite.hasSum_varianceHermite_exp (‖h‖^2) (W.sample h ω))
  exact he ▸ hs.of_norm.hasSum

/-- All orders of the Wiener–Itô expansion with the WXZ factorial normalization. -/
theorem wickExponential_spectral_hasSum (hH : H < cap) (h : spectralSpace H) :
    HasSum (fun n : ℕ => spectralWienerIto W hH n ((n.factorial : ℝ)⁻¹ • spectralDiagonalTensor n h))
      (wickExponentialL2 W h) := by
  simpa only [map_smul, spectralWienerIto_diagonal] using wickPowerLp_hasSum_wickExponential W h

/-- The Wick exponential tested against a Wick power in any other direction. -/
theorem inner_wickPowerLp_wickExponential (k h : spectralSpace H) (n : ℕ) :
    inner ℝ (wickPowerLp W k n) (wickExponentialL2 W h) = (inner ℝ k h)^n := by
  have hs := (innerSL ℝ (wickPowerLp W k n)).hasSum (wickPowerLp_hasSum_wickExponential W h)
  apply hs.unique
  convert hasSum_ite_eq n ((inner ℝ k h)^n) using 1
  funext m
  simp only [innerSL_apply_apply, real_inner_smul_right, inner_wickPowerLp]
  by_cases he : n = m
  · subst m
    simp [Nat.factorial_ne_zero]
  · simp [he, Ne.symm he]

/-- Sample-level Gaussian pairing, with no restriction on the Hurst index
or nondegeneracy of the two noise directions. -/
theorem integral_wickExponential_mul_wickPower (h k : spectralSpace H) (n : ℕ) :
    (∫ ω, wickExponential W h ω * wickPower W k n ω ∂P) = (inner ℝ h k)^n := by
  rw [real_inner_comm k h, ← inner_wickPowerLp_wickExponential W k h n, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wickPowerLp_ae W k n, wickExponentialL2_ae W h] with ω hk hh
  rw [Real.inner_apply, hk, hh, mul_comm]

/-- Pairing with a general convergent chaos expansion cancels the factorial,
leaving the unscaled inner products of the deterministic kernels with h⊗n. -/
theorem wickExponential_pairing_hasSum (hH : H < cap) (h : spectralSpace H)
    {X : Lp ℝ 2 P} {f : (n : ℕ) → symmetricSpectralPower H n}
    (hf : HasSum (fun n => spectralWienerIto W hH n (f n)) X) :
    HasSum (fun n => inner ℝ (spectralDiagonalTensor n h) (f n))
      (inner ℝ (wickExponentialL2 W h) X) := by
  have he := (innerSL ℝ (wickExponentialL2 W h)).hasSum hf
  refine he.congr_fun fun n => ?_
  rw [innerSL_apply_apply, real_inner_comm (spectralWienerIto W hH n (f n)) (wickExponentialL2 W h),
    spectralWienerIto_expansion_pairing W hH (wickExponential_spectral_hasSum W hH h),
    real_inner_smul_right (f n) (spectralDiagonalTensor n h) (n.factorial : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),
    one_mul, real_inner_comm]

/-- The actual solution sample tested by the Wick exponential is the scalar
sum of its physical kernel pairings. Both factors in the expectation are in L². -/
theorem physicalCandidateField_wickExponential_hasSum (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (h : spectralSpace H) (t : ℝ≥0) (x : ℝ) :
    HasSum (fun n => inner ℝ (spectralDiagonalTensor n h) (physicalSymmetricTensor hlo hhi t.2 n x))
      (∫ ω, (physicalCandidateField W hlo hhi).sample t x ω * wickExponential W h ω ∂P) := by
  have hs := wickExponential_pairing_hasSum W hhi h (f := fun n => physicalSymmetricTensor hlo hhi t.2 n x)
    (physicalChaosTerm_hasSum W hlo hhi t x)
  have hr := ((physicalCandidateField W hlo hhi).memLp t x).coeFn_toLp
  change ⇑((physicalCandidateField W hlo hhi).value t x) =ᵐ[P] _ at hr
  rw [physicalCandidateField_value, Real.toNNReal_coe] at hr
  have he : inner ℝ (wickExponentialL2 W h) (physicalChaosCandidate W hlo hhi t x) =
      ∫ ω, (physicalCandidateField W hlo hhi).sample t x ω * wickExponential W h ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [wickExponentialL2_ae W h,hr] with ω hw hu
    rw [Real.inner_apply,hw,hu,mul_comm]
  exact he ▸ hs

end WXZ
