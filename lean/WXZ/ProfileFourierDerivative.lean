import WXZ.ProfileFrequencyInterpolation
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Fourier differentiation for integrable real weak derivatives, in the
positive angular-frequency convention of the manuscript. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff

namespace WXZ

/-- The compact-test weak derivative identity for L¹ data extends to smooth
tests whose values and first derivative are bounded. -/
theorem weakProfile_test_bounded {f d : ℝ → ℝ} (hf : Integrable f) (hd : Integrable d)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * deriv φ x) = -(∫ x, d x * φ x))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {A B : ℝ}
    (hA : ∀ x, ‖ψ x‖ ≤ A) (hB : ∀ x, ‖deriv ψ x‖ ≤ B) :
    (∫ x, f x * deriv ψ x) = -(∫ x, d x * ψ x) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let a (n : ℕ) : ℝ := 1/(n+1)
  let φ (n : ℕ) (x : ℝ) := χ (a n * x) * ψ x
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχ' := hχ.continuous_deriv (by simp)
  obtain ⟨K,hK⟩ := hχ'.bounded_above_of_compact_support χ.hasCompactSupport.deriv
  have hpos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hle (n : ℕ) : a n ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  have hcut (x : ℝ) : Tendsto (fun n => χ (a n*x)) atTop (𝓝 1) := by
    have hx : Tendsto (fun n => a n*x) atTop (𝓝 0) := by simpa using hlim.mul_const x
    rw [← hχ0]
    exact (χ.continuous.tendsto 0).comp hx
  have hs (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    (hχ.comp (contDiff_const.mul contDiff_id)).mul hψ
  have hc (n : ℕ) : HasCompactSupport (φ n) :=
    (χ.hasCompactSupport.comp_smul (hpos n).ne').mul_right
  have hp (n : ℕ) (x : ℝ) : deriv (φ n) x =
      a n * deriv (χ : ℝ → ℝ) (a n*x) * ψ x + χ (a n*x)*deriv ψ x := by
    let q (y : ℝ) := χ (a n*y)
    have hq : DifferentiableAt ℝ q x :=
      ((hχ.differentiable (by simp)).differentiableAt).comp x
        (by fun_prop : DifferentiableAt ℝ (fun y : ℝ => a n*y) x)
    change deriv (q * ψ) x = _
    rw [deriv_mul hq ((hψ.differentiable (by simp)).differentiableAt), add_comm]
    simp only [q, deriv_comp_mul_left, smul_eq_mul]
    ring
  have hφ (n : ℕ) (x : ℝ) : ‖φ n x‖ ≤ A := by
    change ‖χ _ * ψ _‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hA x)
  have hder (n : ℕ) (x : ℝ) : ‖deriv (φ n) x‖ ≤ K*A+B := by
    rw [hp]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Real.norm_of_nonneg (hpos n).le, Real.norm_of_nonneg χ.nonneg]
    exact add_le_add (mul_le_mul
      ((mul_le_of_le_one_left (norm_nonneg _) (hle n)).trans (hK _)) (hA x)
      (norm_nonneg _) ((norm_nonneg _).trans (hK 0)))
      ((mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hB x))
  have hD (x : ℝ) : Tendsto (fun n => deriv (φ n) x) atTop (𝓝 (deriv ψ x)) := by
    simp only [hp]
    have hx : Tendsto (fun n => a n*x) atTop (𝓝 0) := by simpa using hlim.mul_const x
    have hr := (hlim.mul (hχ'.continuousAt.tendsto.comp hx)).mul_const (ψ x)
    simpa using hr.add ((hcut x).mul_const (deriv ψ x))
  have hL : Tendsto (fun n => ∫ x, f x * deriv (φ n) x) atTop (𝓝 (∫ x, f x * deriv ψ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖*(K*A+B))
    · exact .of_forall fun n => hf.aestronglyMeasurable.mul ((hs n).continuous_deriv (by simp)).aestronglyMeasurable
    · exact .of_forall fun n => .of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hder n x) (norm_nonneg _)
    · exact hf.norm.mul_const _
    · exact .of_forall fun x => (hD x).const_mul _
  have hR : Tendsto (fun n => ∫ x, d x * φ n x) atTop (𝓝 (∫ x, d x * ψ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖d x‖*A)
    · exact .of_forall fun n => hd.aestronglyMeasurable.mul (hs n).continuous.aestronglyMeasurable
    · exact .of_forall fun n => .of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hφ n x) (norm_nonneg _)
    · exact hd.norm.mul_const _
    · exact .of_forall fun x => (show Tendsto (fun n => φ n x) atTop (𝓝 (ψ x)) by
        simpa [φ] using (hcut x).mul_const (ψ x)).const_mul _
  exact tendsto_nhds_unique_of_forall hL hR.neg fun n => hweak _ (hs n) (hc n)

private theorem real_fourier_parts {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    (fourierPositive (fun x => (f x : ℂ)) ξ).re = ∫ x, f x * Real.cos (ξ*x) ∧
    (fourierPositive (fun x => (f x : ℂ)) ξ).im = ∫ x, f x * Real.sin (ξ*x) := by
  let F (x : ℝ) := Complex.exp ((ξ*x : ℝ)*Complex.I) * (f x : ℂ)
  have hi : Integrable F := hf.norm.mono' (by
    apply AEStronglyMeasurable.mul _ hf.ofReal.aestronglyMeasurable
    exact (show Continuous (fun x : ℝ => Complex.exp ((ξ*x : ℝ)*Complex.I)) by fun_prop).aestronglyMeasurable)
    (.of_forall fun x => by
      change ‖Complex.exp ((ξ*x : ℝ)*Complex.I) * (f x : ℂ)‖ ≤ ‖f x‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  change (∫ x, F x).re = _ ∧ (∫ x, F x).im = _
  constructor
  · change RCLike.re (∫ x, F x) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (Complex.exp ((ξ*x : ℝ)*Complex.I) * (f x : ℂ)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, mul_comm]
  · change RCLike.im (∫ x, F x) = _
    rw [← integral_im hi]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (Complex.exp ((ξ*x : ℝ)*Complex.I) * (f x : ℂ)).im = _
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, mul_comm]

/-- With the WXZ positive sign, a weak derivative gives multiplier −iξ at
every frequency, including zero. Only integrability of f and d is required. -/
theorem fourierPositive_weak_derivative {f d : ℝ → ℝ} (hf : Integrable f) (hd : Integrable d)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * deriv φ x) = -(∫ x, d x * φ x)) (ξ : ℝ) :
    fourierPositive (fun x => (d x : ℂ)) ξ =
      -(Complex.I * (ξ : ℂ)) * fourierPositive (fun x => (f x : ℂ)) ξ := by
  let C (x : ℝ) := Real.cos (ξ*x)
  let S (x : ℝ) := Real.sin (ξ*x)
  have hC (x : ℝ) : deriv C x = -ξ * S x := by
    simpa [C,S,mul_comm] using ((hasDerivAt_id x).const_mul ξ).cos.deriv
  have hS (x : ℝ) : deriv S x = ξ * C x := by
    simpa [C,S,mul_comm] using ((hasDerivAt_id x).const_mul ξ).sin.deriv
  have hc := weakProfile_test_bounded hf hd hweak (ψ := C) (by dsimp [C]; fun_prop)
    (A := 1) (fun x => Real.abs_cos_le_one _) (B := ‖ξ‖)
    (fun x => by rw [hC, norm_mul, norm_neg]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
  have hs := weakProfile_test_bounded hf hd hweak (ψ := S) (by dsimp [S]; fun_prop)
    (A := 1) (fun x => Real.abs_sin_le_one _) (B := ‖ξ‖)
    (fun x => by rw [hS, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
  simp_rw [hC, show ∀ x, f x * (-ξ * S x) = -ξ*(f x*S x) by intro x; ring, integral_const_mul] at hc
  simp_rw [hS, show ∀ x, f x * (ξ * C x) = ξ*(f x*C x) by intro x; ring, integral_const_mul] at hs
  obtain ⟨hfC,hfS⟩ := real_fourier_parts hf ξ
  obtain ⟨hdC,hdS⟩ := real_fourier_parts hd ξ
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hdC, hfC, hfS, zero_mul, one_mul, mul_zero, sub_zero, neg_zero]
    change (∫ x, d x * C x) = _
    dsimp [S] at hc
    linarith
  · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hdS, hfC, hfS, zero_mul, one_mul, mul_zero, sub_zero, neg_zero]
    change (∫ x, d x * S x) = _
    dsimp [C] at hs
    linarith

/-- A real L¹∩L² profile with an L¹∩L² weak derivative has a representative
in the completed spectral space, with the Hölder–Plancherel estimate. -/
theorem exists_spectralProfile_of_weakDerivative {H : ℝ} (hlo : -(1/2 : ℝ) ≤ H)
    (hhi : H < 1/2) {f d : ℝ → ℝ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hd : Integrable d) (hd₂ : MemLp d 2)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * deriv φ x) = -(∫ x, d x * φ x)) :
    ∃ v : spectralSpace H,
      ⇑v.val =ᵐ[spectralMeasure H] fourierPositive (fun x => (f x : ℂ)) ∧
      ‖v‖^2 ≤ (∫ x, |f x|^2)^(1/2+H) * (∫ x, |d x|^2)^(1/2-H) :=
  exists_spectralProfile_interpolation hlo hhi hf.ofReal hf₂.ofReal hd.ofReal hd₂.ofReal
    (.of_forall (fourierPositive_weak_derivative hf hd hweak))

end WXZ
