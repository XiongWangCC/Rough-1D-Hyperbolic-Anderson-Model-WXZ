import WXZ.FiniteChaos

/-! The Mehler integral under an independent copy of the spatial Gaussian field.
The mixing parameter may be signed, and noise directions may have zero variance. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace WXZ

namespace Hermite

/-- A polynomial of an affine centered Gaussian variable is integrable. -/
theorem integrable_gaussian_affine_eval (v : ℝ≥0) (b a : ℝ) (p : Polynomial ℝ) :
    Integrable (fun y : ℝ => p.eval (b*y+a)) (gaussianReal 0 v) := by
  refine (integrable_polynomial_centeredGaussian v
    (p.comp (Polynomial.C b * Polynomial.X + Polynomial.C a))).congr <|
      Filter.Eventually.of_forall fun y => ?_
  simp

/-- Exact Mehler average on a variance-adjusted Hermite polynomial. -/
theorem mehler_varianceHermite (v : ℝ≥0) {ρ b : ℝ} (hmix : ρ^2 + b^2 = 1)
    (x : ℝ) (n : ℕ) :
    (∫ y : ℝ, (varianceHermite v n).eval (b*y + ρ*x) ∂gaussianReal 0 v) =
      ρ^n * (varianceHermite v n).eval x := by
  let F (k : ℕ) (y : ℝ) := (varianceHermite v k).eval (b*y + ρ*x)
  have hi (k : ℕ) : Integrable (F k) (gaussianReal 0 v) :=
    integrable_gaussian_affine_eval v b (ρ*x) _
  have hiy (k : ℕ) : Integrable (fun y => y * F k y) (gaussianReal 0 v) := by
    refine (integrable_polynomial_centeredGaussian v
      (Polynomial.X * (varianceHermite v k).comp (Polynomial.C b * Polynomial.X + Polynomial.C (ρ*x)))).congr <|
        Filter.Eventually.of_forall fun y => ?_
    simp [F]
  induction n using Nat.twoStepInduction with
  | zero => simp [varianceHermite]
  | one =>
    simp only [varianceHermite, Polynomial.eval_X, pow_one]
    have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 v) := by
      simpa using integrable_polynomial_centeredGaussian v Polynomial.X
    rw [integral_add (hid.const_mul _) (integrable_const _), integral_const_mul,
      integral_id_gaussianReal]
    simp
  | more n h₀ h₁ =>
    change (∫ y, F (n+2) y ∂gaussianReal 0 v) = _
    have hstep (y : ℝ) : F (n+2) y =
        (b * (y * F (n+1) y) + (ρ*x) * F (n+1) y) - ((v:ℝ)*(n+1)) * F n y := by
      simp only [F, varianceHermite, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hs := wick_stein_affine v v b (ρ*x) 0 (n+1)
    simp only [varianceHermite, Polynomial.eval_X, Polynomial.eval_one,
      one_mul, Nat.add_sub_cancel] at hs
    change (∫ y, y * F (n+1) y ∂gaussianReal 0 v) =
       (v:ℝ) * b * ((n+1 : ℕ):ℝ) * ∫ y, F n y ∂gaussianReal 0 v at hs
    change (∫ y, F n y ∂gaussianReal 0 v) = _ at h₀
    change (∫ y, F (n+1) y ∂gaussianReal 0 v) = _ at h₁
    simp_rw [hstep]
    have hab : Integrable (fun y => b * (y * F (n+1) y) + (ρ*x) * F (n+1) y) (gaussianReal 0 v) :=
      ((hiy (n+1)).const_mul b).add ((hi (n+1)).const_mul (ρ*x))
    rw [integral_sub hab ((hi n).const_mul ((v:ℝ)*(n+1))),
      integral_add ((hiy (n+1)).const_mul b) ((hi (n+1)).const_mul (ρ*x)), integral_const_mul,
      integral_const_mul, integral_const_mul, hs, h₀, h₁]
    rw [varianceHermite_succ (v:ℝ) (n+1)]
    simp only [Nat.add_sub_cancel]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination (v:ℝ) * (n+1) * ρ^n * (varianceHermite v n).eval x * hmix

end Hermite

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- Mehler's noise operator on a cylindrical observable. All coordinates are mixed with
the same independent copy, integrated under the original law. -/
def cylindricalMehler {ι : Type*} (ρ : ℝ) (h : ι → spectralSpace H)
    (g : (ι → ℝ) → ℝ) (ω : Ω) : ℝ :=
  ∫ ω', g (fun i => Real.sqrt (1-ρ^2) * W.sample (h i) ω' + ρ * W.sample (h i) ω) ∂P

/-- Exact integral eigenfunction formula for every prescribed direction of the given noise. -/
theorem wickPower_mehler (h : spectralSpace H) {ρ : ℝ} (hρ : ρ^2 ≤ 1) (n : ℕ) (ω : Ω) :
    (∫ ω', (Hermite.varianceHermite (‖h‖^2) n).eval
      (Real.sqrt (1-ρ^2) * W.sample h ω' + ρ * W.sample h ω) ∂P) =
      ρ^n * wickPower W h n ω := by
  let g := fun y : ℝ => (Hermite.varianceHermite (‖h‖^2) n).eval
    (Real.sqrt (1-ρ^2) * y + ρ * W.sample h ω)
  change (∫ ω', (g ∘ W.sample h) ω' ∂P) = _
  rw [(W.hasLaw_component h).integral_comp (f := g) (by dsimp [g]; fun_prop)]
  exact Hermite.mehler_varianceHermite (‖h‖₊^2) (by rw [Real.sq_sqrt (sub_nonneg.mpr hρ)]; ring) _ n

/-- A finite sum of Wick powers, allowing distinct degrees and nonorthogonal directions. -/
theorem cylindricalMehler_finiteWick {ι : Type*} (s : Finset ι)
    (h : ι → spectralSpace H) (c : ι → ℝ) (k : ι → ℕ)
    {ρ : ℝ} (hρ : ρ^2 ≤ 1) (ω : Ω) :
    cylindricalMehler W ρ h (fun z => ∑ i ∈ s, c i *
       (Hermite.varianceHermite (‖h i‖^2) (k i)).eval (z i)) ω =
      ∑ i ∈ s, c i * (ρ^(k i) * wickPower W (h i) (k i) ω) := by
  unfold cylindricalMehler
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul, wickPower_mehler W (h i) hρ]
  · intro i hi
    apply Integrable.const_mul
    have ha := Hermite.integrable_gaussian_affine_eval (‖h i‖₊^2)
      (Real.sqrt (1-ρ^2)) (ρ * W.sample (h i) ω) (Hermite.varianceHermite (‖h i‖^2) (k i))
    rw [← (W.hasLaw_component (h i)).map_eq] at ha
    exact ha.comp_measurable (W.measurable (h i))

/-- A finite homogeneous Wick polynomial is an eigenfunction of the actual integral operator. -/
theorem cylindricalMehler_homogeneousWick {ι : Type*} (s : Finset ι)
    (h : ι → spectralSpace H) (c : ι → ℝ) (n : ℕ)
    {ρ : ℝ} (hρ : ρ^2 ≤ 1) (ω : Ω) :
    cylindricalMehler W ρ h (fun z => ∑ i ∈ s, c i *
        (Hermite.varianceHermite (‖h i‖^2) n).eval (z i)) ω =
      ρ^n * ∑ i ∈ s, c i * wickPower W (h i) n ω := by
  rw [cylindricalMehler_finiteWick W s h c (fun _ => n) hρ ω, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end WXZ
