import WXZ.WickExponential
import WXZ.SpectralPairing

/-! The mixed fourth moment and second Wiener–Itô isometry on the prescribed noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

private theorem expQuad_fourth (v : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (v*t^2/2)) 0 = 3*v^2 := by
  let f := fun t : ℝ => Real.exp (v*t^2/2)
  have hf (t : ℝ) : HasDerivAt f (v*t*f t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul v |>.div_const 2).exp using 1 <;> dsimp [f]; ring
  have h₂ (t : ℝ) : HasDerivAt (fun x => v*x*f x) ((v+v^2*t^2)*f t) t := by
    convert (((hasDerivAt_id t).const_mul v).mul (hf t)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have h₃ (t : ℝ) : HasDerivAt (fun x => (v+v^2*x^2)*f x) ((3*v^2*t+v^3*t^3)*f t) t := by
    convert (((((hasDerivAt_id t).pow 2).const_mul (v^2)).const_add v).mul (hf t)) using 1 <;> first | rfl | (simp only [id_eq, Pi.pow_apply]; ring)
  have h₄ := (((hasDerivAt_id (0:ℝ)).const_mul (3*v^2)).add
    (((hasDerivAt_id (0:ℝ)).pow 3).const_mul (v^3))).mul (hf 0)
  change iteratedDeriv 4 f 0 = _
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, funext fun t => (hf t).deriv,
    funext fun t => (h₂ t).deriv, funext fun t => (h₃ t).deriv]
  change deriv (((fun y : ℝ => 3*v^2*y) + fun y => v^3*y^3) * f) 0 = _
  simpa [f] using h₄.deriv

theorem SpatialGaussianField.fourthMoment (h : spectralSpace H) :
    (∫ ω, W.sample h ω ^ 4 ∂P) = 3*(inner ℝ h h)^2 := by
  have he := (W.hasLaw_component h).integral_comp (f := fun x : ℝ => x^4) (by fun_prop)
  rw [Function.comp_def] at he
  rw [he]
  have hd := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 (‖h‖₊^2)) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at hd
  refine hd.symm.trans ?_
  simp only [zero_mul, zero_add, NNReal.coe_pow, coe_nnnorm, real_inner_self_eq_norm_sq]
  exact expQuad_fourth _

omit [IsProbabilityMeasure P] in
private theorem sample_add (h k : spectralSpace H) :
    W.sample (h+k) =ᵐ[P] fun ω => W.sample h ω + W.sample k ω := by
  filter_upwards [W.realizes (h+k), W.realizes h, W.realizes k,
    Lp.coeFn_add (W.isometry h) (W.isometry k)] with ω hab ha hb hs
  simp only [map_add] at hab
  rw [hab, hs, ha, hb]
  rfl

omit [IsProbabilityMeasure P] in
private theorem sample_sub (h k : spectralSpace H) :
    W.sample (h-k) =ᵐ[P] fun ω => W.sample h ω - W.sample k ω := by
  filter_upwards [W.realizes (h-k), W.realizes h, W.realizes k,
    Lp.coeFn_sub (W.isometry h) (W.isometry k)] with ω hab ha hb hs
  simp only [map_sub] at hab
  rw [hab, hs, ha, hb]
  rfl

private def diff {V A : Type*} [Add V] [Sub V] [Sub A] (f : V → A) (k x : V) : A :=
  f (x+k) - f (x-k)

omit [IsProbabilityMeasure P] in
private theorem diff_integral {V : Type*} [Add V] [Sub V] (f : V → Ω → ℝ)
    (hf : ∀ x, Integrable (f x) P) (k x : V) :
    (∫ ω, diff f k x ω ∂P) = diff (fun h => ∫ ω, f h ω ∂P) k x :=
  integral_sub (hf _) (hf _)

omit [IsProbabilityMeasure P] in
private theorem diff_integrable {V : Type*} [Add V] [Sub V] (f : V → Ω → ℝ)
    (hf : ∀ x, Integrable (f x) P) (k x : V) : Integrable (diff f k x) P :=
  (hf _).sub (hf _)

/-- Three central differences polarize the scalar Gaussian fourth moment. -/
theorem SpatialGaussianField.mixedFourthMoment (a b c d : spectralSpace H) :
    (∫ ω, W.sample a ω * W.sample b ω * W.sample c ω * W.sample d ω ∂P) =
      inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d + inner ℝ a d * inner ℝ b c := by
  let q := fun (x : spectralSpace H) (ω : Ω) => W.sample x ω ^ 4
  have hq (x) : Integrable (q x) P := by
    simpa [q] using (W.monomial_memLp (Finset.univ : Finset (Fin 4)) (fun _ => x) (p := 1) (by norm_num)).integrable (le_refl _)
  have first (x k) : diff q k x =ᵐ[P] fun ω =>
      (W.sample x ω + W.sample k ω)^4 - (W.sample x ω - W.sample k ω)^4 := by
    filter_upwards [sample_add W x k, sample_sub W x k] with ω hp hm
    simp only [diff, Pi.sub_apply, q, hp, hm]
  have second (x) : diff (diff q b) c x =ᵐ[P] fun ω =>
      48 * (W.sample x ω)^2 * W.sample b ω * W.sample c ω +
      16 * W.sample b ω * (W.sample c ω)^3 + 16 * (W.sample b ω)^3 * W.sample c ω := by
    filter_upwards [first (x+c) b, first (x-c) b, sample_add W x c, sample_sub W x c] with ω hp hm h₁ h₂
    change diff q b (x+c) ω - diff q b (x-c) ω = _
    rw [hp, hm, h₁, h₂]
    ring
  have third : diff (diff (diff q b) c) d a =ᵐ[P] fun ω =>
      192 * (W.sample a ω * W.sample b ω * W.sample c ω * W.sample d ω) := by
    filter_upwards [second (a+d), second (a-d), sample_add W a d, sample_sub W a d] with ω hp hm h₁ h₂
    change diff (diff q b) c (a+d) ω - diff (diff q b) c (a-d) ω = _
    rw [hp, hm, h₁, h₂]
    ring
  have he := integral_congr_ae third
  rw [diff_integral _ (diff_integrable _ (diff_integrable _ hq b) c), integral_const_mul] at he
  simp only [diff_integral _ (diff_integrable _ hq b), diff_integral _ hq] at he
  simp only [diff, q, W.fourthMoment, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_comm] at he
  linear_combination he / -192

/-- The internal contraction is removed by Wick centering, leaving the two cross pairings. -/
theorem wickPair_inner (a b c d : spectralSpace H) :
    inner ℝ (wickPairVector W a b) (wickPairVector W c d) =
      inner ℝ a c * inner ℝ b d + inner ℝ a d * inner ℝ b c := by
  let X := W.sample
  have pairInt (i j : spectralSpace H) : Integrable (fun ω => X i ω * X j ω) P := by
    simpa [X, Fin.prod_univ_two] using (W.monomial_memLp Finset.univ ![i,j]
      (p := 1) (by norm_num)).integrable (le_refl _)
  have fourInt : Integrable (fun ω => X a ω * X b ω * X c ω * X d ω) P := by
    simpa [X, Fin.prod_univ_succ, mul_assoc] using (W.monomial_memLp Finset.univ ![a,b,c,d]
      (p := 1) (by norm_num)).integrable (le_refl _)
  have he := integral_congr_ae (μ := P) (f := fun ω =>
    inner ℝ (wickPairVector W a b ω) (wickPairVector W c d ω))
    (g := fun ω => ((X a ω * X b ω * X c ω * X d ω -
      inner ℝ a b * (X c ω * X d ω)) - inner ℝ c d * (X a ω * X b ω)) +
      inner ℝ a b * inner ℝ c d) (by
      filter_upwards [wickPairVector_ae (W := W) a b, wickPairVector_ae (W := W) c d]
        with ω hab hcd
      simp only [Real.inner_apply, hab, hcd, X]
      ring)
  have hi := fourInt.sub ((pairInt c d).const_mul (inner ℝ a b))
  simp only [Pi.sub_def] at hi
  have hj := hi.sub ((pairInt a b).const_mul (inner ℝ c d))
  simp only [Pi.sub_def] at hj
  rw [L2.inner_def, he, integral_add hj (integrable_const (inner ℝ a b * inner ℝ c d)),
    integral_sub hi ((pairInt a b).const_mul _), integral_sub fourInt ((pairInt c d).const_mul _)]
  simp only [X, integral_const_mul, W.secondMoment, W.mixedFourthMoment, integral_const,
    probReal_univ, one_smul]
  ring

theorem wickPair_norm_sq_unit (h k : spectralSpace H) (hh : ‖h‖ = 1) (hk : ‖k‖ = 1) :
    ‖wickPairVector W h k‖^2 = 1 + (inner ℝ h k)^2 := by
  rw [← real_inner_self_eq_norm_sq, wickPair_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hh, hk, real_inner_comm k h]
  ring

end WXZ
