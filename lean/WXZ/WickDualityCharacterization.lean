import WXZ.WickDirectionalDuality
import WXZ.SymmetricTensorAverage

/-! Characterize the divergence graph by tests against the constant and all
one-direction Wick powers. Polarization also recovers their mixed gradients. -/
noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal

namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} {W : SpatialGaussianField H P} {v : Lp (spectralSpace H) 2 P} {z : Lp ℝ 2 P}

/-- The constant test and the positive-degree directional Wick tests. -/
def WickDirectionalDuality (W : SpatialGaussianField H P)
    (v : Lp (spectralSpace H) 2 P) (z : Lp ℝ 2 P) : Prop :=
  (∫ ω, z ω ∂P) = 0 ∧ ∀ (h : spectralSpace H) (n : ℕ),
    (∫ ω, z ω * wickPower W h (n+1) ω ∂P) =
      (n+1 : ℕ) * ∫ ω, wickPower W h n ω * inner ℝ h (v ω) ∂P

private theorem gaussianPolynomial_memLp (h : spectralSpace H) (p : Polynomial ℝ) :
    MemLp (fun ω => p.eval (W.sample h ω)) 2 P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, Pi.add_def] using hp.add hq
  | monomial n a =>
    simpa [eval_monomial] using
      (W.monomial_memLp Finset.univ (fun _ : Fin n => h) (p := 2) (by norm_num)).const_mul a

private def gaussianPolynomialPair (h : spectralSpace H) {g : Ω → ℝ} (hg : MemLp g 2 P) :
    Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ ω, p.eval (W.sample h ω) * g ω ∂P
  map_add' p q := by
    simp only [eval_add, add_mul]
    exact integral_add ((gaussianPolynomial_memLp h p).integrable_mul hg)
      ((gaussianPolynomial_memLp h q).integrable_mul hg)
  map_smul' c p := by simp [smul_eq_C_mul, mul_assoc, integral_const_mul]

omit [IsProbabilityMeasure P] in
private theorem directional_memLp (v : Lp (spectralSpace H) 2 P) (h : spectralSpace H) :
    MemLp (fun ω => inner ℝ h (v ω)) 2 P :=
  (innerSL ℝ h).comp_memLp' (Lp.memLp v)

private theorem power_of_hermite_annihilator (A : Polynomial ℝ →ₗ[ℝ] ℝ) (a : ℝ)
    (hA : ∀ n, A (Hermite.varianceHermite a n) = 0) (n : ℕ) : A (X^n) = 0 := by
  have key (k m : ℕ) : A (X^k * Hermite.varianceHermite a m) = 0 := by
    induction k generalizing m with
    | zero => simpa using hA m
    | succ k ih =>
      have hr : X * Hermite.varianceHermite a m =
          Hermite.varianceHermite a (m+1) + (a*m) • Hermite.varianceHermite a (m-1) := by
        rw [Hermite.varianceHermite_succ a m, smul_eq_C_mul, sub_add_cancel]
      rw [pow_succ, mul_assoc, hr, mul_add, mul_smul_comm, map_add, map_smul, ih, ih]
      simp
  simpa [Hermite.varianceHermite] using key n 0

private theorem WickDirectionalDuality.power (hd : WickDirectionalDuality W v z)
    (h : spectralSpace H) (n : ℕ) :
    (∫ ω, W.sample h ω ^ n * z ω ∂P) =
      ∫ ω, (n:ℝ) * W.sample h ω ^ (n-1) * inner ℝ h (v ω) ∂P := by
  let L := gaussianPolynomialPair (W := W) h (Lp.memLp z)
  let R := gaussianPolynomialPair (W := W) h (directional_memLp v h)
  let A := L - R.comp Polynomial.derivative
  have ha (m : ℕ) : A (Hermite.varianceHermite (‖h‖^2) m) = 0 := by
    cases m with
    | zero => simp [A, L, R, gaussianPolynomialPair, Hermite.varianceHermite, hd.1]
    | succ k =>
      apply sub_eq_zero.mpr
      change (∫ ω, wickPower W h (k+1) ω * z ω ∂P) = _
      simpa [R, gaussianPolynomialPair, Hermite.derivative_varianceHermite, wickPower,
        mul_assoc, integral_const_mul, mul_comm (z _)] using hd.2 h k
  have he := power_of_hermite_annihilator A (‖h‖^2) ha n
  simpa [A, L, R, gaussianPolynomialPair, Polynomial.derivative_pow, sub_eq_zero] using he

private def polarizationSign {n : ℕ} (s : Finset (Fin n)) : ℝ := (-1 : ℝ)^s.card

private theorem product_polarization {n : ℕ} (a : Fin n → ℝ) :
    (n.factorial : ℝ) * ∏ i, a i =
      ∑ s : Finset (Fin n), polarizationSign s * (∑ j ∈ sᶜ, a j)^n := by
  have h := perm_sum_prod_polarization (fun _ j => (a j : ℂ))
  have ep (σ : Equiv.Perm (Fin n)) : (∏ i, (a (σ i) : ℂ)) = ∏ i, (a i : ℂ) :=
    Equiv.prod_comp σ (fun j => (a j : ℂ))
  simp_rw [ep] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, zsmul_eq_mul, Finset.prod_const, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at h
  unfold polarizationSign
  exact_mod_cast h

private theorem gradient_polarization {n : ℕ} (a b : Fin n → ℝ) :
    (n.factorial : ℝ) * ∑ i, (∏ j ∈ Finset.univ.erase i, a j) * b i =
      ∑ s : Finset (Fin n), polarizationSign s *
        ((n:ℝ) * (∑ j ∈ sᶜ, a j)^(n-1) * ∑ j ∈ sᶜ, b j) := by
  let p (i : Fin n) := C (a i) + C (b i) * X
  have he : C (n.factorial : ℝ) * ∏ i, p i =
      ∑ s : Finset (Fin n), C (polarizationSign s) * (∑ j ∈ sᶜ, p j)^n := by
    apply Polynomial.funext
    intro t
    simpa only [eval_mul, eval_C, eval_prod, eval_finsetSum, eval_pow] using
      product_polarization (fun i => (p i).eval t)
  have hd := congrArg (fun q : Polynomial ℝ => q.derivative.eval 0) he
  simpa [p, Polynomial.derivative_prod_finset, Polynomial.derivative_pow,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, mul_assoc] using hd

omit [IsProbabilityMeasure P] in
private theorem sample_sum_ae {n : ℕ} (h : Fin n → spectralSpace H) (s : Finset (Fin n)) :
    W.sample (∑ j ∈ s, h j) =ᵐ[P] fun ω => ∑ j ∈ s, W.sample (h j) ω := by
  have he := W.realizes (∑ j ∈ s, h j)
  rw [map_sum] at he
  refine he.trans ((Lp.coeFn_fun_finsetSum _ _).trans ?_)
  filter_upwards [ae_all_iff.2 (fun i => W.realizes (h i))] with ω hh
  exact Finset.sum_congr rfl (fun i _ => (hh i).symm)

private theorem gaussianPower_memLp (h : spectralSpace H) (n : ℕ) :
    MemLp (fun ω => W.sample h ω ^ n) 2 P := by
  simpa using gaussianPolynomial_memLp (W := W) h (X^n)

/-- The diagonal Wick identities give every mixed monomial test of the
Malliavin adjoint, including the existence of both Bochner integrals. -/
theorem WickDirectionalDuality.polynomialDuality (hd : WickDirectionalDuality W v z) :
    PolynomialDuality W v z := by
  classical
  intro n h
  let d (s : Finset (Fin n)) := ∑ j ∈ sᶜ, h j
  let L := fun ω => z ω * ∏ i, W.sample (h i) ω
  let R := fun ω => ∑ i, (∏ j ∈ Finset.univ.erase i, W.sample (h j) ω) * inner ℝ (h i) (v ω)
  let A (s : Finset (Fin n)) (ω : Ω) := W.sample (d s) ω ^ n * z ω
  let B (s : Finset (Fin n)) (ω : Ω) := (n:ℝ) * W.sample (d s) ω ^ (n-1) * inner ℝ (d s) (v ω)
  have hA (s : Finset (Fin n)) : Integrable (A s) P :=
    (gaussianPower_memLp (d s) n).integrable_mul (Lp.memLp z)
  have hB (s : Finset (Fin n)) : Integrable (B s) P := by
    simpa only [B, mul_assoc, Pi.mul_apply] using
      ((gaussianPower_memLp (W := W) (d s) (n-1)).integrable_mul (directional_memLp v (d s))).const_mul (n:ℝ)
  have ha (s : Finset (Fin n)) : W.sample (d s) =ᵐ[P] fun ω => ∑ j ∈ sᶜ, W.sample (h j) ω :=
    sample_sum_ae h sᶜ
  have hl : (fun ω => (n.factorial : ℝ) * L ω) =ᵐ[P] fun ω => ∑ s, polarizationSign s * A s ω := by
    filter_upwards [ae_all_iff.2 ha] with ω hh
    simp only [L, A, hh, ← mul_assoc, ← Finset.sum_mul]
    rw [← product_polarization]
    ring
  have hr : (fun ω => (n.factorial : ℝ) * R ω) =ᵐ[P] fun ω => ∑ s, polarizationSign s * B s ω := by
    filter_upwards [ae_all_iff.2 ha] with ω hh
    simpa only [R, B, hh, d, sum_inner] using
      gradient_polarization (fun j => W.sample (h j) ω) (fun j => inner ℝ (h j) (v ω))
  refine ⟨(Lp.memLp z).integrable_mul (W.monomial_memLp Finset.univ h (p := 2) (by norm_num)),
    integrable_finsetSum _ (fun i _ => (W.monomial_memLp (Finset.univ.erase i) h (p := 2) (by norm_num)).integrable_mul
      (directional_memLp v (h i))), ?_⟩
  change (∫ ω, L ω ∂P) = ∫ ω, R ω ∂P
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)
  rw [← integral_const_mul, ← integral_const_mul, integral_congr_ae hl, integral_congr_ae hr,
    integral_finsetSum _ (fun s _ => (hA s).const_mul (polarizationSign s)),
    integral_finsetSum _ (fun s _ => (hB s).const_mul (polarizationSign s))]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_const_mul, integral_const_mul, show (∫ ω, A s ω ∂P) = ∫ ω, B s ω ∂P from hd.power (d s) n]

theorem polynomialDuality_iff_wickDirectionalDuality :
    PolynomialDuality W v z ↔ WickDirectionalDuality W v z :=
  ⟨fun h => ⟨h.centered.2, h.wickPower_succ⟩, WickDirectionalDuality.polynomialDuality⟩

/-- A vector and a scalar belong to the prescribed divergence graph exactly
when both are noise-observable and satisfy the diagonal Wick tests. -/
theorem GaussianDivergence.graph_iff_wickDirectionalDuality (δ : GaussianDivergence W) :
    (∃ hv : v ∈ δ.operator.domain, δ.operator ⟨v, hv⟩ = z) ↔
      NoiseObservable W v ∧ NoiseObservable W z ∧ WickDirectionalDuality W v z := by
  rw [δ.graph_iff, polynomialDuality_iff_wickDirectionalDuality]

end WXZ
