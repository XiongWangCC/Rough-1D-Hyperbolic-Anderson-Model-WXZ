import WXZ.RandomField

/-! Low-order consequences of the Gaussian adjoint identity used to
identify chaos coefficients of any mild solution. -/

open MeasureTheory
open scoped ENNReal

namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
variable {W : SpatialGaussianField H P}

/-- The constant cylinder test is the mean-zero property of the divergence. -/
theorem PolynomialDuality.centered {v : Lp (spectralSpace H) 2 P} {z : Lp ℝ 2 P}
    (h : PolynomialDuality W v z) :
    Integrable (fun ω => z ω) P ∧ (∫ ω, z ω ∂P) = 0 := by
  have h0 := h 0 (fun i => Fin.elim0 i)
  simpa using h0

/-- Testing with a degree-one monomial extracts the first Gaussian coefficient. -/
theorem PolynomialDuality.first {v : Lp (spectralSpace H) 2 P} {z : Lp ℝ 2 P}
    (hd : PolynomialDuality W v z) (h : spectralSpace H) :
    (∫ ω, z ω * W.sample h ω ∂P) = ∫ ω, inner ℝ h (v ω) ∂P := by
  simpa using (hd 1 (fun _ => h)).2.2

/-- WXZ, remark after Definition 2.3: every admissible solution has mean one. -/
theorem IsSkorokhodSolutionOn.expectation_eq_one [IsProbabilityMeasure P]
    {T : ℝ≥0∞} {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) {t x : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) : (∫ ω, u.sample t x ω ∂P) = 1 := by
  obtain ⟨v, _, hdual⟩ := hu.polynomial_test (x := x) ht hT
  obtain ⟨hint, hzero⟩ := hdual.centered
  have hu_rep : (fun ω => (u.value t x) ω) =ᵐ[P] u.sample t x :=
    (u.memLp t x).coeFn_toLp
  have h1 : (fun ω => (unitField P) ω) =ᵐ[P] fun _ => (1 : ℝ) :=
    (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp
  have hrep : u.sample t x =ᵐ[P] fun ω => (u.value t x - unitField P) ω + 1 := by
    filter_upwards [hu_rep, h1, Lp.coeFn_sub (u.value t x) (unitField P)] with ω hv hc hd
    change (u.value t x - unitField P) ω = (u.value t x) ω - (unitField P) ω at hd
    rw [hd, hc, hv]
    ring
  rw [integral_congr_ae hrep, integral_add hint (integrable_const _), hzero]
  simp

/-- Mixed quadratic testing of the mild equation for any candidate solution.
Both terms come from differentiating the two Gaussian coordinates. -/
theorem IsSkorokhodSolutionOn.quadratic_test [IsProbabilityMeasure P]
    {T : ℝ≥0∞} {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) {t x : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    ∃ v : Lp (spectralSpace H) 2 P, RepresentsConvolution (physicalConvolution u t x) v ∧
      ∀ h k : spectralSpace H,
        (∫ ω, (u.value t x - unitField P) ω * (W.sample h ω * W.sample k ω) ∂P) =
        ∫ ω, W.sample k ω * inner ℝ h (v ω) + W.sample h ω * inner ℝ k (v ω) ∂P := by
  obtain ⟨v, hv, hd⟩ := hu.polynomial_test (x := x) ht hT
  refine ⟨v, hv, fun h k => ?_⟩
  have erase_one : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  simpa [Fin.prod_univ_two, Fin.sum_univ_two,
    Finset.univ_fin2, erase_one] using (hd 2 ![h,k]).2.2

/-- Subtracting the covariance gives the second Wick polynomial. The
constant term vanishes against the centered divergence output. -/
theorem PolynomialDuality.wickPair {v : Lp (spectralSpace H) 2 P} {z : Lp ℝ 2 P}
    (hd : PolynomialDuality W v z) (h k : spectralSpace H) :
    (∫ ω, z ω * (W.sample h ω * W.sample k ω - inner ℝ h k) ∂P) =
      ∫ ω, W.sample k ω * inner ℝ h (v ω) + W.sample h ω * inner ℝ k (v ω) ∂P := by
  have erase_one : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have htest := hd 2 ![h,k]
  simp [Finset.univ_fin2, erase_one] at htest
  simp_rw [mul_sub]
  rw [integral_sub htest.1 (hd.centered.1.mul_const _), integral_mul_const,
    hd.centered.2, zero_mul, sub_zero]
  exact htest.2.2

theorem IsSkorokhodSolutionOn.secondWick_test [IsProbabilityMeasure P]
    {T : ℝ≥0∞} {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) {t x : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    ∃ v : Lp (spectralSpace H) 2 P, RepresentsConvolution (physicalConvolution u t x) v ∧
      ∀ h k : spectralSpace H,
        (∫ ω, (u.value t x - unitField P) ω *
          (W.sample h ω * W.sample k ω - inner ℝ h k) ∂P) =
        ∫ ω, W.sample k ω * inner ℝ h (v ω) + W.sample h ω * inner ℝ k (v ω) ∂P := by
  obtain ⟨v, hv, hd⟩ := hu.polynomial_test (x := x) ht hT
  exact ⟨v, hv, hd.wickPair⟩

end WXZ
