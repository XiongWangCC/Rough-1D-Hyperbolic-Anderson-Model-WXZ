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

end WXZ
