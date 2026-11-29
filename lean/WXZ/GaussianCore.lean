import WXZ.RandomField
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Topology.Algebra.Module.LinearPMap

/-! The polynomial tests in Definition 2.3 are continuous functionals on the
two ambient Hilbert spaces. Their common solution set is closed. This gives
the closed-graph step used to pass to the limit in the mild equation.
Existence of the operator is reduced to totality of the noise polynomials. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}

namespace SpatialGaussianField

variable (W : SpatialGaussianField H P)

/-- Every finite product of coordinates, including a product with repeated
directions, belongs to all finite Gaussian Lᵖ spaces. -/
theorem monomial_memLp {ι : Type*} (s : Finset ι) (h : ι → spectralSpace H)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω => ∏ i ∈ s, W.sample (h i) ω) p P := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simpa using (memLp_const (p := p) (μ := P) (1 : ℝ))
  | @insert i s hi ih =>
    have hp' : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
    let : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    simpa only [Finset.prod_insert hi] using
      ((W.gaussian.hasGaussianLaw_eval (h i)).memLp hp').fun_mul (ih hp')

/-- The unnormalized monomial cylinder as a vector in L². -/
def monomial {n : ℕ} (h : Fin n → spectralSpace H) : Lp ℝ 2 P :=
  (W.monomial_memLp Finset.univ h (p := 2) (by norm_num)).toLp _

theorem monomial_ae {n : ℕ} (h : Fin n → spectralSpace H) :
    (⇑(W.monomial h)) =ᵐ[P] fun ω => ∏ i, W.sample (h i) ω :=
  (W.monomial_memLp Finset.univ h (p := 2) (by norm_num)).coeFn_toLp

/-- The polynomial gradient is square integrable as a random vector in
the completed spectral Hilbert space. -/
theorem monomialGradient_memLp {n : ℕ} (h : Fin n → spectralSpace H) :
    MemLp (fun ω => ∑ i, (∏ j ∈ Finset.univ.erase i, W.sample (h j) ω) • h i) 2 P := by
  refine memLp_finsetSum Finset.univ (f := fun (i : Fin n) (ω : Ω) =>
    (∏ j ∈ Finset.univ.erase i, W.sample (h j) ω) • h i) ?_
  intro i _
  exact (ContinuousLinearMap.toSpanSingleton ℝ (h i)).comp_memLp'
    (W.monomial_memLp (Finset.univ.erase i) h (by norm_num))

def monomialGradient {n : ℕ} (h : Fin n → spectralSpace H) : Lp (spectralSpace H) 2 P :=
  (W.monomialGradient_memLp h).toLp _

private theorem monomialGradient_ae {n : ℕ} (h : Fin n → spectralSpace H) :
    (⇑(W.monomialGradient h)) =ᵐ[P]
      fun ω => ∑ i, (∏ j ∈ Finset.univ.erase i, W.sample (h j) ω) • h i :=
  (W.monomialGradient_memLp h).coeFn_toLp

end SpatialGaussianField

variable {W : SpatialGaussianField H P}

/-- Integral polynomial duality can be tested by continuous scalar products.
Both integrability assertions in the integral version follow from L². -/
theorem polynomialDuality_iff_inner (v : Lp (spectralSpace H) 2 P) (z : Lp ℝ 2 P) :
    PolynomialDuality W v z ↔ ∀ (n : ℕ) (h : Fin n → spectralSpace H),
      inner ℝ z (W.monomial h) = inner ℝ (W.monomialGradient h) v := by
  unfold PolynomialDuality
  apply forall_congr'
  intro n
  apply forall_congr'
  intro h
  dsimp only
  have hleft : (fun ω => inner ℝ (z ω) (W.monomial h ω)) =ᵐ[P]
      fun ω => z ω * ∏ i, W.sample (h i) ω := by
    filter_upwards [W.monomial_ae h] with ω hω
    rw [Real.inner_apply, hω]
  have hright : (fun ω => inner ℝ (W.monomialGradient h ω) (v ω)) =ᵐ[P]
      fun ω => ∑ i, (∏ j ∈ Finset.univ.erase i, W.sample (h j) ω) * inner ℝ (h i) (v ω) := by
    filter_upwards [W.monomialGradient_ae h] with ω hω
    rw [hω, sum_inner]
    simp [real_inner_smul_left]
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hleft, integral_congr_ae hright]
  exact ⟨fun htest => htest.2.2, fun heq =>
    ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr hleft,
      (L2.integrable_inner (𝕜 := ℝ) _ _).congr hright, heq⟩⟩

/-- The observable graph given by the moment tests is defined independently
of whether a divergence has already been constructed. -/
def polynomialGraph (W : SpatialGaussianField H P) :
    Submodule ℝ (Lp (spectralSpace H) 2 P × Lp ℝ 2 P) where
  carrier := {x | x.1 ∈ lpMeas (spectralSpace H) ℝ W.noiseSigma 2 P ∧
    x.2 ∈ lpMeas ℝ ℝ W.noiseSigma 2 P ∧
    ∀ (n : ℕ) (h : Fin n → spectralSpace H),
      inner ℝ x.2 (W.monomial h) = inner ℝ (W.monomialGradient h) x.1}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
  add_mem' {x y} hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,
    Submodule.add_mem _ hx.2.1 hy.2.1, fun n h => by
      simp only [Prod.snd_add, Prod.fst_add, inner_add_left, inner_add_right, hx.2.2 n h, hy.2.2 n h]⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1,
    Submodule.smul_mem _ c hx.2.1, fun n h => by
      change inner ℝ (c • x.2) _ = inner ℝ _ (c • x.1)
      rw [real_inner_smul_left, real_inner_smul_right, hx.2.2 n h]⟩

theorem mem_polynomialGraph (v : Lp (spectralSpace H) 2 P) (z : Lp ℝ 2 P) :
    (v, z) ∈ polynomialGraph W ↔ NoiseObservable W v ∧ NoiseObservable W z ∧
      PolynomialDuality W v z := by
  rw [polynomialDuality_iff_inner]
  rfl

theorem isClosed_polynomialGraph (W : SpatialGaussianField H P) :
    IsClosed (polynomialGraph W : Set (Lp (spectralSpace H) 2 P × Lp ℝ 2 P)) := by
  have h₁ : IsClosed {v : Lp (spectralSpace H) 2 P | NoiseObservable W v} :=
    isClosed_aestronglyMeasurable W.noiseSigma_le
  have h₂ : IsClosed {z : Lp ℝ 2 P | NoiseObservable W z} :=
    isClosed_aestronglyMeasurable W.noiseSigma_le
  have htest : IsClosed {x : Lp (spectralSpace H) 2 P × Lp ℝ 2 P |
      ∀ (n : ℕ) (h : Fin n → spectralSpace H),
        inner ℝ x.2 (W.monomial h) = inner ℝ (W.monomialGradient h) x.1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun h => isClosed_eq
      (continuous_snd.inner continuous_const) (continuous_const.inner continuous_fst)
  exact (h₁.preimage continuous_fst).inter ((h₂.preimage continuous_snd).inter htest)

/-- Any divergence with the stated adjoint graph is a closed operator in
the ambient Hilbert spaces, including when Ω carries extra randomness. -/
theorem GaussianDivergence.isClosed (δ : GaussianDivergence W) : δ.operator.IsClosed := by
  unfold LinearPMap.IsClosed
  have heq : δ.operator.graph = polynomialGraph W := by
    ext ⟨v, z⟩
    rw [LinearPMap.mem_graph_iff, mem_polynomialGraph, ← δ.graph_iff]
    constructor
    · rintro ⟨⟨_, hv⟩, rfl, heq⟩
      exact ⟨hv, heq⟩
    · rintro ⟨hv, heq⟩
      exact ⟨⟨_, hv⟩, rfl, heq⟩
  rw [heq]
  exact isClosed_polynomialGraph W

/-- Totality of noise polynomials on their generated σ-algebra implies that
the polynomial adjoint relation is single valued. Its actual domain and
action then follow from the linear graph construction. -/
def GaussianDivergence.of_polynomial_totality
    (total : ∀ z : Lp ℝ 2 P, NoiseObservable W z →
      (∀ (n : ℕ) (h : Fin n → spectralSpace H), inner ℝ z (W.monomial h) = 0) → z = 0) :
    GaussianDivergence W where
  operator := (polynomialGraph W).toLinearPMap
  graph_iff v z := by
    have vertical (x : Lp (spectralSpace H) 2 P × Lp ℝ 2 P)
        (hx : x ∈ polynomialGraph W) (hzero : x.1 = 0) : x.2 = 0 := by
      exact total x.2 hx.2.1 fun n h => by simpa only [hzero, inner_zero_right] using hx.2.2 n h
    rw [← mem_polynomialGraph]
    conv_rhs => rw [← Submodule.toLinearPMap_graph_eq _ vertical, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨hv, heq⟩
      exact ⟨⟨_, hv⟩, rfl, heq⟩
    · rintro ⟨⟨_, hv⟩, rfl, heq⟩
      exact ⟨hv, heq⟩

end WXZ
