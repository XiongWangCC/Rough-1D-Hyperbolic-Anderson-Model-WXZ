import WXZ.HilbertChaos
import WXZ.PartialSpectralPower

/-! Partially symmetric spectral kernels for spectral-space-valued observables.
The first `n` spectral coordinates belong to the scalar chaos, and the last
coordinate is the output direction. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace WXZ
variable {cap : ℝ}

variable {H : ℝ} {n : ℕ}

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P)

-- Make the inherited instances available without unfolding three nested closed subspaces.
local instance vectorChaosInnerProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    InnerProductSpace ℝ (vectorHomogeneousChaos W E n) := by infer_instance
local instance vectorChaosContinuousAdd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    ContinuousAdd (vectorHomogeneousChaos W E n) :=
  @IsTopologicalAddGroup.toContinuousAdd _ _ _ (Submodule.isTopologicalAddGroup _)
local instance vectorChaosInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    Inner ℝ (vectorHomogeneousChaos W E n) :=
  @InnerProductSpace.toInner ℝ _ _ _ (vectorChaosInnerProduct W n)

private def vectorGenerator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (p : spectralSpace H × E) : vectorHomogeneousChaos W E n :=
  ⟨vectorWickPower W n p, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p,rfl⟩)⟩

private theorem vectorGenerator_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (Submodule.span ℝ (Set.range (vectorGenerator W (E := E) n))).topologicalClosure = ⊤ := by
  apply top_unique
  intro x _
  apply closure_subtype.mpr
  change x.val ∈ closure (((Submodule.span ℝ (Set.range (vectorGenerator W (E := E) n))).map
    (vectorHomogeneousChaos W E n).subtype : Submodule ℝ _) : Set _)
  rw [Submodule.map_span, ← Set.range_comp]
  exact x.property

private theorem normalizedVector_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (p q : spectralSpace H × E) :
    inner ℝ ((Real.sqrt (n.factorial : ℝ))⁻¹ • vectorGenerator W n p)
      ((Real.sqrt (n.factorial : ℝ))⁻¹ • vectorGenerator W n q) =
      (inner ℝ p.1 q.1)^n * inner ℝ p.2 q.2 := by
  rcases p with ⟨h,u⟩
  rcases q with ⟨k,v⟩
  change inner ℝ ((Real.sqrt (n.factorial : ℝ))⁻¹ • (vectorWickPower W n (h,u)).val)
    ((Real.sqrt (n.factorial : ℝ))⁻¹ • (vectorWickPower W n (k,v)).val) = _
  rw [real_inner_smul_left, real_inner_smul_right]
  have hw := inner_vectorWickPower W n n h k u v
  change inner ℝ (vectorWickPower W n (h,u)).val (vectorWickPower W n (k,v)).val = _ at hw
  rw [hw, ite_eq_left rfl]
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]
  rw [Real.sq_sqrt hp.le]

private theorem exists_gram_equiv {ι A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (a : ι → A) (b : ι → B) (ha : (Submodule.span ℝ (Set.range a)).topologicalClosure = ⊤)
    (hb : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤)
    (c : ℝ) (hc : c ≠ 0) (hg : ∀ p q, inner ℝ (c⁻¹ • b p) (c⁻¹ • b q) = inner ℝ (a p) (a q)) :
    ∃ U : A ≃ₗᵢ[ℝ] B, ∀ p, U (a p) = c⁻¹ • b p := by
  let g := fun p => c⁻¹ • b p
  let X := Finsupp.linearCombination ℝ a
  let Y := Finsupp.linearCombination ℝ g
  have hx : DenseRange X := by
    change Dense (LinearMap.range X : Set A)
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    simpa only [X, Finsupp.range_linearCombination] using ha
  have hn (x : ι →₀ ℝ) : ‖Y x‖ = ‖X x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← real_inner_self_eq_norm_sq, Y, X, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    simp_rw [show ∀ p q, inner ℝ (g p) (g q) = inner ℝ (a p) (a q) from hg]
  let U := Y.extendOfIsometry hx hn
  have hU (p : ι) : U (a p) = c⁻¹ • b p := by
    simpa [U, Y, X, g] using (LinearMap.extendOfIsometry_eq (f := Y) hx hn (Finsupp.single p 1))
  have hr : (Submodule.span ℝ (Set.range b)).topologicalClosure ≤ LinearMap.range U.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      refine ⟨c • a p, ?_⟩
      change U (_ • _) = _
      rw [map_smul, hU, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · exact U.isometry.isUniformInducing.isComplete_range.isClosed
  rw [hb] at hr
  exact ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.mp (top_unique hr)), hU⟩

private theorem exists_vectorSpectralEquiv (hH : H < cap) (n : ℕ) :
    ∃ U : partialSpectralPower H n ≃ₗᵢ[ℝ] vectorHomogeneousChaos W (spectralSpace H) n,
      ∀ p, U (partialSpectralGenerator n p) = (Real.sqrt (n.factorial : ℝ))⁻¹ • vectorGenerator W n p := by
  refine exists_gram_equiv (A := ↥(partialSpectralPower H n)) (B := ↥(vectorHomogeneousChaos W (spectralSpace H) n))
    (partialSpectralGenerator n) (vectorGenerator W n) partialSpectralGenerator_dense (vectorGenerator_dense W)
    (Real.sqrt (n.factorial : ℝ)) (by positivity) ?_
  intro p q
  exact (normalizedVector_gram W n p q).trans (partialSpectralGenerator_inner hH n p q).symm

/-- Unit-normalized identification of physical spectral coefficients and the
random Hilbert-valued homogeneous chaos. -/
def vectorSpectralEquiv (hH : H < cap) (n : ℕ) :
    partialSpectralPower H n ≃ₗᵢ[ℝ] vectorHomogeneousChaos W (spectralSpace H) n :=
  (exists_vectorSpectralEquiv W hH n).choose

/-- Spectral-space-valued multiple integral with the manuscript's normalization. -/
def vectorSpectralIntegral (hH : H < cap) (n : ℕ) :
    partialSpectralPower H n →L[ℝ] ObservableL2 W (spectralSpace H) :=
  Real.sqrt (n.factorial : ℝ) • ((vectorHomogeneousChaos W (spectralSpace H) n).subtypeL.comp
    (vectorSpectralEquiv W hH n).toLinearIsometry.toContinuousLinearMap)

/-- On pure kernels the integral is the scalar Wick power times the free output direction. -/
theorem vectorSpectralIntegral_generator (hH : H < cap) (n : ℕ) (h u : spectralSpace H) :
    vectorSpectralIntegral W hH n (partialSpectralGenerator n (h,u)) = vectorWickPower W n (h,u) := by
  have hgen := (exists_vectorSpectralEquiv W hH n).choose_spec (h,u)
  have hp : 0 < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  change Real.sqrt _ • ((vectorSpectralEquiv W hH n (partialSpectralGenerator n (h,u))).val) = _
  rw [show vectorSpectralEquiv W hH n (partialSpectralGenerator n (h,u)) = _ from hgen]
  change Real.sqrt _ • ((Real.sqrt (n.factorial : ℝ))⁻¹ • vectorWickPower W n (h,u)) = _
  rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private theorem inner_scaled_factorial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (x y : E) : inner ℝ (Real.sqrt (n.factorial : ℝ) • x) (Real.sqrt (n.factorial : ℝ) • y) =
      (n.factorial : ℝ) * inner ℝ x y := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

theorem vectorSpectralIntegral_inner (hH : H < cap) (n : ℕ) (f g : partialSpectralPower H n) :
    inner ℝ (vectorSpectralIntegral W hH n f) (vectorSpectralIntegral W hH n g) =
      (n.factorial : ℝ) * inner ℝ f g := by
  let U := vectorSpectralEquiv W hH n
  have hg : inner ℝ (U f).val.val (U g).val.val = inner ℝ f g := U.inner_map_map f g
  exact (inner_scaled_factorial (E := Lp (spectralSpace H) 2 P) n (U f).val.val (U g).val.val).trans
    (congrArg (fun t : ℝ => (n.factorial : ℝ) * t) hg)

private theorem inner_scaled_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : ℝ) (u v : E) (h : inner ℝ u v = 0) : inner ℝ (c • u) (d • v) = 0 := by
  rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

theorem vectorSpectralIntegral_cross_inner (hH : H < cap) {m n : ℕ} (hmn : m ≠ n)
    (f : partialSpectralPower H m) (g : partialSpectralPower H n) :
    inner ℝ (vectorSpectralIntegral W hH m f) (vectorSpectralIntegral W hH n g) = 0 :=
  inner_scaled_zero _ _ ((vectorSpectralEquiv W hH m f).val) ((vectorSpectralEquiv W hH n g).val)
    (vectorHomogeneousChaos_orthogonal W hmn (vectorSpectralEquiv W hH m f) (vectorSpectralEquiv W hH n g))

/-- The n-th deterministic kernel of a spectral-space-valued noise observable,
as a continuous linear function of that observable. -/
def vectorSpectralCoefficient (hH : H < cap) (n : ℕ) :
    ObservableL2 W (spectralSpace H) →L[ℝ] partialSpectralPower H n :=
  (Real.sqrt (n.factorial : ℝ))⁻¹ • (vectorSpectralEquiv W hH n).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lp.evalCLM ℝ (fun j => ↥(vectorHomogeneousChaos W (spectralSpace H) j)) 2 n).comp
      (vectorChaosComponents W (E := spectralSpace H)).toLinearIsometry.toContinuousLinearMap)

private theorem scaled_inverse_cancel {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) (c : ℝ) (hc : c ≠ 0) (x : B) :
    c • e (c⁻¹ • e.symm x) = x := by rw [map_smul, e.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem vectorSpectralIntegral_coefficient (hH : H < cap) (n : ℕ) (X : ObservableL2 W (spectralSpace H)) :
    vectorSpectralIntegral W hH n (vectorSpectralCoefficient W hH n X) = (vectorChaosComponents W X n).val := by
  let e := vectorSpectralEquiv W hH n
  let c := Real.sqrt (n.factorial : ℝ)
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (show (0 : ℝ) < n.factorial by positivity)).ne'
  exact congrArg Subtype.val (scaled_inverse_cancel (A := ↥(partialSpectralPower H n))
    (B := ↥(vectorHomogeneousChaos W (spectralSpace H) n)) e c hc (vectorChaosComponents W X n))

private theorem squared_norm_from_inner {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (u : A) (v : B) (c : ℝ)
    (h : inner ℝ u u = c * inner ℝ v v) : ‖u‖^2 = c * ‖v‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using h

theorem vectorSpectralIntegral_norm_sq (hH : H < cap) (n : ℕ) (f : partialSpectralPower H n) :
    ‖vectorSpectralIntegral W hH n f‖^2 = (n.factorial : ℝ) * ‖f‖^2 :=
  squared_norm_from_inner (A := ↥(ObservableL2 W (spectralSpace H))) (B := ↥(partialSpectralPower H n))
    (vectorSpectralIntegral W hH n f) f _ (vectorSpectralIntegral_inner W hH n f f)

/-- Spectral reconstruction and factorial Parseval for all vector-valued observables. -/
theorem vectorSpectralCoefficient_expansion (hH : H < cap) (X : ObservableL2 W (spectralSpace H)) :
    HasSum (fun n => vectorSpectralIntegral W hH n (vectorSpectralCoefficient W hH n X)) X ∧
    HasSum (fun n => (n.factorial : ℝ) * ‖vectorSpectralCoefficient W hH n X‖^2) (‖X‖^2) := by
  constructor
  · simpa only [vectorSpectralIntegral_coefficient] using vectorChaosComponents_hasSum W X
  · convert vectorChaosComponents_parseval W X using 2 with n
    calc
      _ = ‖vectorSpectralIntegral W hH n (vectorSpectralCoefficient W hH n X)‖^2 :=
        (vectorSpectralIntegral_norm_sq W hH n (vectorSpectralCoefficient W hH n X)).symm
      _ = _ := congrArg (fun y : ObservableL2 W (spectralSpace H) => ‖y‖^2)
        (vectorSpectralIntegral_coefficient W hH n X)

end Integral
end WXZ
