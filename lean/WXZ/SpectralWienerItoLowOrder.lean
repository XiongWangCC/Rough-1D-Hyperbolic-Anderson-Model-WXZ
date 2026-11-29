import WXZ.SpectralTensorPower

/-! Identification of the zeroth, first and second spectral Wiener–Itô integrals
with the constant field, the isonormal noise, and the previously constructed square. -/

noncomputable section
open MeasureTheory UniformSpace
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace WXZ
variable {cap : ℝ}

variable {H : ℝ} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P)

theorem spectralWienerIto_zero_diagonal (hH : H < cap) (f : spectralSpace H) :
    spectralWienerIto W hH 0 (spectralDiagonalTensor 0 f) = unitField P := by
  rw [spectralWienerIto_diagonal]
  apply Lp.ext
  have hc := (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp
  filter_upwards [wickPowerLp_ae W f 0, hc] with ω hf hu
  change (unitField P) ω = 1 at hu
  simp [hf, hu, wickPower, Hermite.varianceHermite]

theorem spectralWienerIto_one_diagonal (hH : H < cap) (f : spectralSpace H) :
    spectralWienerIto W hH 1 (spectralDiagonalTensor 1 f) = W.isometry f := by
  rw [spectralWienerIto_diagonal]
  apply Lp.ext
  filter_upwards [wickPowerLp_ae W f 1, W.realizes f] with ω hf hw
  simp [hf, wickPower, Hermite.varianceHermite, hw]

theorem spectralWienerIto_two_diagonal (hH : H < cap) (f : spectralSpace H) :
    spectralWienerIto W hH 2 (spectralDiagonalTensor 2 f) =
      secondWienerIto W (symmetricHilbertPair (spectralSpace H) f f) := by
  refine (spectralWienerIto_diagonal W hH 2 f).trans (Eq.trans ?_ (secondWienerIto_pair W f f).symm)
  apply Lp.ext
  filter_upwards [wickPowerLp_ae W f 2, wickPairVector_ae (W := W) f f] with ω hf hw
  simp [hf, hw, wickPower, Hermite.varianceHermite]

private theorem diagonal_continuous_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : symmetricSpectralPower H n →L[ℝ] F}
    (h : ∀ f, U (spectralDiagonalTensor n f) = V (spectralDiagonalTensor n f)) : U = V :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    symmetricSpectralPower_dense) (by rintro _ ⟨f, rfl⟩; exact h f)

/-- Degree zero consists of the constants, with scalar one represented by the empty product. -/
theorem spectralWienerIto_zero_equiv (hH : H < cap) :
    ∃ e : symmetricSpectralPower H 0 ≃ₗᵢ[ℝ] ℝ, (∀ h, e (spectralDiagonalTensor 0 h) = 1) ∧
      ∀ f, spectralWienerIto W hH 0 f = e f • unitField P := by
  obtain ⟨u, hu⟩ := exists_symmetricSpectralPower_isometry hH 0 (fun _ => (1 : ℝ))
    (by intros; simp)
  have hsur : Function.Surjective u := fun c => ⟨c • spectralDiagonalTensor 0 0, by simp [hu]⟩
  let e := LinearIsometryEquiv.ofSurjective u hsur
  refine ⟨e, hu, ?_⟩
  have eqn : spectralWienerIto W hH 0 =
      (ContinuousLinearMap.toSpanSingleton ℝ (unitField P)).comp u.toContinuousLinearMap := by
    apply diagonal_continuous_ext
    intro h
    simp [spectralWienerIto_zero_diagonal, hu]
  exact fun f => DFunLike.congr_fun eqn f

/-- Degree one recovers the isonormal isometry on the full noise Hilbert space. -/
theorem spectralWienerIto_one_equiv (hH : H < cap) :
    ∃ e : symmetricSpectralPower H 1 ≃ₗᵢ[ℝ] spectralSpace H,
      (∀ h, e (spectralDiagonalTensor 1 h) = h) ∧
      ∀ f, spectralWienerIto W hH 1 f = W.isometry (e f) := by
  obtain ⟨u, hu⟩ := exists_symmetricSpectralPower_isometry hH 1 id (by intros; simp)
  let e := LinearIsometryEquiv.ofSurjective u (fun c => ⟨spectralDiagonalTensor 1 c, hu c⟩)
  refine ⟨e, hu, ?_⟩
  have eqn : spectralWienerIto W hH 1 = W.isometry.toContinuousLinearMap.comp u.toContinuousLinearMap := by
    apply diagonal_continuous_ext
    intro h
    simp [spectralWienerIto_one_diagonal, hu]
  exact fun f => DFunLike.congr_fun eqn f

section HilbertSquare

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem pair_polarization (h k : K) :
    symmetricHilbertPair K h k = (1/2 : ℝ) •
      (symmetricHilbertPair K (h+k) (h+k) - symmetricHilbertPair K h h - symmetricHilbertPair K k k) := by
  let T := Finsupp.linearCombination ℝ (Function.uncurry (symPairTensor K))
  let hxy (a b : K) : algebraicSymmetricSquare K := T.rangeRestrict (Finsupp.single (a,b) 1)
  have red (a b : K) : symmetricHilbertPair K a b = (hxy a b : Completion (algebraicSymmetricSquare K)) := rfl
  simp only [red, ← Completion.coe_sub, ← Completion.coe_smul]
  apply congrArg (fun y : algebraicSymmetricSquare K => (y : Completion (algebraicSymmetricSquare K)))
  apply Subtype.ext
  change T (Finsupp.single (h,k) 1) = (1/2 : ℝ) • (T (Finsupp.single (h+k,h+k) 1) -
    T (Finsupp.single (h,h) 1) - T (Finsupp.single (k,k) 1))
  simp only [T, Finsupp.linearCombination_single, one_smul, Function.uncurry_apply_pair,
    symPairTensor, TensorProduct.add_tmul, TensorProduct.tmul_add]
  module

private theorem square_diagonal_range {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (u : F →ₗᵢ[ℝ] SymmetricHilbertSquare K)
    (hd : ∀ h : K, symmetricHilbertPair K h h ∈ u.toLinearMap.range) : Function.Surjective u := by
  let S := u.toLinearMap.range
  have hp (h k : K) : symmetricHilbertPair K h k ∈ S := by
    rw [pair_polarization]
    exact S.smul_mem _ (S.sub_mem (S.sub_mem (hd _) (hd _)) (hd _))
  let T := Finsupp.linearCombination ℝ (Function.uncurry (symPairTensor K))
  let A : ((K × K) →₀ ℝ) →ₗ[ℝ] SymmetricHilbertSquare K :=
    (Completion.toComplL : algebraicSymmetricSquare K →L[ℝ] _).toLinearMap.comp T.rangeRestrict
  have hA (x : (K × K) →₀ ℝ) : A x ∈ S := by
    induction x using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using S.zero_mem
    | add x y hx hy => simpa only [map_add] using S.add_mem hx hy
    | single p c =>
      have eqn : A (Finsupp.single p 1) = symmetricHilbertPair K p.1 p.2 := rfl
      rw [show Finsupp.single p c = c • Finsupp.single p 1 by simp, map_smul, eqn]
      exact S.smul_mem _ (hp _ _)
  intro f
  change f ∈ S
  induction f using Completion.induction_on with
  | hp =>
    change IsClosed (Set.range u)
    exact (Isometry.isClosedEmbedding (α := F) (γ := SymmetricHilbertSquare K) u.isometry).isClosed_range
  | ih f =>
    obtain ⟨x, hx⟩ := T.surjective_rangeRestrict f
    exact hx ▸ hA x

end HilbertSquare

private theorem secondWienerIto_inner (f g : SymmetricHilbertSquare (spectralSpace H)) :
    inner ℝ (secondWienerIto W f) (secondWienerIto W g) = 2 * inner ℝ f g := by
  have ha := secondWienerIto_norm_sq W (f + g)
  rw [map_add] at ha
  have ht := norm_add_sq_real (secondWienerIto W f) (secondWienerIto W g)
  have hs := norm_add_sq_real f g
  have hf := secondWienerIto_norm_sq W f
  have hg := secondWienerIto_norm_sq W g
  linarith only [ht, hs, ha, hf, hg]

set_option maxHeartbeats 2000000 in
/-- The order-two construction intertwines the complete diagonal-power model and
the existing completed symmetric Hilbert square used in the obstruction argument. -/
theorem spectralWienerIto_two_compat (hH : H < cap) :
    ∃ e : symmetricSpectralPower H 2 ≃ₗᵢ[ℝ] SymmetricHilbertSquare (spectralSpace H),
      (∀ h, e (spectralDiagonalTensor 2 h) = symmetricHilbertPair (spectralSpace H) h h) ∧
      ∀ f, spectralWienerIto W hH 2 f = secondWienerIto W (e f) := by
  let d (h : spectralSpace H) := symmetricHilbertPair (spectralSpace H) h h
  have hd (f g : spectralSpace H) : inner ℝ (d f) (d g) = (inner ℝ f g)^2 := by
    have ha := secondWienerIto_inner W (d f) (d g)
    have hf : secondWienerIto W (d f) = wickPairVector W f f := secondWienerIto_pair W f f
    have hg : secondWienerIto W (d g) = wickPairVector W g g := secondWienerIto_pair W g g
    have eqn := ha.symm.trans ((congrArg₂ (inner ℝ) hf hg).trans (wickPair_inner W f f g g))
    nlinarith only [eqn]
  obtain ⟨u, hu⟩ := exists_symmetricSpectralPower_isometry hH 2 d hd
  have hsur := square_diagonal_range (spectralSpace H) u (fun h => ⟨spectralDiagonalTensor 2 h, hu h⟩)
  let e := LinearIsometryEquiv.ofSurjective u hsur
  refine ⟨e, hu, ?_⟩
  have eqn : spectralWienerIto W hH 2 = (secondWienerIto W).comp u.toContinuousLinearMap := by
    apply diagonal_continuous_ext
    intro h
    exact (spectralWienerIto_two_diagonal W hH h).trans (congrArg (secondWienerIto W) (hu h).symm)
  exact fun f => DFunLike.congr_fun eqn f

end WXZ
