import WXZ.WickFourthMoment
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.LinearAlgebra.Isomorphisms

/-! The real symmetric Hilbert tensor square is the completion of finite sums
of symmetrized algebraic tensors in the tensor inner-product norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory UniformSpace
open scoped TensorProduct
namespace WXZ
variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def symPairTensor (h k : K) : K ⊗[ℝ] K :=
  (1/2 : ℝ) • (h ⊗ₜ[ℝ] k + k ⊗ₜ[ℝ] h)

private abbrev coeff (V : Type*) := (V × V) →₀ ℝ
private def tensorSum : coeff K →ₗ[ℝ] (K ⊗[ℝ] K) :=
  Finsupp.linearCombination ℝ (Function.uncurry (symPairTensor K))

abbrev algebraicSymmetricSquare := LinearMap.range (tensorSum K)
abbrev SymmetricHilbertSquare := Completion (algebraicSymmetricSquare K)
private abbrev toSquare := (tensorSum K).rangeRestrict

/-- Canonical inclusion of an averaged elementary tensor. -/
def symmetricHilbertPair (h k : K) : SymmetricHilbertSquare K :=
  (toSquare K (Finsupp.single (h,k) 1) : algebraicSymmetricSquare K)

variable {K} {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
variable (B : K → K → L)
variable (hb : ∀ h k a b, inner ℝ (B h k) (B a b) =
  inner ℝ h a * inner ℝ k b + inner ℝ h b * inner ℝ k a)

private def wickSum : coeff K →ₗ[ℝ] L :=
  Finsupp.linearCombination ℝ (Function.uncurry B)

include hb in
private theorem gram_pair (h k a b : K) :
    inner ℝ (B h k) (B a b) =
      2 * inner ℝ (symPairTensor K h k) (symPairTensor K a b) := by
  rw [hb]
  simp only [symPairTensor, real_inner_smul_left (F := K ⊗[ℝ] K), real_inner_smul_right (F := K ⊗[ℝ] K),
    inner_add_left (E := K ⊗[ℝ] K) (𝕜 := ℝ), inner_add_right (E := K ⊗[ℝ] K) (𝕜 := ℝ), TensorProduct.inner_tmul]
  ring

include hb in
private theorem gram_sum (x y : coeff K) :
    inner ℝ (wickSum B x) (wickSum B y) = 2 * inner ℝ (tensorSum K x) (tensorSum K y) := by
  classical
  simp only [wickSum, tensorSum, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Function.uncurry,
    gram_pair B hb, inner_sum (E := K ⊗[ℝ] K) (𝕜 := ℝ), sum_inner (E := K ⊗[ℝ] K) (𝕜 := ℝ),
    real_inner_smul_left (F := K ⊗[ℝ] K), real_inner_smul_right (F := K ⊗[ℝ] K), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

include hb in
private theorem wickSum_norm_sq (x : coeff K) :
    ‖wickSum B x‖^2 = 2 * ‖tensorSum K x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq (F := K ⊗[ℝ] K)] using gram_sum B hb x x

include hb in
private theorem wickSum_ker : LinearMap.ker (toSquare K) ≤ LinearMap.ker (wickSum B) := by
  intro x hx
  have hz : tensorSum K x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  have hn := wickSum_norm_sq B hb x
  rw [hz, norm_zero (E := K ⊗[ℝ] K)] at hn
  apply LinearMap.mem_ker.mpr
  apply norm_eq_zero.mp
  nlinarith

private def wickLinear : algebraicSymmetricSquare K →ₗ[ℝ] L :=
  (toSquare K).liftOfSurjective (tensorSum K).surjective_rangeRestrict
    ⟨wickSum B, wickSum_ker B hb⟩

private theorem wickLinear_apply (x : coeff K) :
    wickLinear B hb (toSquare K x) = wickSum B x :=
  LinearMap.equivOfSurjective_apply _ _

private theorem wickLinear_norm_sq (x : algebraicSymmetricSquare K) :
    ‖wickLinear B hb x‖^2 = 2 * ‖x‖^2 := by
  obtain ⟨c,rfl⟩ := (tensorSum K).surjective_rangeRestrict x
  rw [wickLinear_apply B hb]
  exact wickSum_norm_sq B hb c

private def wickContinuous : algebraicSymmetricSquare K →L[ℝ] L :=
  (wickLinear B hb).mkContinuous 2 fun x => by
    nlinarith [wickLinear_norm_sq B hb x, norm_nonneg x, norm_nonneg (wickLinear B hb x),
      sq_nonneg (‖wickLinear B hb x‖ - 2 * ‖x‖)]

variable [CompleteSpace L]

private def extendPair : SymmetricHilbertSquare K →L[ℝ] L :=
  (wickContinuous B hb).fromCompletion

private theorem extendPair_pair (h k : K) :
    extendPair B hb (symmetricHilbertPair K h k) = B h k := by
  unfold extendPair symmetricHilbertPair
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change wickLinear B hb (toSquare K _) = _
  rw [wickLinear_apply B hb]
  simp [wickSum, Function.uncurry]

private theorem extendPair_norm_sq (f : SymmetricHilbertSquare K) :
    ‖extendPair B hb f‖^2 = 2 * ‖f‖^2 := by
  induction f using Completion.induction_on with
  | hp =>
    have hc : Continuous (fun x : SymmetricHilbertSquare K => ‖x‖) := Completion.continuous_extension
    exact isClosed_eq ((extendPair B hb).continuous.norm.pow 2) (continuous_const.mul (hc.pow 2))
  | ih x =>
    rw [extendPair, ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe]
    exact wickLinear_norm_sq B hb x

/-- Extend a realization of symmetric elementary tensors with their Hilbert Gram matrix. -/
theorem exists_symmetric_realization (R : K → K → L)
    (hR : ∀ h k a b, 2 * inner ℝ (R h k) (R a b) =
      inner ℝ h a * inner ℝ k b + inner ℝ h b * inner ℝ k a) :
    ∃ U : SymmetricHilbertSquare K →L[ℝ] L,
      (∀ h k, U (symmetricHilbertPair K h k) = R h k) ∧ ∀ f, ‖U f‖ = ‖f‖ := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < s := Real.sqrt_pos.2 (by norm_num)
  let B := fun h k => s • R h k
  have hb h k a b : inner ℝ (B h k) (B a b) =
      inner ℝ h a * inner ℝ k b + inner ℝ h b * inner ℝ k a := by
    simp only [B, real_inner_smul_left, real_inner_smul_right, ← hR h k a b]
    linear_combination inner ℝ (R h k) (R a b) * hs
  refine ⟨s⁻¹ • extendPair B hb, ?_, ?_⟩
  · intro h k
    simp [extendPair_pair, B, smul_smul, hp.ne']
  · intro f
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div, div_eq_iff hp.ne']
    have hn := extendPair_norm_sq B hb f
    have hs' : (‖f‖ * s)^2 = 2 * ‖f‖^2 := by rw [mul_pow, hs, mul_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg f) hp.le)).mp (hn.trans hs'.symm)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- Continuous second Wiener–Itô integral, normalized by the factorial 2!. -/
def secondWienerIto : SymmetricHilbertSquare (spectralSpace H) →L[ℝ] Lp ℝ 2 P :=
  extendPair (wickPairVector W) (wickPair_inner W)

theorem secondWienerIto_pair (h k : spectralSpace H) :
    secondWienerIto W (symmetricHilbertPair (spectralSpace H) h k) = wickPairVector W h k :=
  extendPair_pair (wickPairVector W) (wickPair_inner W) h k

theorem secondWienerIto_norm_sq (f : SymmetricHilbertSquare (spectralSpace H)) :
    ‖secondWienerIto W f‖^2 = 2 * ‖f‖^2 :=
  extendPair_norm_sq (wickPairVector W) (wickPair_inner W) f

end WXZ
