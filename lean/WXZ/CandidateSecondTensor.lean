import WXZ.SecondWickIsometry
import WXZ.WaveSpectralTests
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Extraction of a second tensor on the given noise and its weak spectral identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

section
variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (A : K →L[ℝ] L)

private def coefficient (Z : L) := (1/2 : ℝ) • A.adjoint Z

private theorem coefficient_inner (Z : L) (f : K) :
    2 * inner ℝ (coefficient A Z) f = inner ℝ Z (A f) := by
  rw [coefficient, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  ring

private theorem energy_of_pairing {x y z : ℝ}
    (hp : 2*x^2 ≤ y*z) (hi : z^2 = 2*x^2) : 2*x^2 ≤ y^2 := by
  have h := mul_self_le_mul_self (by positivity : 0 ≤ 2*x^2) hp
  by_contra! bad
  have strict := mul_lt_mul_of_pos_right bad (by nlinarith [sq_nonneg y] : 0 < 2*x^2)
  nlinarith [congrArg (y^2 * ·) hi]

end

/-- The second tensor coefficient is the adjoint of the second integral divided by 2!. -/
def secondTensorOf (Z : Lp ℝ 2 P) : SymmetricHilbertSquare (spectralSpace H) :=
  coefficient (K := SymmetricHilbertSquare (spectralSpace H)) (L := Lp ℝ 2 P) (secondWienerIto W) Z

theorem secondTensorOf_inner (Z : Lp ℝ 2 P) (f : SymmetricHilbertSquare (spectralSpace H)) :
    2 * inner ℝ (secondTensorOf W Z) f = inner ℝ Z (secondWienerIto W f) :=
  coefficient_inner (K := SymmetricHilbertSquare (spectralSpace H)) (L := Lp ℝ 2 P) _ Z f

private theorem tensorCoefficient_energy {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (A : SymmetricHilbertSquare K →L[ℝ] L) (hi : ∀ f, ‖A f‖^2 = 2 * ‖f‖^2) (Z : L) :
    2 * ‖coefficient (K := SymmetricHilbertSquare K) A Z‖^2 ≤ ‖Z‖^2 := by
  let f := coefficient (K := SymmetricHilbertSquare K) A Z
  have he := coefficient_inner A Z f
  change 2 * inner ℝ f f = _ at he
  rw [real_inner_self_eq_norm_sq (F := SymmetricHilbertSquare K)] at he
  exact energy_of_pairing (x := ‖f‖) (z := ‖A f‖) (he.trans_le (real_inner_le_norm Z _)) (hi f)

theorem secondTensorOf_energy (Z : Lp ℝ 2 P) :
    2 * ‖secondTensorOf W Z‖^2 ≤ ‖Z‖^2 :=
  tensorCoefficient_energy (K := spectralSpace H) (L := Lp ℝ 2 P)
    (secondWienerIto W) (secondWienerIto_norm_sq W) Z

variable {W} {δ : GaussianDivergence W} {T : ENNReal} {u : SquareIntegrableField P}

/-- The same finite-norm tensor works simultaneously for every pair of real Schwartz tests. -/
theorem IsSkorokhodSolutionOn.secondTensorOf_schwartz
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H < 1/2) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) (φ ψ : SchwartzMap ℝ ℝ) :
    inner ℝ (secondTensorOf W (u.value t 0 - unitField P))
      (symmetricHilbertPair (spectralSpace H) (testVector hH ψ) (testVector hH φ)) =
      ∫ p : ℝ × ℝ, (angularSchwartz φ p.1 * angularSchwartz ψ p.2).re *
        SecondChaos.symmetricCoefficient t p.1 p.2 ∂(spectralMeasure H).prod (spectralMeasure H) := by
  let h := testVector hH ψ
  let k := testVector hH φ
  let Z := u.value t 0 - unitField P
  have he := secondTensorOf_inner W Z (symmetricHilbertPair _ h k)
  rw [secondWienerIto_pair, L2.inner_def] at he
  have hw := hu.secondWick_schwartz_kernel hH ht hT φ ψ
  dsimp only at hw
  have eqn : (∫ ω, inner ℝ (Z ω) (wickPairVector W h k ω) ∂P) =
      ∫ ω, Z ω * (W.sample h ω * W.sample k ω - inner ℝ h k) ∂P := by
    apply integral_congr_ae
    filter_upwards [wickPairVector_ae (W := W) h k] with ω ha
    simp [ha, mul_comm]
  rw [eqn, hw] at he
  simp_rw [show ∀ A B : ℝ, A * (2 * B) = 2 * (A * B) by intros; ring, integral_const_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he

end WXZ
