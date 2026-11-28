import WXZ.RandomField
import WXZ.MomentLimits
import WXZ.VariationalConstant
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Mathematical targets of WXZ Thms 1.1 and 1.2. The targets below are
propositions. Only the implications to the two corollaries at the end
have proof bodies in this module. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff

namespace WXZ

/-- Unit L² profile together with its L² weak derivative on ℝ. -/
structure UnitProfile where
  g : Lp ℝ 2 (volume : Measure ℝ)
  dg : Lp ℝ 2 (volume : Measure ℝ)
  normalized : ‖g‖ = 1
  weak_derivative : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, g x * deriv φ x) = -(∫ x, dg x * φ x)

def RepresentsSquaredProfile (H : ℝ) (g : UnitProfile) (f : spectralSpace H) : Prop :=
  ∀ᵐ ξ ∂spectralMeasure H, ((f : Lp ℂ 2 (spectralMeasure H)) ξ) =
    fourierPositive (fun x => ((g.g x ^ 2 : ℝ) : ℂ)) ξ

/-- Equation G_H. Requiring representation for *all* profiles prevents
loss of any test profile through real-valued integral totalization. -/
def IsVariationalConstant (H G : ℝ) : Prop :=
  (∀ g : UnitProfile, ∃ f : spectralSpace H, RepresentsSquaredProfile H g f) ∧
  IsLUB {r : ℝ | ∃ g : UnitProfile, ∃ f : spectralSpace H,
    RepresentsSquaredProfile H g f ∧ r = ‖f‖ - ‖g.dg‖ ^ 2} G

def leadingConstant (H G : ℝ) : ℝ :=
  (1 + 2 * H) / 2 * VariationalConstant.optimizer H G

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Full solvability target on a given noise; the negative direction
excludes solutions on every strictly positive horizon including ∞. -/
def OptimalSolvability {H : ℝ} (W : SpatialGaussianField H P) : Prop :=
  H < 1/2 → ∃ δ : GaussianDivergence W,
    (-(1/4 : ℝ) < H → ∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn ⊤ W δ u ∧
      ∀ v : SquareIntegrableField P, IsSkorokhodSolutionOn ⊤ W δ v → EqualOnHorizon ⊤ u v) ∧
    (H ≤ -(1/4 : ℝ) → ∀ T : ℝ≥0∞, 0 < T → ∀ u : SquareIntegrableField P,
      ¬IsSkorokhodSolutionOn T W δ u)

def SquareIntegrableField.logMoment (u : SquareIntegrableField P) (x p t : ℝ) : ℝ :=
  Real.log (lpNorm (u.sample t x) (ENNReal.ofReal p) P)

/-- Statement of exact asymptotics for the actual solution at every x.
The defining variational supremum and finiteness of all moments are explicit. -/
def ExactMomentAsymptotics (H : ℝ) (u : SquareIntegrableField P) : Prop :=
  (∀ p t x : ℝ, 2 ≤ p → 0 ≤ t → MemLp (u.sample t x) (ENNReal.ofReal p) P) ∧
  ∃ G : ℝ, 0 < G ∧ IsVariationalConstant H G ∧
    ∀ x : ℝ, MomentLimits.JointLimit H (leadingConstant H G) (u.logMoment x)

/-- Theorem 1.2 as a target for every global solution on the prescribed
noise, with the paper's strict Hurst range. -/
def MomentTheoremFor {H : ℝ} (W : SpatialGaussianField H P) : Prop :=
  -(1/4 : ℝ) < H → H < 1/2 → ∀ (δ : GaussianDivergence W) (u : SquareIntegrableField P),
    IsSkorokhodSolutionOn ⊤ W δ u → ExactMomentAsymptotics H u

omit [IsProbabilityMeasure P] in
/-- Both conclusions of Corollary 1.3 with the solution's actual moment
and the same variational constant, conditional on the joint theorem. -/
theorem corollary_of_exactMoments {H : ℝ} {u : SquareIntegrableField P}
    (hH : -(1/4 : ℝ) < H) (hm : ExactMomentAsymptotics H u) :
    ∃ G : ℝ, 0 < G ∧ IsVariationalConstant H G ∧ ∀ x : ℝ,
      (∀ p : ℝ, 2 ≤ p → Tendsto
        (fun t => u.logMoment x p t / t ^ ((2*H+2)/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * (p-1)^(1/(2*H+1))))) ∧
      (∀ t : ℝ, 0 < t → Tendsto
        (fun p => u.logMoment x p t / (p-1)^(1/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * t^((2*H+2)/(2*H+1))))) := by
  obtain ⟨G, hpos, hvar, hj⟩ := hm.2
  exact ⟨G, hpos, hvar, fun x =>
    ⟨fun _ hp => MomentLimits.fixedOrder hH (hj x) hp,
     fun _ ht => MomentLimits.fixedTime hH (hj x) ht⟩⟩

end WXZ
