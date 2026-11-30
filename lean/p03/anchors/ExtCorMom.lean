-- FROZEN_ANCHOR_PREFIX_BEGIN
import P03Quarantine.SmoothExtension

noncomputable section
open MeasureTheory Filter Real
open scoped NNReal ENNReal Topology
namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

theorem solution_moment_corollary_lt_one (hl : -(1/4:ℝ)<H) (hu : H<1)
    {δ : GaussianDivergence W} {u : SquareIntegrableField P} (hs : IsSkorokhodSolutionOn ⊤ W δ u) :
    ∃ G : ℝ, 0<G ∧ IsVariationalConstant H G ∧ ∀ x : ℝ,
      (∀ p : ℝ, 2 ≤ p → Tendsto
        (fun t => u.logMoment x p t / t ^ ((2*H+2)/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * (p-1)^(1/(2*H+1))))) ∧
      (∀ t : ℝ, 0 < t → Tendsto
        (fun p => u.logMoment x p t / (p-1)^(1/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * t^((2*H+2)/(2*H+1))))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end WXZ
-- FROZEN_ANCHOR_SUFFIX_END
