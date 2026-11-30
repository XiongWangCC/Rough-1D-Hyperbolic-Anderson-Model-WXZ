-- FROZEN_ANCHOR_PREFIX_BEGIN
import P03Quarantine.SmoothExtension

noncomputable section
open MeasureTheory Filter Real
open scoped NNReal ENNReal Topology
namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

theorem solution_exact_moments_lt_one (hl : -(1/4:ℝ)<H) (hu : H<1)
    {δ : GaussianDivergence W} {u : SquareIntegrableField P}
    (hs : IsSkorokhodSolutionOn ⊤ W δ u) : ExactMomentAsymptotics H u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end WXZ
-- FROZEN_ANCHOR_SUFFIX_END
