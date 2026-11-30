-- FROZEN_ANCHOR_PREFIX_BEGIN
import P03Quarantine.ExactSolutionMoments

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace WXZ

universe u
variable {H : ℝ}

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : SpatialGaussianField H P)

theorem momentTheoremFor : MomentTheoremFor W :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end WXZ
-- FROZEN_ANCHOR_SUFFIX_END
