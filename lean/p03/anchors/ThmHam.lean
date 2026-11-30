-- FROZEN_ANCHOR_PREFIX_BEGIN
import P03Quarantine.GlobalSolvability

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}
    (W : SpatialGaussianField H P)

theorem optimalSolvability : OptimalSolvability W :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end WXZ
-- FROZEN_ANCHOR_SUFFIX_END
