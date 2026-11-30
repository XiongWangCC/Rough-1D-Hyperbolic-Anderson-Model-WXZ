-- FROZEN_ANCHOR_PREFIX_BEGIN
import P03Quarantine.SmoothExtension

noncomputable section
open MeasureTheory Filter Real
open scoped NNReal ENNReal Topology
namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

theorem solutionOn_iff_lt_one (hu : H<1) {T : ℝ≥0∞} (hT : 0<T) :
    (∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn T W W.divergence u) ↔ -(1/4:ℝ)<H :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end WXZ
-- FROZEN_ANCHOR_SUFFIX_END
