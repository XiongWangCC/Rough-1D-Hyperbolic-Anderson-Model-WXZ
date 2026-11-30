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

theorem solution_moment_corollary (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    {δ : GaussianDivergence W} {f : SquareIntegrableField P} (hf : IsSkorokhodSolutionOn ⊤ W δ f) :
    ∃ G : ℝ, 0 < G ∧ IsVariationalConstant H G ∧ ∀ x : ℝ,
      (∀ p : ℝ, 2 ≤ p → Tendsto
        (fun t => f.logMoment x p t / t ^ ((2*H+2)/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * (p-1)^(1/(2*H+1))))) ∧
      (∀ t : ℝ, 0 < t → Tendsto
        (fun p => f.logMoment x p t / (p-1)^(1/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * t^((2*H+2)/(2*H+1))))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end WXZ
-- FROZEN_ANCHOR_SUFFIX_END
