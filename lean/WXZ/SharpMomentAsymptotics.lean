import WXZ.SharpMomentUpper
import WXZ.PotentialMomentLower

/-! Two-sided bounds and exact joint asymptotics on the actual solution from the
unit-time symmetric kernel estimate of Lemma 5.4. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace WXZ

universe u
variable {H : ℝ}

/-- Proposition 5.1 conditional on the sharp unit-time coefficient bound. The constant for
the upper estimate is chosen before the noise, the solution, time, position and moment order. -/
theorem sharpMomentBounds_of_unitKernel {cap : ℝ} [Fact (cap ≤ 1)] (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)
    (hcoef : SharpUnitKernelBound hlo hhi) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P) {δ : GaussianDivergence W} {f : SquareIntegrableField P},
      IsSkorokhodSolutionOn ⊤ W δ f → ∀ {p : ℝ}, 2 ≤ p → ∀ t : ℝ≥0, ∀ x : ℝ,
      Real.exp (leadingConstant H (variationalSupremum H 1) * MomentLimits.scale H (p,t)) / 2 ≤
        lpNorm (f.sample t x) (ENNReal.ofReal p) P ∧
      lpNorm (f.sample t x) (ENNReal.ofReal p) P ≤ C * Real.exp
        ((leadingConstant H (variationalSupremum H 1) + ε) * MomentLimits.scale H (p,t)) := by
  obtain ⟨C, hC, hupper⟩ := physicalMoment_sharp_upper.{u} hlo hhi hcoef hε
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W δ f hf p hp t x
  have ht : (t : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm (MomentLimits.scale H (p,t))] using
      hf.sharpMoment_lower W hlo hhi hp t x ht
  · simpa only [← toReal_eLpNorm, eLpNorm_congr_ae (hf.sample_ae_physical W hlo hhi t x ht)]
      using hupper W hp t x

/-- On any admissible spectral range, it suffices to establish the unit-time
kernel bound at this one H for the given solution. -/
theorem exactMoments_of_sharpUnitKernel {cap : ℝ} [Fact (cap ≤ 1)]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : SpatialGaussianField H P) (hlo : -(1/4:ℝ)<H) (hhi : H<cap)
    (hcoef : SharpUnitKernelBound hlo hhi) {δ : GaussianDivergence W} {f : SquareIntegrableField P}
    (hf : IsSkorokhodSolutionOn ⊤ W δ f) : ExactMomentAsymptotics H f := by
  let G := variationalSupremum H 1
  obtain ⟨hpos, hvar, _⟩ := variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)
  refine ⟨?_, G, hpos, hvar, ?_⟩
  · intro p t x hp ht
    let s : ℝ≥0 := ⟨t,ht⟩
    exact (physicalCandidateField_all_moments W hlo hhi hp s x).ae_eq
      (hf.sample_ae_physical W hlo hhi s x ENNReal.coe_lt_top).symm
  · intro x
    apply MomentLimits.jointLimit_of_exp_bounds
    intro ε hε
    obtain ⟨C, hC, hb⟩ := sharpMomentBounds_of_unitKernel.{u} hlo hhi hcoef hε
    exact ⟨C, hC, fun p t hp ht => hb W hf hp ⟨t,ht⟩ x⟩

/-- The joint limit for a given noise follows from the unit-time kernel estimate alone. -/
theorem momentTheoremFor_of_unitKernel {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hcoef : ∀ (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2), SharpUnitKernelBound hlo hhi) :
    MomentTheoremFor W := by
  intro hlo hhi δ f hf
  exact exactMoments_of_sharpUnitKernel W hlo hhi (hcoef hlo hhi) hf

/-- Both fixed-parameter limits for the same solution under the coefficient estimate used
for its joint limit. The variational witness is shared by both conclusions. -/
theorem momentCorollary_of_unitKernel {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) (hcoef : SharpUnitKernelBound hlo hhi)
    {δ : GaussianDivergence W} {f : SquareIntegrableField P} (hf : IsSkorokhodSolutionOn ⊤ W δ f) :
    ∃ G : ℝ, 0 < G ∧ IsVariationalConstant H G ∧ ∀ x : ℝ,
      (∀ p : ℝ, 2 ≤ p → Tendsto
        (fun t => f.logMoment x p t / t ^ ((2*H+2)/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * (p-1)^(1/(2*H+1))))) ∧
      (∀ t : ℝ, 0 < t → Tendsto
        (fun p => f.logMoment x p t / (p-1)^(1/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * t^((2*H+2)/(2*H+1))))) := by
  exact corollary_of_exactMoments hlo (momentTheoremFor_of_unitKernel W (fun _ _ => hcoef)
    hlo hhi δ f hf)

end WXZ
