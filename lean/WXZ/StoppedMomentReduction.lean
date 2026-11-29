import WXZ.PhysicalBrownianComparison
import WXZ.SharpMomentAsymptotics

/-! The strictly subcritical exponential moment of the actual stopped
interaction is sufficient for the sharp kernel bound and Theorem 1.2. -/
noncomputable section
open MeasureTheory
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
open BrownianModel

/-- The remaining integrability statement of Proposition 3.2 for the two paths
and independent unit exponential clocks constructed in the project. -/
def StoppedSubcriticalIntegrability {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < (2 / variationalSupremum H 1)^((1+H)/2) →
    Integrable (fun ω => Real.exp (lam * Real.sqrt |stoppedInteraction hlo hhi ω|)) law

theorem sharpUnitKernelBound_of_stopped_integrability {H : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) (hexp : StoppedSubcriticalIntegrability hlo hhi) :
    SharpUnitKernelBound hlo hhi := by
  obtain ⟨A,hA,hbrown⟩ := physicalSymmetricTensor_brownian_comparison hlo hhi
  exact sharpUnitKernelBound_of_brownian_comparison (Lp.stronglyMeasurable (stoppedInteraction hlo hhi)).measurable
    hlo hhi hexp hA hbrown

theorem sharpUnitKernelBound_of_stopped_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1)
    (he : StoppedSubcriticalIntegrability hl hu) : SharpUnitKernelBound hl hu := by
  obtain ⟨A,hA,hb⟩ := physicalSymmetricTensor_brownian_comparison_lt_one hl hu
  exact sharpUnitKernelBound_of_brownian_comparison (Lp.stronglyMeasurable (stoppedInteraction hl hu)).measurable
    hl hu he hA hb

/-- All global solutions on the prescribed noise satisfy the joint moment
theorem if the physical two-path interaction has its subcritical exponential moments. -/
theorem momentTheoremFor_of_stopped_integrability {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hexp : ∀ (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2), StoppedSubcriticalIntegrability hlo hhi) :
    MomentTheoremFor W :=
  momentTheoremFor_of_unitKernel W fun hlo hhi => sharpUnitKernelBound_of_stopped_integrability hlo hhi (hexp hlo hhi)

end WXZ
