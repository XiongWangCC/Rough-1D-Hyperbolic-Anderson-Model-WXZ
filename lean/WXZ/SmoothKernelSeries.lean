import WXZ.ChaosSolvabilityCriterion
import WXZ.SmoothKernelBounds

/-! Summability of the symmetrized physical wave-kernel energies on the
white and Riesz branches. Bounds are uniform in space and on finite time strips. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace WXZ
namespace SmoothKernel

/-- The deterministic series in Proposition 1.4 is finite for every
white or Riesz parameter, including on the global horizon. -/
theorem smooth_physicalChaosCondition {H : ℝ} (hl : 1/2 ≤ H) (hu : H<1) (T : ℝ≥0∞) :
    PhysicalChaosCondition H T := by
  intro t x _
  obtain ⟨K,hK,h⟩ := smooth_kernel_factorial_bound hl hu t.2
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial K)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hs.tsum_ofReal_lt_top
  obtain ⟨h₁,h₂⟩ := h (n+1) t.2 le_rfl x
  apply (mul_le_mul_right (h₁.trans h₂) _).trans_eq
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp

/-- Across the complete H < 1 range, the paper's deterministic chaos
criterion holds on a positive horizon exactly above the rough threshold. -/
theorem physicalChaosCondition_iff_lt_one {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hu : H<1) {T : ℝ≥0∞} (hT : 0<T) : PhysicalChaosCondition H T ↔ -(1/4:ℝ)<H := by
  refine ⟨fun h => h.above_threshold hT,fun hl => ?_⟩
  rcases lt_or_ge H (1/2) with h | h
  · exact physicalChaosCondition_of_above_threshold W hl h T
  · exact smooth_physicalChaosCondition h hu T

end SmoothKernel
end WXZ
