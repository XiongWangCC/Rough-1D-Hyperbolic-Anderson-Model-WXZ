import WXZ.CumulativeFrequency
import WXZ.OrderedKernel
import WXZ.RandomField

/-! The frequency-space ordered kernel and its extended squared spectral norm at x = 0. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WXZ

/-- The outermost convolution contributes the last cumulative frequency. -/
def orderedSpectralKernel (n : ℕ) (t : ℝ) (ξ : Fin n → ℝ) : ℂ :=
  orderedWave (List.ofFn (cumulativeFrequency ξ)).reverse t

/-- The squared spectral norm with all n factors (2π)⁻¹ included. -/
def orderedSpectralEnergy (H : ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (‖orderedSpectralKernel n t ξ‖ ^ 2)
    ∂Measure.pi (fun _ : Fin n => spectralMeasure H)

end WXZ
