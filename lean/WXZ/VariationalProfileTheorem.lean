import WXZ.WeakProfileDensity
import WXZ.WeakProfileSquare
import WXZ.ProfileFourierDerivative
import WXZ.ProfileProductEstimate
import WXZ.VariationalSupremum

/-! The Sobolev product estimate and the exact variational scaling of WXZ, Lemma 2.1. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace WXZ

/-- Every real weak Sobolev profile, including the zero profile, has a squared
Fourier representative in the noise Hilbert space with the indicated norm bound. -/
theorem weakProfile_product_bound {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2)
    (g d : Lp ℝ 2 (volume : Measure ℝ))
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, g x * deriv ψ x) = -(∫ x, d x * ψ x)) :
    ∃ v : spectralSpace H,
      ⇑v.val =ᵐ[spectralMeasure H] fourierPositive (fun x => ((g x ^ 2 : ℝ) : ℂ)) ∧
      ‖v‖ ≤ 4 * ‖g‖ ^ (1+H) * ‖d‖ ^ (1-H) := by
  obtain ⟨φ, hφ, hg, hd⟩ := weakH1_testApprox_real g d hw
  have hsup := ae_sq_le_of_profile_approx g d φ hφ hg hd
  obtain ⟨hf₁, hd₁, _⟩ := profileSquare_integrability g d hsup
  have hsq := weakDerivative_sq_of_profile_approx g d φ hφ hg hd
  exact exists_squaredProfile_norm_le (by linarith) hhi g d hsup
    (.of_forall (fourierPositive_weak_derivative hf₁ hd₁ hsq))

/-- The squared-profile supremum is finite, strictly positive, and scales
by κ^(2/(1+H)) for every positive coupling, as in equation M_exp. -/
theorem variationalConstant_positive_scaling {H : ℝ}
    (hlo : -(1/4 : ℝ) < H) (hhi : H < 1/2) :
    0 < variationalSupremum H 1 ∧ IsVariationalConstant H (variationalSupremum H 1) ∧
      ∀ κ : ℝ, 0 < κ → variationalSupremum H κ =
        κ ^ (2/(1+H)) * variationalSupremum H 1 := by
  apply variationalSupremum_of_profile_estimate (C := 4) hlo hhi (by norm_num)
  intro g
  obtain ⟨v, hv, hbound⟩ := weakProfile_product_bound hlo hhi g.g g.dg g.weak_derivative
  exact ⟨v, hv, by simpa only [g.normalized, Real.one_rpow, mul_one] using hbound⟩

end WXZ
