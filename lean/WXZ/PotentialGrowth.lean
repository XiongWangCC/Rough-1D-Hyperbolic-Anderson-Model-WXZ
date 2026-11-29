import WXZ.GroundStateDecay
import WXZ.GroundStateWaveTest
import WXZ.PotentialSpectralValue

/-! The outstanding analytic inputs to Lemma 2.2 on the actual deterministic wave. -/

noncomputable section

open MeasureTheory Set

namespace WXZ

/-- A positive square-integrable eigenfunction at the actual variational value. -/
def HasPositivePotentialEigenfunction (V : SchwartzMap ℝ ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ (∀ x, 0 < ψ x) ∧ MemLp ψ 2 volume ∧
    ∀ x, deriv (deriv ψ) x = (potentialSpectralValue V - V x) * ψ x

/-- Classical regularity and the wave equation for the already constructed Picard field. -/
structure ClassicalPotentialWave (V : ℝ → ℝ) where
  timeDeriv : ℝ → ℝ → ℝ
  timeDeriv₂ : ℝ → ℝ → ℝ
  spaceDeriv : ℝ → ℝ → ℝ
  spaceDeriv₂ : ℝ → ℝ → ℝ
  hasTimeDeriv : ∀ s, 0 ≤ s → ∀ x,
    HasDerivWithinAt (potentialPicard V · x) (timeDeriv s x) (Ici 0) s
  hasTimeDeriv₂ : ∀ s, 0 ≤ s → ∀ x,
    HasDerivWithinAt (timeDeriv · x) (timeDeriv₂ s x) (Ici 0) s
  hasSpaceDeriv : ∀ s, 0 ≤ s → ∀ x, HasDerivAt (potentialPicard V s) (spaceDeriv s x) x
  hasSpaceDeriv₂ : ∀ s, 0 ≤ s → ∀ x, HasDerivAt (spaceDeriv s) (spaceDeriv₂ s x) x
  measurableTimeDeriv : ∀ s, 0 ≤ s → AEStronglyMeasurable (timeDeriv s) volume
  measurableSpaceDeriv₂ : ∀ s, 0 ≤ s → AEStronglyMeasurable (spaceDeriv₂ s) volume
  boundedOnStrips : ∀ T, 0 ≤ T → ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ x,
    ‖timeDeriv s x‖ ≤ C ∧ ‖timeDeriv₂ s x‖ ≤ C ∧ ‖spaceDeriv s x‖ ≤ C ∧ ‖spaceDeriv₂ s x‖ ≤ C
  equation : ∀ s, 0 ≤ s → ∀ x, timeDeriv₂ s x = spaceDeriv₂ s x + V x * potentialPicard V s x

/-- The Picard field admits bounded classical derivatives satisfying the potential wave equation. -/
def HasClassicalPotentialWave (V : ℝ → ℝ) : Prop := Nonempty (ClassicalPotentialWave V)

/-- The growth bound for the physical potential wave at Λ(V), conditional on a
positive eigenfunction there and classical regularity of the Picard solution. -/
theorem potentialWave_growth_of_inputs (V : SchwartzMap ℝ ℝ) (hΛ : 0 < potentialSpectralValue V)
    (hground : HasPositivePotentialEigenfunction V) (hclassical : HasClassicalPotentialWave V)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh (t * Real.sqrt (potentialSpectralValue V)) ≤ ⨆ x : ℝ, ‖potentialPicard V t x‖ := by
  obtain ⟨ψ, hψ, hpos, h₂, hODE⟩ := hground
  obtain ⟨u⟩ := hclassical
  obtain ⟨hi, hd, hdd⟩ := groundState_integrable V hΛ hψ hpos h₂ hODE
  have hmass : 0 < ∫ x, ψ x := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hi).mpr
    have hs : Function.support ψ = univ := eq_univ_of_forall (fun x => (hpos x).ne')
    simp [hs]
  exact potentialPicard_cosh_le_sup_of_classical_eigenfunction V.continuous.measurable
    (SchwartzMap.norm_le_seminorm ℝ V) hΛ hi hd hdd (.of_forall fun x => (hpos x).le)
    hmass (fun x => (hψ.differentiable (by norm_num) x).hasDerivAt)
    (fun x => ((show ContDiff ℝ 1 (deriv ψ) from hψ.deriv').differentiable one_ne_zero x).hasDerivAt)
    (.of_forall hODE) u.hasTimeDeriv u.hasTimeDeriv₂ u.hasSpaceDeriv u.hasSpaceDeriv₂
    u.measurableTimeDeriv u.measurableSpaceDeriv₂ u.boundedOnStrips u.equation ht

end WXZ
