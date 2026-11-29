import WXZ.GlobalSolvability
import WXZ.SpectralIntegrability

/-! The scalar spectral criterion and the two parameter windows of Remark 1.5. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace WXZ

variable {H : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : SpatialGaussianField H P)

/-- A global solution in the part of the rough range that violates Dalang's criterion. -/
theorem solvable_without_dalang (hlo : -(1/4:ℝ) < H) (hhi : H ≤ 0) :
    (¬ Integrable (fun x : ℝ => |x|^(1-2*H) / (1+x^2)^(1:ℝ))) ∧
    ∃ u : SquareIntegrableField P, IsSkorokhodSolutionOn ⊤ W W.divergence u := by
  refine ⟨fun hi => ?_, _, physicalCandidateField_global_solution W hlo (by linarith)⟩
  have := (spectralThreshold_iff (by linarith : H < 1) (by norm_num : (0:ℝ)<1)).mp hi
  linarith

/-- Finite spectral integral at s = 3/2 together with nonexistence on every positive horizon. -/
theorem three_halves_finite_without_local_solution (hlo : -(1/2:ℝ) < H) (hhi : H ≤ -(1/4:ℝ)) :
    Integrable (fun x : ℝ => |x|^(1-2*H) / (1+x^2)^(3/2:ℝ)) ∧
    ∀ (T : ℝ≥0∞), 0 < T → ∀ (δ : GaussianDivergence W) (u : SquareIntegrableField P),
      ¬ IsSkorokhodSolutionOn T W δ u := by
  refine ⟨(spectralThreshold_iff (by linarith : H < 1) (by norm_num : (0:ℝ)<3/2)).mpr (by linarith), ?_⟩
  exact fun _ hT _ _ => no_local_solution_of_le_neg_quarter hhi hT

end WXZ
