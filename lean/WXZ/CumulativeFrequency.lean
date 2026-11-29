import WXZ.FrequencySheets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! Volume preservation for the cumulative frequencies in (four_ker)
and the inverse first difference in (inner1). -/

noncomputable section
open MeasureTheory Matrix Finset
namespace WXZ

def previousFrequency {n : ℕ} (η : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.val = 0 then 0 else η (FrequencySheets.predecessor j)

private def prefixMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k => if k ≤ j then 1 else 0

def cumulativeFrequency {n : ℕ} : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (prefixMatrix n).toLin'

theorem cumulativeFrequency_apply {n : ℕ} (ξ : Fin n → ℝ) (j : Fin n) :
    cumulativeFrequency ξ j = ∑ k, if k ≤ j then ξ k else 0 := by
  simp [cumulativeFrequency, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, prefixMatrix, ite_mul]

private theorem prefixMatrix_det (n : ℕ) : (prefixMatrix n).det = 1 := by
  have ht : (prefixMatrix n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [prefixMatrix, not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [prefixMatrix]

theorem cumulativeFrequency_measurePreserving (n : ℕ) :
    MeasurePreserving (@cumulativeFrequency n) volume volume := by
  refine ⟨(cumulativeFrequency (n := n)).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [cumulativeFrequency, Real.map_matrix_volume_pi_eq_smul_volume_pi
    (show (prefixMatrix n).det ≠ 0 by rw [prefixMatrix_det]; norm_num), prefixMatrix_det]
  simp

theorem difference_cumulativeFrequency {n : ℕ} (ξ : Fin n → ℝ) (j : Fin n) :
    cumulativeFrequency ξ j - previousFrequency (cumulativeFrequency ξ) j = ξ j := by
  classical
  have hprev : previousFrequency (cumulativeFrequency ξ) j =
      ∑ k, if k < j then ξ k else 0 := by
    by_cases hj : j.val = 0
    · have hnone (k : Fin n) : ¬ k < j := by change ¬ k.val < j.val; omega
      simp [previousFrequency, hj, hnone]
    · rw [previousFrequency, ite_eq_right hj, cumulativeFrequency_apply]
      apply sum_congr rfl
      intro k _
      have hlt : k ≤ FrequencySheets.predecessor j ↔ k < j := by
        change k.val ≤ j.val-1 ↔ k.val < j.val
        omega
      simp [hlt]
  rw [hprev, cumulativeFrequency_apply, ← sum_sub_distrib, sum_eq_single j]
  · simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · simp [h, h.le]
    · simp [not_le.mpr h, not_lt.mpr h.le]
  · simp

end WXZ
