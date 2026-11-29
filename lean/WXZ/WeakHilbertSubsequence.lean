import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Weak compactness and lower semicontinuity for the one-dimensional variational problem. -/

namespace WXZ

open Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded Hilbert-space sequence has a weakly convergent subsequence in the same ball. -/
theorem exists_inner_tendsto_subsequence [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : E), StrictMono φ ∧ ‖v‖ ≤ C ∧
      ∀ y : E, Tendsto (fun n => inner ℝ (u (φ n)) y) atTop (𝓝 (inner ℝ v y)) := by
  let F (n : ℕ) : WeakDual ℝ E := ((InnerProductSpace.toDual ℝ E) (u n)).toWeakDual
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C := by
    change dist (InnerProductSpace.toDual ℝ E (u n)) 0 ≤ C
    simpa using hu n
  obtain ⟨f, hf, φ, hφ, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) C) hF
  refine ⟨φ, (InnerProductSpace.toDual ℝ E).symm f.toStrongDual, hφ, ?_, fun y => ?_⟩
  · have h : ‖f.toStrongDual‖ ≤ C := by simpa [Metric.mem_closedBall, Set.mem_preimage] using hf
    simpa using h
  · rw [InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.eval_continuous y).tendsto f).comp hlim

/-- A convergent upper bound for squared norms bounds the squared norm of a weak limit.
This form allows the upper bounds to be energies on the same subsequence. -/
theorem norm_sq_le_of_inner_tendsto {u : ℕ → E} {v : E} {b : ℕ → ℝ} {B : ℝ}
    (hu : ∀ y : E, Tendsto (fun n => inner ℝ (u n) y) atTop (𝓝 (inner ℝ v y)))
    (hb : Tendsto b atTop (𝓝 B)) (hbound : ∀ᶠ n in atTop, ‖u n‖ ^ 2 ≤ b n) :
    ‖v‖ ^ 2 ≤ B := by
  have hlim := ((hu v).const_mul 2).sub_const (‖v‖ ^ 2)
  rw [real_inner_self_eq_norm_sq] at hlim
  have h := le_of_tendsto_of_tendsto hlim hb <| hbound.mono fun n hn => by
    have hdist := sq_nonneg ‖u n - v‖
    rw [norm_sub_sq_real] at hdist
    dsimp
    linarith
  linarith

end WXZ
