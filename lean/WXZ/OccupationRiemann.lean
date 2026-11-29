import WXZ.BrownianHeatTilt

/-! Pathwise convergence of the regular-mesh occupation sums at fixed elapsed time. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace WXZ.Occupation

/-- Left endpoint quadrature on an equally spaced time mesh. -/
theorem regular_occupation_sum {F : ℝ → ℝ} (hf : Continuous F) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (T/n)*F (k*(T/n)))
      atTop (𝓝 (∫ s in 0..T, F s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := ε/(2*T)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) b hb
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat T).eventually_lt_const hδ,
    eventually_gt_atTop (0:ℕ)] with n hn hn0
  let d := T/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hd : 0 < d := div_pos hT hn'
  have hend : (n:ℝ)*d = T := by dsimp [d]; field_simp
  let x := fun k : ℕ => (k:ℝ)*d
  have hx {k : ℕ} (hk : k ≤ n) : x k ∈ Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hd.le, (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd.le).trans_eq hend⟩
  have hstep (k : ℕ) : x (k+1) - x k = d := by simp [x,add_mul]
  have hpart := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := x)
    (fun k _ => hf.intervalIntegrable (μ := volume) (x k) (x (k+1)))
  have hz : x 0 = 0 := by simp [x]
  rw [hz,show x n = T from hend] at hpart
  rw [Real.dist_eq,← hpart, ← Finset.sum_sub_distrib]
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      |d*F (x k) - ∫ s in x k..x (k+1), F s| ≤ b*d := by
    have hkn := Finset.mem_range.mp hk
    have hle : x k ≤ x (k+1) := by linarith [hstep k]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x k) (b := x (k+1))
      (f := fun s => F (x k)-F s) (C := b) (by
        intro s hs
        rw [uIoc_of_le hle] at hs
        have hs' : s ∈ Icc 0 T := ⟨(hx hkn.le).1.trans hs.1.le, hs.2.trans (hx hkn).2⟩
        apply (huc (x k) (hx hkn.le) s hs' ?_).le
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
        linarith [hstep k, hs.2])
    rwa [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable ..),
      intervalIntegral.integral_const, smul_eq_mul, hstep, Real.norm_eq_abs, abs_of_pos hd] at h
  apply (Finset.abs_sum_le_sum_abs ..).trans_lt
  apply (Finset.sum_le_sum hterm).trans_lt
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    (n:ℝ)*(b*d) = b*T := by rw [← hend]; ring
    _ < ε := by dsimp [b]; field_simp; linarith

end WXZ.Occupation
