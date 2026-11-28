import WXZ.Manuscript
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compact smooth real tests provide normalized weak Sobolev profiles. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace WXZ

/-- Any nonzero smooth compact test can be normalized for the variational problem. -/
theorem exists_unitProfile_of_compact_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hn : ∃ x, f x ≠ 0) :
    ∃ (g : UnitProfile) (c : ℝ), 0 < c ∧ g.g =ᵐ[volume] (fun x => c * f x) ∧
      g.dg =ᵐ[volume] (fun x => c * deriv f x) := by
  have fm : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have dm : MemLp (deriv f) 2 volume :=
    (hf.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  let u := fm.toLp f
  let d := dm.toLp (deriv f)
  have hu : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hz' : f =ᵐ[volume] (fun _ => (0 : ℝ)) := by
      apply fm.coeFn_toLp.symm.trans
      change ⇑u =ᵐ[volume] _
      rw [hz]
      exact Lp.coeFn_zero _ _ _
    obtain ⟨x,hx⟩ := hn
    exact hx (congrFun (Measure.eq_of_ae_eq hz' hf.continuous continuous_const) x)
  let c := ‖u‖⁻¹
  have cu : (⇑(c • u) : ℝ → ℝ) =ᵐ[volume] (fun x => c * f x) :=
    (Lp.coeFn_smul c u).trans (fm.coeFn_toLp.const_smul c)
  have cd : (⇑(c • d) : ℝ → ℝ) =ᵐ[volume] (fun x => c * deriv f x) :=
    (Lp.coeFn_smul c d).trans (dm.coeFn_toLp.const_smul c)
  refine ⟨⟨c • u, c • d, ?_, ?_⟩, c, inv_pos.mpr hu, cu, cd⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu)]
    exact inv_mul_cancel₀ hu.ne'
  · intro φ hφ hφc
    have φm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
    have φdm : MemLp (deriv φ) 2 volume :=
      (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hφc.deriv
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
      (fm.integrable_mul φdm) (dm.integrable_mul φm) (fm.integrable_mul φm)
    calc
      _ = ∫ x, c * (f x * deriv φ x) := integral_congr_ae (by
        filter_upwards [cu] with x hx
        rw [hx, mul_assoc])
      _ = -(∫ x, c * (deriv f x * φ x)) := by rw [integral_const_mul, integral_const_mul, hibp, mul_neg]
      _ = _ := congrArg Neg.neg (integral_congr_ae (by
        filter_upwards [cd] with x hx
        rw [hx, mul_assoc]))

/-- In particular the variational test class contains a normalized compact smooth bump. -/
theorem unitProfile_nonempty : Nonempty UnitProfile := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨g, _, _, _, _⟩ := exists_unitProfile_of_compact_test b.contDiff b.hasCompactSupport
    ⟨0, ne_of_gt (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos))⟩
  exact ⟨g⟩

end WXZ
