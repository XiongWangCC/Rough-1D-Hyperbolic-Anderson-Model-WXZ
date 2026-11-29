import WXZ.WienerItoDecomposition
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Extension of the finite Wick-polynomial hypercontractive estimate to the
closed homogeneous chaos and its Wiener–Itô integrals. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace WXZ
variable {cap : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} (W : SpatialGaussianField H P)

/-- The finite-dimensional analytic input at a fixed order and exponent.
Using the extended norm also requires every finite Wick sum to have finite p-norm. -/
def FiniteWickHypercontractivity (n : ℕ) (p : ℝ) : Prop :=
  ∀ F ∈ Submodule.span ℝ (Set.range (observableWickPower W n)),
    eLpNorm ((F : NoiseL2 W).val : Ω → ℝ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((p - 1) ^ ((n : ℝ) / 2) * ‖F.val‖)

/-- The sharp constant on finite same-order Wick sums persists in their L² closure. -/
theorem homogeneousChaos_hypercontractivity_of_finite {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (hfin : FiniteWickHypercontractivity W n p) (F : homogeneousChaos W n) :
    MemLp (F.val.val : Ω → ℝ) (ENNReal.ofReal p) P ∧
      lpNorm (F.val.val : Ω → ℝ) (ENNReal.ofReal p) P ≤
        (p - 1) ^ ((n : ℝ) / 2) * ‖F.val.val‖ := by
  have hF : F.val ∈ closure (Submodule.span ℝ (Set.range (observableWickPower W n)) :
      Set (NoiseL2 W)) := F.property
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hF
  have hL2 : Tendsto (fun k => (a k).val) atTop (𝓝 F.val.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlim
  let C := (p - 1) ^ ((n : ℝ) / 2)
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  have hb : Tendsto (fun k => ENNReal.ofReal (C * ‖(a k).val‖)) atTop
      (𝓝 (ENNReal.ofReal (C * ‖F.val.val‖))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hL2.norm)
  have hbound : eLpNorm (F.val.val : Ω → ℝ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C * ‖F.val.val‖) := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    have hmeas : TendstoInMeasure P (fun k => ((a k).val : Ω → ℝ)) atTop (F.val.val : Ω → ℝ) :=
      tendstoInMeasure_of_tendsto_Lp (p := 2) (f := fun k => (a k).val) (g := F.val.val) hL2
    refine eLpNorm_le_of_tendstoInMeasure (p := ENNReal.ofReal p) (C := r) ?_ hmeas
      (fun k => Lp.aestronglyMeasurable (a k).val)
    filter_upwards [hb.eventually_lt_const hr] with k hk
    exact (hfin (a k) (ha k)).trans hk.le
  refine ⟨hbound.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _)))

/-- The paper's factorial estimate for every completed symmetric kernel,
conditional only on the finite Wick-polynomial inequality. -/
theorem spectralWienerIto_hypercontractivity_of_finite (hhi : H < cap) {n : ℕ} {p : ℝ}
    (hp : 2 ≤ p) (hfin : FiniteWickHypercontractivity W n p)
    (f : symmetricSpectralPower H n) :
    MemLp (spectralWienerIto W hhi n f : Ω → ℝ) (ENNReal.ofReal p) P ∧
      lpNorm (spectralWienerIto W hhi n f : Ω → ℝ) (ENNReal.ofReal p) P ≤
        (p - 1) ^ ((n : ℝ) / 2) * Real.sqrt n.factorial * ‖f‖ := by
  obtain ⟨F, hF⟩ := spectralWienerIto_mem_homogeneousChaos W hhi n f
  have h := homogeneousChaos_hypercontractivity_of_finite W hp hfin F
  rw [hF] at h
  have he := congrArg Real.sqrt (spectralWienerIto_norm_sq W hhi n f)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at he
  rw [he, ← mul_assoc] at h
  exact h

end WXZ
