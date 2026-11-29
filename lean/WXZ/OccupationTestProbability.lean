import WXZ.ContinuousOccupationTilt
import WXZ.OccupationCoordinates

/-! Exponential probability estimates on tests of the normalized path occupation measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WXZ.BrownianModel

def occupationTest (V : ℝ → ℝ) (i : Fin 2) (T : ℝ≥0) (ω : Sample) : ℝ :=
  ∫ x, V x ∂Occupation.normalizedMeasure (realPath i ω) T

theorem occupationTest_time {V : ℝ → ℝ} (hV : Measurable V) (i : Fin 2) (T : ℝ≥0) (ω : Sample) :
    occupationTest V i T ω = (T:ℝ)⁻¹ * ∫ s in 0..(T:ℝ), V (realPath i ω s) := by
  have hp : Measurable (realPath i ω) := ((continuous_brownian (ω (.inl i))).comp continuous_real_toNNReal).measurable
  rw [occupationTest, Occupation.normalizedMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr T.coe_nonneg), smul_eq_mul, Occupation.occupationMeasure,
    integral_map hp.aemeasurable hV.aestronglyMeasurable, intervalIntegral.integral_of_le T.coe_nonneg]

theorem measurable_occupationTest {V : ℝ → ℝ} (hV : Measurable V) (i : Fin 2) (T : ℝ≥0) :
    Measurable (occupationTest V i T) := by
  simp_rw [funext (occupationTest_time hV i T), intervalIntegral.integral_of_le T.coe_nonneg]
  exact ((hV.comp (measurable_realPath i)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) (T:ℝ)))).measurable.const_mul _

/-- The actual normalized occupation measure satisfies an exponential bound
against each fixed smooth positive test at every positive time. -/
theorem occupation_generator_superlevel {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (hs : HasCompactSupport v)
    (hpos : ∀ x, 0 ≤ v x) {C : ℝ} (hC : ∀ x, 1+v x ≤ C) (i : Fin 2) {T : ℝ≥0} (hT : 0 < T) (b : ℝ) :
    law {ω | b ≤ occupationTest (generatorPotential (fun x => 1+v x)) i T ω} ≤
      ENNReal.ofReal (C * Real.exp (-(T:ℝ)*b)) := by
  let V := generatorPotential (fun x => 1+v x)
  have hV : Continuous V := by
    change Continuous (fun x => -iteratedDeriv 2 (fun y => 1+v y) x / (2*(1+v x)))
    simp only [iteratedDeriv_const_add (by decide : 0 < 2)]
    exact (hv.continuous_iteratedDeriv 2 (by norm_num)).neg.div
      (continuous_const.mul (continuous_const.add hv.continuous)) (fun x => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (by linarith [hpos x] : 1+v x ≠ 0))
  let Z := fun ω => ENNReal.ofReal (Real.exp ((T:ℝ)*occupationTest V i T ω))
  have hm : Measurable Z := (((measurable_occupationTest hV.measurable i T).const_mul _).exp).ennreal_ofReal
  have hτ : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
  have hI : ∫⁻ ω, Z ω ∂law ≤ ENNReal.ofReal C := by
    unfold Z
    simp_rw [occupationTest_time hV.measurable,← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]
    simpa only [V,generatorPotential,iteratedDeriv_const_add (by decide : 0 < 2)] using
      smooth_occupation_exponential hv hs hpos hC i T
  have hprob := meas_ge_le_lintegral_div (μ := law) hm.aemeasurable (ENNReal.ofReal_pos.mpr (Real.exp_pos ((T:ℝ)*b))).ne' ENNReal.ofReal_ne_top
  have he : {ω | b ≤ occupationTest V i T ω} =
      {ω | ENNReal.ofReal (Real.exp ((T:ℝ)*b)) ≤ Z ω} := by
    ext ω
    simp [Z, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, hτ]
  change law {ω | b ≤ occupationTest V i T ω} ≤ _
  rw [he]
  apply hprob.trans
  calc
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (Real.exp ((T:ℝ)*b)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _),neg_mul,Real.exp_neg,div_eq_mul_inv]

/-- A simultaneous scan over finitely many choices loses at most their
cardinality. The family and its positions may depend on the observation time. -/
theorem finite_occupation_generator_superlevel {ι : Type*} (J : Finset ι) (v : ι → ℝ → ℝ)
    (hv : ∀ j ∈ J, ContDiff ℝ 3 (v j)) (hs : ∀ j ∈ J, HasCompactSupport (v j))
    (hpos : ∀ j ∈ J, ∀ x, 0 ≤ v j x) {C : ℝ} (hC : ∀ j ∈ J, ∀ x, 1+v j x ≤ C)
    (i : Fin 2) {T : ℝ≥0} (hT : 0 < T) (b : ℝ) :
    law (⋃ j ∈ J, {ω | b ≤ occupationTest (generatorPotential (fun x => 1+v j x)) i T ω}) ≤
      J.card * ENNReal.ofReal (C * Real.exp (-(T:ℝ)*b)) := by
  apply (measure_biUnion_finset_le ..).trans
  apply (Finset.sum_le_sum fun j hj => occupation_generator_superlevel (hv j hj) (hs j hj)
    (hpos j hj) (hC j hj) i hT b).trans_eq
  simp [nsmul_eq_mul]

end WXZ.BrownianModel
