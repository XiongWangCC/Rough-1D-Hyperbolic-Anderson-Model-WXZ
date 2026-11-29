import WXZ.GlobalSolvability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The scalar spectral criterion and the two parameter windows of Remark 1.5. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace WXZ

private def thresholdWeight (a s x : ℝ) := |x| ^ a / (1 + x^2) ^ s

private theorem thresholdWeight_tail {a s x : ℝ} (hs : 0 < s) (hx : 1 < x) :
    thresholdWeight a s x ≤ x^(a-2*s) ∧
    x^(a-2*s) ≤ 2^s * thresholdWeight a s x := by
  have hp : 0 < x := by linarith
  have hpow : (x^2 : ℝ)^s = x^(2*s) := by rw [← Real.rpow_two, ← Real.rpow_mul hp.le]
  have hd : 0 < (1+x^2)^s := by positivity
  unfold thresholdWeight
  rw [abs_of_pos hp, Real.rpow_sub hp, ← hpow]
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (sq_nonneg _) (by linarith) hs.le)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hd]
    have h := Real.rpow_le_rpow (show 0 ≤ 1+x^2 by positivity)
      (show 1+x^2 ≤ 2*x^2 by nlinarith) hs.le
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _)] at h
    calc
      _ ≤ x^a * ((2:ℝ)^s * (x^2)^s) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

/-- Finiteness of the spectral integral in Remark 1.5, including both critical exponents. -/
theorem spectralThreshold_iff {H s : ℝ} (hH : H < 1) (hs : 0 < s) :
    Integrable (fun x : ℝ => |x|^(1-2*H) / (1+x^2)^s) ↔ 1-s < H := by
  let a := 1-2*H
  let f := thresholdWeight a s
  have hm : Measurable f := by change Measurable (fun x : ℝ => |x|^a / (1+x^2)^s); fun_prop
  have hf (x : ℝ) : 0 ≤ f x := by dsimp [f, thresholdWeight]; positivity
  change Integrable f ↔ _
  constructor
  · intro hi
    have ht : IntegrableOn (fun x : ℝ => x^(a-2*s)) (Ioi 1) := by
      apply (hi.const_mul ((2:ℝ)^s)).integrableOn.mono_nonneg (by fun_prop)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        exact Real.rpow_nonneg (by exact le_trans zero_le_one hx.le) _
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        exact (thresholdWeight_tail hs hx).2
    have := (integrableOn_Ioi_rpow_iff zero_lt_one).1 ht
    dsimp [a] at this
    linarith
  · intro h
    have ht := (integrableOn_Ioi_rpow_iff (s := a-2*s) zero_lt_one).2 (by dsimp [a]; linarith)
    have hn := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := a) zero_lt_one).2
      (by dsimp [a]; linarith)
    have hpos : IntegrableOn f (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num), integrableOn_union]
      constructor
      · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        apply hn.mono_nonneg hm.aestronglyMeasurable (.of_forall hf)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        change |x|^a / (1+x^2)^s ≤ x^a
        rw [abs_of_pos hx.1]
        exact div_le_self (Real.rpow_nonneg hx.1.le _) (Real.one_le_rpow (by nlinarith [sq_nonneg x]) hs.le)
      · apply ht.mono_nonneg hm.aestronglyMeasurable (.of_forall hf)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        exact (thresholdWeight_tail hs hx).1
    have hneg : IntegrableOn f (Iic 0) := by
      have hc : IntegrableOn f (Ici 0) := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
      have hn := IntegrableOn.comp_neg_Iic (c := (0:ℝ)) (f := f) (by simpa only [neg_zero] using hc : IntegrableOn f (Ici (-(0:ℝ))) volume)
      change IntegrableOn (fun x : ℝ => |x|^a / (1+x^2)^s) (Iic 0)
      simpa only [f, thresholdWeight, neg_zero, abs_neg, neg_sq] using hn
    simpa using hneg.union hpos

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
