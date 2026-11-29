import WXZ.ScoreDensityTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! A finite score forces an actual Lebesgue density. This excludes singular
probabilities, including singular continuous measures, at every finite cost. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace WXZ.Occupation

private theorem density_of_tests (μ : ProbabilityMeasure ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    (ht : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ x, q x ∂(μ : Measure ℝ)) = ∫ x, q x*w x) :
    (∀ x, 0 ≤ w x) ∧ (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (w x)) := by
  let ν := (μ : Measure ℝ)+volume
  have hμ : (μ : Measure ℝ) ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right _
  have hv : (volume : Measure ℝ) ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' _
  let A := (μ : Measure ℝ).rnDeriv ν
  let B := (volume : Measure ℝ).rnDeriv ν
  have hA : LocallyIntegrable (fun x => (A x).toReal) ν := locallyIntegrable_iff.mpr
    (fun _ _ => Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hB : LocallyIntegrable (fun x => (B x).toReal) ν := locallyIntegrable_iff.mpr
    (fun _ h => Measure.integrableOn_toReal_rnDeriv h.measure_lt_top.ne)
  have hEq : (fun x => (A x).toReal) =ᵐ[ν] (fun x => (B x).toReal*w x) := by
    apply ae_eq_of_integral_contDiff_smul_eq hA (hB.mul_continuous hw)
    intro q hq hc
    simp only [smul_eq_mul]
    calc
      _ = ∫ x, (A x).toReal*q x ∂ν := integral_congr_ae (.of_forall fun _ => mul_comm ..)
      _ = ∫ x, q x ∂(μ : Measure ℝ) := integral_toReal_rnDeriv_mul hμ
      _ = ∫ x, q x*w x := ht q hq hc
      _ = ∫ x, (B x).toReal*(q x*w x) ∂ν := (integral_toReal_rnDeriv_mul hv).symm
      _ = _ := integral_congr_ae (.of_forall fun x => by ring)
  have hpos : ∀ᵐ x ∂volume, 0 ≤ w x := by
    filter_upwards [hv.ae_le hEq,Measure.rnDeriv_pos hv,hv.ae_le (Measure.rnDeriv_lt_top volume ν)] with x h h1 h2
    exact nonneg_of_mul_nonneg_right (h ▸ ENNReal.toReal_nonneg) (ENNReal.toReal_pos h1.ne' h2.ne)
  have hevery : w = fun x => max (w x) 0 :=
    Measure.eq_of_ae_eq (hpos.mono fun x hx => (max_eq_left hx).symm) hw (hw.max continuous_const)
  refine ⟨fun x => (le_max_right _ _).trans_eq (congrFun hevery x).symm,?_⟩
  have hmeas : Measurable (fun x => ENNReal.ofReal (w x)) := hw.measurable.ennreal_ofReal
  calc
    _ = ν.withDensity A := (Measure.withDensity_rnDeriv_eq _ _ hμ).symm
    _ = ν.withDensity (B * (fun x => ENNReal.ofReal (w x))) := by
      apply withDensity_congr_ae
      filter_upwards [hEq,Measure.rnDeriv_lt_top (μ : Measure ℝ) ν,Measure.rnDeriv_lt_top volume ν] with x hx ha hb
      change A x = B x * ENNReal.ofReal (w x)
      rw [← ENNReal.ofReal_toReal (show A x ≠ ⊤ from ha.ne),hx,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (show B x ≠ ⊤ from hb.ne)]
    _ = _ := by rw [withDensity_mul ν (Measure.measurable_rnDeriv volume ν) hmeas,
      show ν.withDensity B = volume from Measure.withDensity_rnDeriv_eq _ _ hv]

theorem scoreDensity_represents {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)]
    {s : Lp ℝ 2 (μ : Measure ℝ)} (hs : HasProbabilityScore μ s) :
    (∀ x, 0 ≤ scoreDensity μ s x) ∧
      (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (scoreDensity μ s x)) :=
  density_of_tests μ (continuous_scoreDensity μ s) (scoreDensity_test μ hs)

theorem localGenerator_of_not_absolutelyContinuous (μ : ProbabilityMeasure ℝ)
    (hs : ¬ (μ : Measure ℝ) ≪ volume) (b : ℝ) : HasLocalGenerator (occupationPoint μ) b := by
  by_contra hb
  let : NullSingletonClass (μ : Measure ℝ) := no_atoms_of_no_local hb
  obtain ⟨s,_,hs'⟩ := probability_score_exists μ (score_bound_of_no_local μ hb)
  exact hs ((scoreDensity_represents hs').2 ▸ withDensity_absolutelyContinuous _ _)

end WXZ.Occupation
