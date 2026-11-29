import WXZ.OccupationSequences
import Mathlib.Probability.CDF

/-! Real probabilities as monotone images of the same uniform rank variable.
The inverse distribution function also represents all relative test integrals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WXZ.Occupation

abbrev Rank := Ioo (0 : ℝ) 1

instance rankMeasureSpace : MeasureSpace Rank := Measure.Subtype.measureSpace

instance rankProbability : IsProbabilityMeasure (volume : Measure Rank) := by
  constructor
  rw [← volume_image_subtype_coe measurableSet_Ioo, image_univ, Subtype.range_coe, Real.volume_Ioo]
  norm_num

def quantile (μ : ProbabilityMeasure ℝ) (u : Rank) : ℝ :=
  sInf {x : ℝ | (u : ℝ) ≤ cdf (μ : Measure ℝ) x}

theorem quantile_le_iff (μ : ProbabilityMeasure ℝ) (u : Rank) (x : ℝ) :
    quantile μ u ≤ x ↔ (u : ℝ) ≤ cdf (μ : Measure ℝ) x := by
  let F := cdf (μ : Measure ℝ)
  let S := {y : ℝ | (u:ℝ) ≤ F y}
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot (μ : Measure ℝ)).eventually_lt_const u.property.1).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop (μ : Measure ℝ)).eventually_const_lt u.property.2).exists
  have hne : S.Nonempty := ⟨b,hb.le⟩
  have hbd : BddBelow S := ⟨a,fun y hy => by
    by_contra! h
    exact (not_lt_of_ge hy) ((F.mono h.le).trans_lt ha)⟩
  refine ⟨fun hx => ?_,csInf_le hbd⟩
  rw [← F.iInf_Ioi_eq x]
  apply le_ciInf
  intro r
  obtain ⟨z,hz,hzr⟩ := exists_lt_of_csInf_lt hne (hx.trans_lt r.property)
  exact le_trans hz (F.mono hzr.le)

theorem monotone_quantile (μ : ProbabilityMeasure ℝ) : Monotone (quantile μ) :=
  fun u v huv => (quantile_le_iff ..).mpr ((show (u : ℝ) ≤ (v : ℝ) from huv).trans ((quantile_le_iff μ v _).mp le_rfl))

theorem measurePreserving_quantile (μ : ProbabilityMeasure ℝ) :
    MeasurePreserving (quantile μ) volume (μ : Measure ℝ) := by
  have hm := (monotone_quantile μ).measurable
  refine ⟨hm,Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  rw [Measure.map_apply hm measurableSet_Iic,← ofReal_cdf]
  let c := cdf (μ : Measure ℝ) x
  have hp : quantile μ ⁻¹' Iic x = ((↑) : Rank → ℝ) ⁻¹' Iic c := by
    ext u; exact quantile_le_iff μ u x
  rw [hp,volume_preimage_coe measurableSet_Ioo.nullMeasurableSet measurableSet_Iic]
  have hae : Iic c ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 c := by
    filter_upwards [(Set.countable_singleton (1:ℝ)).ae_notMem (volume : Measure ℝ)] with y hy
    apply propext
    change (y ≤ c ∧ 0 < y ∧ y < 1) ↔ 0 < y ∧ y ≤ c
    constructor
    · rintro ⟨h,h',_⟩; exact ⟨h',h⟩
    · rintro ⟨h',h⟩; exact ⟨h,h',(h.trans (cdf_le_one _ _)).lt_of_ne hy⟩
  rw [measure_congr hae,Real.volume_Ioc,sub_zero]

theorem testIntegral_quantile (μ : ProbabilityMeasure ℝ) (q : RelativeTest) :
    testIntegral q μ = ∫ u : Fin (q.1+2) → Rank,
      q.2 (fun j => quantile μ (u 0)-quantile μ (u j.succ)) ∂Measure.pi (fun _ => volume) := by
  have hm := measurePreserving_pi (fun _ : Fin (q.1+2) => (volume : Measure Rank))
    (fun _ => (μ : Measure ℝ)) (fun _ => measurePreserving_quantile μ)
  let f := fun x : Fin (q.1+2) → ℝ => q.2 (fun j => x 0-x j.succ)
  have hf : Continuous f := q.2.continuous.comp (continuous_pi fun j => (continuous_apply 0).sub (continuous_apply j.succ))
  change (∫ x, f x ∂Measure.pi (fun _ => (μ : Measure ℝ))) = _
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]

end WXZ.Occupation
