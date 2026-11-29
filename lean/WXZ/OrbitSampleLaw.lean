import WXZ.FiniteGraphMoments
/-! A sampled point retains its component index. A separate label accounts
for escaped mass. Two samples interact only within the same named component. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation

def OrbitLabel (ι : Type*) := Option ι
instance : MeasurableSpace (OrbitLabel ι) := ⊤
instance : DiscreteMeasurableSpace (OrbitLabel ι) := ⟨fun _ => trivial⟩
instance [Countable ι] : Countable (OrbitLabel ι) := inferInstanceAs (Countable (Option ι))
abbrev OrbitSample (ι : Type*) := OrbitLabel ι × ℝ

def tag (i : ι) (x : ℝ) : OrbitSample ι := (some i,x)
def fiber (i : ι) : Set (OrbitSample ι) := {a | a.1 = (some i : OrbitLabel ι)}

theorem measurable_tag (i : ι) : Measurable (tag i) := measurable_const.prodMk measurable_id
theorem measurableSet_fiber (i : ι) : MeasurableSet (fiber i) := measurableSet_eq.preimage measurable_fst

def orbitSampleLaw {ι : Type*} (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ) : Measure (OrbitSample ι) :=
  ENNReal.ofReal (1-∑' i, (m i:ℝ)) • Measure.dirac ((none,0) : OrbitSample ι) +
    Measure.sum (fun i => (m i • (μ i : Measure ℝ)).map (tag i))

theorem orbitSample_probability {ι : Type*} (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1) :
    IsProbabilityMeasure (orbitSampleLaw m μ) := by
  constructor
  simp only [orbitSampleLaw,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,Measure.sum_apply _ MeasurableSet.univ,Measure.map_apply (measurable_tag _) MeasurableSet.univ,
    preimage_univ,measure_univ,ENNReal.smul_def]
  have ht := ENNReal.ofReal_tsum_of_nonneg (fun i => (m i).coe_nonneg) hm
  simp only [ENNReal.ofReal_coe_nnreal] at ht
  rw [← ht,← ENNReal.ofReal_add (sub_nonneg.mpr h1) (tsum_nonneg fun i => (m i).coe_nonneg)]
  simp

theorem orbitSample_restrict {ι : Type*} (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ) (i : ι) :
    (orbitSampleLaw m μ).restrict (fiber i) = (m i • (μ i : Measure ℝ)).map (tag i) := by
  classical
  rw [orbitSampleLaw,Measure.restrict_add,Measure.restrict_smul,restrict_dirac' (measurableSet_fiber _),
    ite_eq_right (show ((none,0) : OrbitSample ι) ∉ fiber i by change (none : Option ι) ≠ some i; simp),smul_zero,zero_add,
    Measure.restrict_sum _ (measurableSet_fiber i)]
  have he (j : ι) : ((m j • (μ j : Measure ℝ)).map (tag j)).restrict (fiber i) =
      if j = i then (m i • (μ i : Measure ℝ)).map (tag i) else 0 := by
    rw [Measure.restrict_map (measurable_tag _) (measurableSet_fiber i)]
    by_cases h : j = i
    · subst j; simp [fiber,tag,OrbitLabel]
    · simp [fiber,tag,OrbitLabel,h]
  simp_rw [he]
  ext s hs
  rw [Measure.sum_apply _ hs,tsum_eq_single i]
  · simp
  · intro j hj; simp [hj]

def orbitEdge {ι : Type*} (f : LocalTest) (a b : OrbitSample ι) : ℝ := by
  classical exact if a.1 = b.1 ∧ a.1 ≠ (none : OrbitLabel ι) then f (a.2-b.2) else 0

@[simp] theorem orbitEdge_tag (f : LocalTest) (i : ι) (x y : ℝ) :
    orbitEdge f (tag i x) (tag i y) = f (x-y) := by simp [orbitEdge,tag,OrbitLabel]

theorem measurable_orbitEdge {ι : Type*} [Countable ι] (f : LocalTest) :
    Measurable (fun z : OrbitSample ι × OrbitSample ι => orbitEdge f z.1 z.2) := by
  classical
  apply Measurable.ite _ (f.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub
    (measurable_snd.comp measurable_snd))) measurable_const
  apply MeasurableSet.inter (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
  exact (measurableSet_eq.preimage (measurable_fst.comp measurable_fst)).compl

theorem orbitEdge_bound (f : LocalTest) (a b : OrbitSample ι) :
    ‖orbitEdge f a b‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  classical
  unfold orbitEdge
  split_ifs
  · exact f.toBoundedContinuousFunction.norm_coe_le_norm _
  · simp

end WXZ.Occupation
