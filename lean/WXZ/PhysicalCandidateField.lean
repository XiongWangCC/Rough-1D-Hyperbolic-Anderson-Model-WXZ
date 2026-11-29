import WXZ.JointNoiseRepresentative
import WXZ.PhysicalTensorMeasurable

/-! A jointly measurable representative of the chaos series and the Bochner
integrability needed to test it in space and to convolve it in time. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {H : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P) (hlo : -(1 / 4 : ℝ) < H) (hhi : H < cap)

private theorem exists_physicalCandidateField :
    ∃ u : SquareIntegrableField P,
      Measurable (fun z : (ℝ × ℝ) × Ω => u.sample z.1.1 z.1.2 z.2) ∧
      (∀ t x, Measurable[W.noiseSigma] (u.sample t x)) ∧
      ∀ t x, u.value t x = physicalChaosCandidate W hlo hhi t.toNNReal x :=
  exists_squareIntegrableField_of_noiseL2 W _ (stronglyMeasurable_physicalChaosCandidate hlo hhi W)
    (fun z => physicalChaosCandidate_mem_noiseL2 W hlo hhi z.1 z.2)

/-- The L² class at negative times equals the zero-time class. The chosen sample
is jointly measurable on the manuscript's entire parameter space. -/
def physicalCandidateField : SquareIntegrableField P := (exists_physicalCandidateField W hlo hhi).choose

theorem physicalCandidateField_joint :
    Measurable (fun z : (ℝ × ℝ) × Ω => (physicalCandidateField W hlo hhi).sample z.1.1 z.1.2 z.2) :=
  (exists_physicalCandidateField W hlo hhi).choose_spec.1

theorem physicalCandidateField_noise_measurable (t x : ℝ) :
    Measurable[W.noiseSigma] ((physicalCandidateField W hlo hhi).sample t x) :=
  (exists_physicalCandidateField W hlo hhi).choose_spec.2.1 t x

theorem physicalCandidateField_value (t x : ℝ) :
    (physicalCandidateField W hlo hhi).value t x = physicalChaosCandidate W hlo hhi t.toNNReal x :=
  (exists_physicalCandidateField W hlo hhi).choose_spec.2.2 t x

/-- A uniform second-moment norm bound on each finite time strip, for all spatial points. -/
theorem physicalCandidateField_strip_bound (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → ∀ x, ‖(physicalCandidateField W hlo hhi).value t x‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := physicalChaosTerm_strip_bound W hlo hhi T.toNNReal
  let b (n : ℕ) := B^n / (n.factorial : ℝ) ^ (H+1/2)
  have hs : Summable b := summable_pow_div_factorial_rpow hB (by linarith : 0 < H + 1/2)
  refine ⟨∑' n, b n, tsum_nonneg (fun n => by dsimp [b]; positivity), fun t ht x => ?_⟩
  have bound := fun n => hb n t.toNNReal (Real.toNNReal_le_toNNReal ht) x
  have hi := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound hs
  rw [physicalCandidateField_value, physicalChaosCandidate]
  exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum bound hs)

private theorem stronglyMeasurable_value :
    StronglyMeasurable (fun z : ℝ × ℝ => (physicalCandidateField W hlo hhi).value z.1 z.2) := by
  let q (z : ℝ × ℝ) : ℝ≥0 × ℝ := (z.1.toNNReal, z.2)
  have hq : Measurable q := (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hm := (stronglyMeasurable_physicalChaosCandidate hlo hhi W).comp_measurable hq
  rw [show (fun z : ℝ × ℝ => (physicalCandidateField W hlo hhi).value z.1 z.2) =
    ((fun z : ℝ≥0 × ℝ => physicalChaosCandidate W hlo hhi z.1 z.2) ∘ q) from
    funext (fun z => physicalCandidateField_value W hlo hhi z.1 z.2)]
  exact hm

theorem physicalCandidateField_test_integrable (φ : SchwartzMap ℝ ℝ) (t : ℝ) :
    Integrable (fun x => φ x • ((physicalCandidateField W hlo hhi).value t x - unitField P)) := by
  obtain ⟨C, _, hC⟩ := physicalCandidateField_strip_bound W hlo hhi t
  have hu := (stronglyMeasurable_value W hlo hhi).comp_measurable
    (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => (t, x)))
  have hb := ((φ.integrable (μ := volume)).norm).mul_const (C + ‖unitField P‖)
  apply hb.mono' ((φ.continuous.measurable.stronglyMeasurable.smul
    (hu.sub stronglyMeasurable_const)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖φ x • ((physicalCandidateField W hlo hhi).value t x - unitField P)‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hC t le_rfl x) le_rfl)) (norm_nonneg _)

theorem physicalCandidateField_time_integrable (t x y : ℝ) :
    IntegrableOn (fun s => waveKernel (t-s) (x-y) • (physicalCandidateField W hlo hhi).value s y)
      (Ioc 0 t) := by
  obtain ⟨C, hC, hb⟩ := physicalCandidateField_strip_bound W hlo hhi t
  have hu := (stronglyMeasurable_value W hlo hhi).comp_measurable
    (measurable_id.prodMk measurable_const : Measurable (fun s : ℝ => (s, y)))
  have hset : MeasurableSet {s : ℝ | -(t-s) < x-y ∧ x-y < t-s} :=
    (measurableSet_lt (measurable_const.sub measurable_id).neg measurable_const).inter
      (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
  have hw : Measurable (fun s => waveKernel (t-s) (x-y)) := measurable_const.indicator hset
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc 0 t) := integrableOn_const measure_Ioc_lt_top.ne
  apply hi.mono' ((hw.stronglyMeasurable.smul hu).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  change ‖waveKernel (t-s) (x-y) • (physicalCandidateField W hlo hhi).value s y‖ ≤ C
  by_cases h : x-y ∈ Ioo (-(t-s)) (t-s)
  · simp only [waveKernel, indicator_of_mem h, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith [hb s hs.2 y, norm_nonneg ((physicalCandidateField W hlo hhi).value s y)]
  · simp only [waveKernel, indicator_of_notMem h, zero_smul, norm_zero]; exact hC

end WXZ
