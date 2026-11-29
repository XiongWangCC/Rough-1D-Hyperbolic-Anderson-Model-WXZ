import WXZ.OccupationLaplaceUpper
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! All orders of relative-coordinate tests. The closure of probability coordinates
is compact by Tychonoff. Identifying all its limits as families is a separate theorem. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ZeroAtInfty Topology
namespace WXZ.Occupation
variable {cap : ℝ} [Fact (cap ≤ 1)]

abbrev RelativeTest := Σ n : ℕ, C₀((Fin (n+1) → ℝ), ℝ)

def testIntegral (q : RelativeTest) (μ : Measure ℝ) : ℝ :=
  ∫ x : Fin (q.1+2) → ℝ, q.2 (fun j => x 0 - x j.succ) ∂Measure.pi (fun _ => μ)

theorem testIntegral_bound (q : RelativeTest) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖testIntegral q μ‖ ≤ ‖q.2.toBCF‖ * (μ.real univ)^(q.1+2) := by
  unfold testIntegral
  apply (norm_integral_le_of_norm_le_const (.of_forall fun x => q.2.toBCF.norm_coe_le_norm _)).trans_eq
  simp [Measure.real, Measure.pi_univ]

/-- Every coordinate of a probability belongs to its own closed, bounded interval. -/
abbrev CoordinateBox := (q : RelativeTest) → Icc (-‖q.2.toBCF‖) ‖q.2.toBCF‖

def probabilityCoordinates (μ : ProbabilityMeasure ℝ) : CoordinateBox := fun q =>
  ⟨testIntegral q μ, abs_le.mp (by simpa [Real.norm_eq_abs] using testIntegral_bound q μ)⟩

/-- Bounded test coordinates of an indexed family before identifying its
limit in the compact closure. The total mass controls all test orders. -/
theorem family_test_bound {ι : Type*} (η : ι → Measure ℝ) [∀ j, IsFiniteMeasure (η j)]
    (hs : Summable fun j => (η j).real univ) (hm : ∑' j, (η j).real univ ≤ 1)
    (q : RelativeTest) :
    Summable (fun j => testIntegral q (η j)) ∧ ‖∑' j, testIntegral q (η j)‖ ≤ ‖q.2.toBCF‖ := by
  have hb (j) : ‖testIntegral q (η j)‖ ≤ ‖q.2.toBCF‖ * (η j).real univ := by
    have h1 := (hs.le_tsum j (fun _ _ => ENNReal.toReal_nonneg)).trans hm
    have h0 : 0 ≤ (η j).real univ := ENNReal.toReal_nonneg
    have hp : (η j).real univ ^ (q.1+1) ≤ 1 := pow_le_one₀ h0 h1
    exact (testIntegral_bound q (η j)).trans (mul_le_mul_of_nonneg_left (by
      rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right hp h0) (norm_nonneg _))
  have hg := hs.mul_left ‖q.2.toBCF‖
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hg
  refine ⟨h.of_norm, (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum hb hg).trans ?_)⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (mul_one _)

/-- Compact closure inside the product of all relative-coordinate test intervals. -/
def CoordinateClosure := closure (range probabilityCoordinates)

instance : CompactSpace CoordinateClosure := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def occupationPoint (μ : ProbabilityMeasure ℝ) : CoordinateClosure :=
  ⟨probabilityCoordinates μ, subset_closure (mem_range_self μ)⟩

def bandTest {H : ℝ} (hH : H < cap) (R : ℝ) : RelativeTest :=
  ⟨0, ⟨⟨fun v => (finiteBandKernel H R (v 0)).re,
    Complex.continuous_re.comp ((finiteBandKernel_continuous hH R).comp (continuous_apply 0))⟩, by
    let e := Homeomorph.funUnique (Fin 1) ℝ
    exact ((Complex.continuous_re.tendsto 0).comp (finiteBandKernel_zero_at_infty H R)).comp
      (show Tendsto e (cocompact _) (cocompact _) from e.map_cocompact.le)⟩⟩

theorem bandTest_integral {H : ℝ} (hH : H < cap) (R : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    testIntegral (bandTest hH R) μ = bandEnergy H R μ := by
  let k := finiteBandKernel H R
  have hk : Integrable (fun z : ℝ × ℝ => k (z.1-z.2)) (μ.prod μ) := by
    let Z : C₀(ℝ, ℂ) := ⟨⟨k,finiteBandKernel_continuous hH R⟩,finiteBandKernel_zero_at_infty H R⟩
    apply (integrable_const ‖Z.toBCF‖).mono' (((finiteBandKernel_continuous hH R).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
    exact .of_forall fun z => Z.toBCF.norm_coe_le_norm _
  calc
    _ = ∫ z : ℝ × ℝ, (k (z.1-z.2)).re ∂μ.prod μ :=
      (measurePreserving_finTwoArrow μ).integral_comp' (fun z => (k (z.1-z.2)).re)
    _ = _ := by
      rw [← RCLike.re_eq_complex_re, integral_re hk, ← bandEnergy_eq_spatial hH R μ]
      rfl

def extendedBandFunctional {H : ℝ} (hH : H < cap) (R : ℝ) (p : CoordinateClosure) : ℝ :=
  Real.sqrt (p.val (bandTest hH R)).val

theorem continuous_extendedBandFunctional {H : ℝ} (hH : H < cap) (R : ℝ) :
    Continuous (extendedBandFunctional hH R) :=
  (continuous_subtype_val.comp ((continuous_apply (bandTest hH R)).comp continuous_subtype_val)).sqrt

theorem extendedBandFunctional_eq {H : ℝ} (hH : H < cap) (R : ℝ) (μ : ProbabilityMeasure ℝ) :
    extendedBandFunctional hH R (occupationPoint μ) = Real.sqrt (bandEnergy H R μ) :=
  congrArg Real.sqrt (bandTest_integral hH R μ)

/-- The normalized actual occupation as a probability measure. -/
def brownianOccupationProbability (i : Fin 2) (ω : BrownianModel.Sample) {t : ℝ} (ht : 0 < t) :
    ProbabilityMeasure ℝ :=
  ⟨normalizedMeasure (BrownianModel.realPath i ω) t,
    normalizedMeasure_probability
      ((ProbabilityTheory.continuous_brownian (ω (.inl i))).comp continuous_real_toNNReal).measurable ht⟩

def brownianOccupationPoint (i : Fin 2) (ω : BrownianModel.Sample) {t : ℝ} (ht : 0 < t) :=
  occupationPoint (brownianOccupationProbability i ω ht)

/-- The Brownian superlevels in the remaining probability bound are precisely
preimages of closed subsets of the compact coordinate closure. -/
theorem brownian_superlevel_closed_preimage {H : ℝ} (hH : H < cap) (R a x : ℝ)
    (i : Fin 2) {t : ℝ} (ht : 0 < t) :
    ∃ C : Set CoordinateClosure, IsClosed C ∧
      {ω | x ≤ a * BrownianModel.pathBandFunctional H R t i ω} =
        (fun ω => brownianOccupationPoint i ω ht) ⁻¹' C := by
  refine ⟨{p | x ≤ a * extendedBandFunctional hH R p},
    isClosed_le continuous_const ((continuous_extendedBandFunctional hH R).const_mul a), ?_⟩
  ext ω
  exact iff_of_eq (congrArg (fun y : ℝ => x ≤ a*y) (extendedBandFunctional_eq hH R (brownianOccupationProbability i ω ht)).symm)

end WXZ.Occupation
