import WXZ.FamilyDirichletReduction
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Every point of the full relative-coordinate closure is the simultaneous
limit of a single sequence of probability measures. At each order the dependence
on a test is Lipschitz in the sup norm, so countably many tests separate points. -/
noncomputable section
open MeasureTheory Set Filter Metric Topology TopologicalSpace
open scoped ZeroAtInfty OnePoint NNReal
namespace WXZ.Occupation

private theorem secondCountable_onePoint (E : Type*) [NormedAddCommGroup E]
    [ProperSpace E] [SecondCountableTopology E] : SecondCountableTopology (OnePoint E) := by
  let B (n : ℕ) := ((↑) '' closedBall (0:E) n : Set (OnePoint E))ᶜ
  let C := (fun U : Set E => ((↑) '' U : Set (OnePoint E))) '' countableBasis E ∪ range B
  have hc : C.Countable := ((countable_countableBasis E).image _).union (countable_range _)
  apply IsTopologicalBasis.secondCountableTopology (b := C) _ hc
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ (⟨U,hU,rfl⟩|⟨n,rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis hU)
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closedBall,isCompact_closedBall ..⟩
  · intro x U hx ho
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨K,⟨_,hK⟩,hsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (ho.mem_nhds hx)
      obtain ⟨R,_,hR⟩ := hK.isBounded.exists_pos_norm_le
      obtain ⟨n,hn⟩ := exists_nat_ge R
      refine ⟨B n,Or.inr (mem_range_self _),OnePoint.infty_notMem_image_coe,?_⟩
      rw [← OnePoint.compl_image_coe] at hsub
      apply Subset.trans _ hsub
      exact compl_subset_compl.mpr (image_mono (fun y hy => by simpa using (hR y hy).trans hn))
    | coe y =>
      obtain ⟨V,hV,hy,hsub⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp
        ((ho.preimage OnePoint.continuous_coe).mem_nhds hx)
      exact ⟨_,Or.inl ⟨V,hV,rfl⟩,⟨y,hy,rfl⟩,image_subset_iff.mpr hsub⟩

private abbrev OrderTests (n : ℕ) := C₀((Fin (n+1) → ℝ), ℝ)

private theorem secondCountable_tests (n : ℕ) : SecondCountableTopology (OrderTests n) := by
  let E := Fin (n+1) → ℝ
  let := secondCountable_onePoint E
  have hi : Isometry (ZeroAtInftyContinuousMap.toOnePoint : OrderTests n → C(OnePoint E,ℝ)) := by
    apply Isometry.of_dist_eq
    intro f g
    apply le_antisymm
    · apply ContinuousMap.dist_le_iff_of_nonempty.mpr
      intro y
      induction y using OnePoint.rec with
      | infty => simp
      | coe x => exact f.toBCF.dist_coe_le_dist (g := g.toBCF) x
    · change dist f.toBCF g.toBCF ≤ _
      apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
      intro y
      exact ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint) (↑y : OnePoint E)
  exact hi.isEmbedding.secondCountableTopology

private theorem dense_occupationPoint : DenseRange occupationPoint := by
  intro p
  apply closure_subtype.mpr
  simpa only [← range_comp,Function.comp_def,occupationPoint] using (show p.val ∈ closure (range probabilityCoordinates) from p.property)

private def evaluateTest (p : CoordinateClosure) {n : ℕ} (f : OrderTests n) : ℝ :=
  (p.val ⟨n,f⟩).val

private theorem continuous_coordinate {n : ℕ} (f : OrderTests n) :
    Continuous (fun p => evaluateTest p f) :=
  continuous_subtype_val.comp ((continuous_apply (⟨n,f⟩ : RelativeTest)).comp continuous_subtype_val)

private theorem continuous_evaluateTest (p : CoordinateClosure) (n : ℕ) :
    Continuous (evaluateTest p (n := n)) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro f g; simp only [NNReal.coe_one,one_mul]
  refine dense_occupationPoint.induction_on (p := fun r => dist (evaluateTest r f) (evaluateTest r g) ≤ dist f g) p
    (isClosed_le ((continuous_coordinate f).dist (continuous_coordinate g)) continuous_const) ?_
  intro μ
  let π := Measure.pi (fun _ : Fin (n+2) => (μ : Measure ℝ))
  let X := fun x : Fin (n+2) → ℝ => fun j : Fin (n+1) => x 0-x j.succ
  have hX : Continuous X := by dsimp [X]; fun_prop
  have hi (f : OrderTests n) : Integrable (fun x => f (X x)) π :=
    (integrable_const ‖f.toBCF‖).mono' (f.continuous.comp hX).aestronglyMeasurable
      (.of_forall fun x => f.toBCF.norm_coe_le_norm _)
  change dist (∫ x, f (X x) ∂π) (∫ x, g (X x) ∂π) ≤ _
  rw [dist_eq_norm,←integral_sub (hi f) (hi g)]
  simpa using norm_integral_le_of_norm_le_const (μ := π) (f := fun x => f (X x)-g (X x))
    (.of_forall fun x => (BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) (X x)))

theorem secondCountable_coordinateClosure : SecondCountableTopology CoordinateClosure := by
  let := secondCountable_tests
  let F (n : ℕ) := TopologicalSpace.denseSeq (OrderTests n)
  let embed := fun (p : CoordinateClosure) (i : ℕ × ℕ) => evaluateTest p (F i.1 i.2)
  have hcont : Continuous embed := continuous_pi fun i => continuous_coordinate _
  have hinj : Function.Injective embed := by
    intro p r h
    apply Subtype.ext; funext q; obtain ⟨n,f⟩ := q; apply Subtype.ext
    exact congrFun ((TopologicalSpace.denseRange_denseSeq (OrderTests n)).equalizer
      (continuous_evaluateTest p n) (continuous_evaluateTest r n)
      (funext fun k => congrFun h (n,k))) f
  exact (hcont.isClosedEmbedding hinj).isEmbedding.secondCountableTopology

theorem exists_probability_sequence (p : CoordinateClosure) :
    ∃ μ : ℕ → ProbabilityMeasure ℝ, Tendsto (fun n => occupationPoint (μ n)) atTop (𝓝 p) := by
  let := secondCountable_coordinateClosure
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (dense_occupationPoint p)
  choose μ hμ using hu
  exact ⟨μ,by simpa only [hμ] using ht⟩
/-- A subsequence extraction theorem for sequences of probabilities now suffices
to construct orbit decompositions of arbitrary closure points. -/
theorem orbit_decompositions_of_subsequence_extraction
    (extract : ∀ ν : ℕ → ProbabilityMeasure ℝ,
      ∃ (p : CoordinateClosure) (k : ℕ → ℕ), StrictMono k ∧
        Tendsto (fun n => occupationPoint (ν (k n))) atTop (𝓝 p) ∧
        ∃ (ι : Type) (_ : Countable ι) (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ),
          Summable (fun i => (m i : ℝ)) ∧ (∑' i, (m i : ℝ)) ≤ 1 ∧
          RepresentsOrbitFamily p m μ) : HasOrbitDecompositions := by
  intro p
  obtain ⟨ν,hν⟩ := exists_probability_sequence p
  obtain ⟨q,k,hk,hq,hrep⟩ := extract ν
  have he : p = q := tendsto_nhds_unique (hν.comp hk.tendsto_atTop) hq
  exact he ▸ hrep

end WXZ.Occupation
