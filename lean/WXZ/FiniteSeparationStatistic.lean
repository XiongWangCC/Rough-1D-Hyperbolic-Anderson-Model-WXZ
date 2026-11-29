import WXZ.MarkedPolynomialCoordinates
import WXZ.TwoComponentSelection

/-! A finite product of separation cutoffs kills every collision. Restricting
the labelled law to an injectively assigned rectangle gives a product lower bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation

theorem family_anchor_tag {ι : Type*} [Countable ι] (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ)
    (i : ι) (f : LocalTest) (a : ℝ) :
    (familyKernel ι).anchor (orbitSampleLaw m μ) f (tag i a) = (m i:ℝ)*anchorValue f (μ i) a := by
  classical
  change (∫ b, orbitEdge f (tag i a) b ∂orbitSampleLaw m μ) = _
  have he (b : OrbitSample ι) (hb : b ∉ fiber i) : orbitEdge f (tag i a) b = 0 := by
    change b.1 ≠ some i at hb
    simp [orbitEdge,tag,Ne.symm hb]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,orbitSample_restrict]
  have hh : Measurable (fun b : OrbitSample ι => orbitEdge f (tag i a) b) := by
    apply Measurable.ite _ (f.continuous.measurable.comp (measurable_const.sub measurable_snd)) measurable_const
    exact .inter (measurableSet_eq_fun measurable_const measurable_fst) (MeasurableSet.const _)
  rw [integral_map (measurable_tag i).aemeasurable hh.aestronglyMeasurable,integral_smul_nnreal_measure]
  simp only [orbitEdge_tag,anchorValue]
  rfl

abbrev CenterPair (V : Type*) := {ij : V × V // ij.1 ≠ ij.2}

def separationGraph (V : Type*) (h : LocalTest) : TestGraph V (CenterPair V) where
  src e := e.val.1
  dst e := e.val.2
  test _ := h

def separationProduct {V X : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X]
    (K : SampleKernel X) (h : LocalTest) (x : V → X) :=
  ∏ e : CenterPair V, (1 - K.edge h (x e.val.1) (x e.val.2))

def markedProduct {V X : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X]
    (K : SampleKernel X) (η : Measure X) (h : LocalTest) (f : V → LocalTest)
    (P : V → Polynomial ℝ) (x : V → X) :=
  (∏ v, (P v).eval (K.anchor η (f v) (x v))) * separationProduct K h x

theorem measurable_markedProduct {V X : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X]
    (K : SampleKernel X) (η : Measure X) [SFinite η] (h : LocalTest) (f : V → LocalTest)
    (P : V → Polynomial ℝ) : Measurable (markedProduct K η h f P) := by
  apply Measurable.mul (Finset.measurable_prod _ (fun i _ =>
    (P i).continuous.measurable.comp ((K.measurable_anchor η (f i)).comp (measurable_pi_apply i))))
  apply Finset.measurable_prod
  intro e _
  have hm : Measurable (fun x : V → X => (x e.val.1,x e.val.2)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact measurable_const.sub ((K.measurable h).comp hm)

private theorem prod_unit {I : Type*} [Fintype I] {b : I → ℝ} (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) :
    ∏ i, b i ∈ Icc (0:ℝ) 1 := ⟨Finset.prod_nonneg (fun _ _ => (hb _).1),Finset.prod_le_one₀
      (fun _ _ => (hb _).1) (fun _ _ => (hb _).2)⟩

theorem separationProduct_unit {V X : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X]
    (K : SampleKernel X) (h : LocalTest) (hh : ∀ a b, K.edge h a b ∈ Icc (0:ℝ) 1) (x : V → X) :
    separationProduct K h x ∈ Icc (0:ℝ) 1 :=
  prod_unit (fun _ => ⟨sub_nonneg.mpr (hh _ _).2,sub_le_self _ (hh _ _).1⟩)

theorem markedProduct_unit {V X : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X]
    (K : SampleKernel X) (η : Measure X) (h : LocalTest) (f : V → LocalTest)
    (P : V → Polynomial ℝ) (hh : ∀ a b, K.edge h a b ∈ Icc (0:ℝ) 1)
    (hp : ∀ i a, (P i).eval (K.anchor η (f i) a) ∈ Icc (0:ℝ) 1) (x : V → X) :
    markedProduct K η h f P x ∈ Icc (0:ℝ) 1 := by
  have hA := prod_unit fun i => hp i (x i)
  have hB := separationProduct_unit K h hh x
  exact ⟨mul_nonneg hA.1 hB.1,(mul_le_of_le_one_right hA.1 hB.2).trans hA.2⟩

theorem finite_separation_coordinate {ι : Type*} [Countable ι] {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {V : Type} [Fintype V] [DecidableEq V] (h : LocalTest) (f : V → LocalTest) (P : V → Polynomial ℝ) :
    ∃ F : C(CoordinateClosure,ℝ), (∀ ν : ProbabilityMeasure ℝ, F (occupationPoint ν) =
      ∫ x, markedProduct realKernel ν h f P x ∂Measure.pi (fun _ : V => (ν : Measure ℝ))) ∧
      F p = ∫ x, markedProduct (familyKernel ι) (orbitSampleLaw m μ) h f P x
        ∂Measure.pi (fun _ : V => orbitSampleLaw m μ) := by
  obtain ⟨F,hF,hp⟩ := TestGraph.represented_marked_polynomials hr hm h1 (separationGraph V h)
    (fun e => e.property) f (Sum.elim P (fun _ => 1-Polynomial.X))
  refine ⟨F,fun ν => ?_,?_⟩
  · simpa [TestGraph.observable,separationGraph,markedProduct,separationProduct] using hF ν
  · simpa [TestGraph.observable,separationGraph,markedProduct,separationProduct] using hp

theorem finite_separation_lower {ι V : Type*} [Countable ι] [Fintype V] [DecidableEq V]
    (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1) (l : V ↪ ι)
    (h : LocalTest) (f : V → LocalTest) (P : V → Polynomial ℝ)
    (hh : ∀ s, h s ∈ Icc (0:ℝ) 1)
    (hp : ∀ i a, (P i).eval ((familyKernel ι).anchor (orbitSampleLaw m μ) (f i) a) ∈ Icc (0:ℝ) 1) :
    ∏ i, ((m (l i):ℝ)*marginalIntegral (f i) (P i) (m (l i)) (μ (l i))) ≤
      ∫ x, markedProduct (familyKernel ι) (orbitSampleLaw m μ) h f P x
        ∂Measure.pi (fun _ : V => orbitSampleLaw m μ) := by
  classical
  let η := orbitSampleLaw m μ
  have : IsProbabilityMeasure η := orbitSample_probability m μ hm h1
  let M := Measure.pi (fun _ : V => η)
  let Z := markedProduct (familyKernel ι) η h f P
  have hK (a b : OrbitSample ι) : (familyKernel ι).edge h a b ∈ Icc (0:ℝ) 1 := by
    change orbitEdge h a b ∈ _
    unfold orbitEdge; split_ifs <;> first | exact hh _ | exact ⟨le_rfl,zero_le_one⟩
  have hZ := markedProduct_unit (familyKernel ι) η h f P hK hp
  have hi : Integrable Z M := (integrable_const (1:ℝ)).mono' (measurable_markedProduct ..).aestronglyMeasurable
    (.of_forall fun x => (abs_of_nonneg (hZ x).1).trans_le (hZ x).2)
  apply le_trans _ (setIntegral_le_integral (s := univ.pi (fun v => fiber (l v))) hi (.of_forall fun x => (hZ x).1))
  change _ ≤ ∫ x, Z x ∂(Measure.pi _).restrict _
  rw [orbitSample_rectangle m μ l hm h1]
  have ht : Measurable (fun (x : V → ℝ) (v : V) => tag (l v) (x v)) :=
    Measurable.of_eval fun v => (measurable_tag _).comp (measurable_pi_apply v)
  rw [integral_map ht.aemeasurable (measurable_markedProduct ..).aestronglyMeasurable]
  have he (x : V → ℝ) : Z (fun v => tag (l v) (x v)) =
      ∏ v, (P v).eval ((m (l v):ℝ)*anchorValue (f v) (μ (l v)) (x v)) := by
    have hsep : separationProduct (familyKernel ι) h (fun v => tag (l v) (x v)) = 1 := by
      apply Finset.prod_eq_one
      intro e _
      have hne := l.injective.ne e.property
      simp [familyKernel,orbitEdge,tag,OrbitLabel,hne]
    simp [Z,markedProduct,hsep,η,family_anchor_tag]
  change _ ≤ ∫ x : V → ℝ, Z (fun v => tag (l v) (x v)) ∂Measure.pi (fun v => m (l v) • (μ (l v) : Measure ℝ))
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun v (a : ℝ) => (P v).eval ((m (l v):ℝ)*anchorValue (f v) (μ (l v)) a))]
  simp [integral_smul_nnreal_measure,marginalIntegral]
  exact le_rfl

end WXZ.Occupation
