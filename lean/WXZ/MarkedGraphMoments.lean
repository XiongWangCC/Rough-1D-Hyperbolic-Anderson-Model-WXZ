import WXZ.OrbitGraphIdentification

/-! Add independently sampled leaves to graph vertices. Integrating them out
gives all mixed powers of anchored occupation values and pair evaluations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation

structure SampleKernel (X : Type*) [MeasurableSpace X] where
  edge : LocalTest → X → X → ℝ
  measurable (f : LocalTest) : Measurable (fun z : X × X => edge f z.1 z.2)
  bound (f : LocalTest) (a b : X) : ‖edge f a b‖ ≤ ‖f.toBoundedContinuousFunction‖

def realKernel : SampleKernel ℝ where
  edge := TestGraph.realEdge
  measurable f := f.continuous.measurable.comp (measurable_fst.sub measurable_snd)
  bound f _ _ := f.toBoundedContinuousFunction.norm_coe_le_norm _

def familyKernel (ι : Type*) [Countable ι] : SampleKernel (OrbitSample ι) where
  edge := orbitEdge
  measurable := measurable_orbitEdge
  bound := orbitEdge_bound

namespace SampleKernel
variable {X : Type*} [MeasurableSpace X] (K : SampleKernel X)

def anchor (η : Measure X) (f : LocalTest) (a : X) := ∫ u, K.edge f a u ∂η

theorem measurable_anchor (η : Measure X) [SFinite η] (f : LocalTest) :
    Measurable (K.anchor η f) := (K.measurable f).stronglyMeasurable.integral_prod_right'.measurable

theorem bound_anchor (η : Measure X) [IsProbabilityMeasure η] (f : LocalTest) (a : X) :
    ‖K.anchor η f a‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  simpa [anchor] using norm_integral_le_of_norm_le_const (μ := η) (.of_forall fun b => K.bound f a b)

theorem integrable_graph {V E : Type*} [Fintype E] (G : TestGraph V E)
    (M : Measure (V → X)) [IsFiniteMeasure M] : Integrable (G.edgeProduct K.edge) M := by
  apply (integrable_const (∏ e, ‖(G.test e).toBoundedContinuousFunction‖)).mono'
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro e _
    have h : Measurable (fun x : V → X => (x (G.src e),x (G.dst e))) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (K.measurable _).comp h
  · refine .of_forall fun x => ?_
    rw [TestGraph.edgeProduct,norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => K.bound ..)

end SampleKernel

namespace TestGraph
variable {V E X : Type*} [MeasurableSpace X]

def observable (G : TestGraph V E) (marks : V → LocalTest) (K : SampleKernel X) (η : Measure X)
    (x : V → X) : V ⊕ E → ℝ :=
  Sum.elim (fun v => K.anchor η (marks v) (x v)) (fun e => K.edge (G.test e) (x (G.src e)) (x (G.dst e)))

def decorated (G : TestGraph V E) (marks : V → LocalTest) (k : V ⊕ E → ℕ) :
    TestGraph (V ⊕ (Σ v, Fin (k (.inl v)))) ((Σ e, Fin (k (.inr e))) ⊕ (Σ v, Fin (k (.inl v)))) where
  src := Sum.elim (fun e => .inl (G.src e.1)) (fun l => .inl l.1)
  dst := Sum.elim (fun e => .inl (G.dst e.1)) (fun l => .inr l)
  test := Sum.elim (fun e => G.test e.1) (fun l => marks l.1)

theorem decorated_loopless (G : TestGraph V E) (marks : V → LocalTest) (k : V ⊕ E → ℕ)
    (hloop : ∀ e, G.src e ≠ G.dst e) (e) : (G.decorated marks k).src e ≠ (G.decorated marks k).dst e := by
  cases e with
  | inl e => exact fun h => hloop e.1 (Sum.inl.inj h)
  | inr _ => exact Sum.inl_ne_inr

theorem decorated_moment [Fintype V] [Fintype E] (G : TestGraph V E) (marks : V → LocalTest)
    (k : V ⊕ E → ℕ) (K : SampleKernel X) (η : Measure X) [IsProbabilityMeasure η] :
    (G.decorated marks k).moment K.edge η =
      ∫ x, ∏ i, (G.observable marks K η x i)^(k i) ∂Measure.pi (fun _ : V => η) := by
  classical
  let L := Σ v, Fin (k (.inl v))
  let T := (MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ L => X)).symm
  let D := G.decorated marks k
  let M := Measure.pi (fun _ : V => η)
  let N := Measure.pi (fun _ : L => η)
  have hT := measurePreserving_sumPiEquivProdPi_symm (fun _ : V ⊕ L => η)
  have hi : Integrable (fun z => D.edgeProduct K.edge (T z)) (M.prod N) :=
    hT.integrable_comp_emb T.measurableEmbedding |>.mpr (K.integrable_graph D _)
  change (∫ x, D.edgeProduct K.edge x ∂Measure.pi _) = _
  rw [← hT.integral_comp' (D.edgeProduct K.edge)]
  change (∫ z, D.edgeProduct K.edge (T z) ∂M.prod N) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae (.of_forall fun x => ?_)
  let B := ∏ e, (K.edge (G.test e) (x (G.src e)) (x (G.dst e)))^(k (.inr e))
  have he (y : L → X) : D.edgeProduct K.edge (T (x,y)) =
      B * ∏ l : L, K.edge (marks l.1) (x l.1) (y l) := by
    rw [edgeProduct,Fintype.prod_sum_type]
    congr 1
    change (∏ j : Σ e, Fin (k (.inr e)), K.edge (G.test j.1) (x (G.src j.1)) (x (G.dst j.1))) = B
    rw [Fintype.prod_sigma]
    simp [B]
  simp_rw [he]
  rw [integral_const_mul,integral_fintype_prod_eq_prod,Fintype.prod_sigma,Fintype.prod_sum_type]
  simp [observable,B,SampleKernel.anchor,mul_comm]

theorem represented_marked_power {ι : Type*} [Countable ι] {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {V E : Type} [Fintype V] [Fintype E] (G : TestGraph V E) (hloop : ∀ e, G.src e ≠ G.dst e)
    (marks : V → LocalTest) (k : V ⊕ E → ℕ) :
    ∃ F : C(CoordinateClosure,ℝ),
      (∀ ν : ProbabilityMeasure ℝ, F (occupationPoint ν) =
        ∫ x, ∏ i, (G.observable marks realKernel ν x i)^(k i) ∂Measure.pi (fun _ : V => (ν : Measure ℝ))) ∧
      F p = ∫ x, ∏ i, (G.observable marks (familyKernel ι) (orbitSampleLaw m μ) x i)^(k i)
        ∂Measure.pi (fun _ : V => orbitSampleLaw m μ) := by
  have := orbitSample_probability m μ hm h1
  obtain ⟨F,hF,hp⟩ := represented_graph_moment hr hm h1 (G.decorated marks k) (G.decorated_loopless marks k hloop)
  exact ⟨F,fun ν => (hF ν).trans (G.decorated_moment marks k realKernel ν),
    hp.trans (G.decorated_moment marks k (familyKernel ι) (orbitSampleLaw m μ))⟩

end TestGraph
end WXZ.Occupation
