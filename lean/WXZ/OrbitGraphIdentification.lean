import WXZ.OrbitSampleLaw

/-! Every finite loopless graph of pair tests has the same continuous statistic
on real probabilities and on the labelled sample law of a represented family. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation
namespace TestGraph

variable {V E : Type*} (G : TestGraph V E)

theorem linked_eq {Y : Type*} (f : V → Y) (he : ∀ e, f (G.src e) = f (G.dst e))
    {a b : V} (h : G.Linked a b) : f a = f b := by
  induction h with
  | rel _ _ h => obtain ⟨e,rfl,rfl⟩ := h; exact he e
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

theorem measurable_orbit_product {ι : Type*} [Countable ι] [Fintype E] :
    Measurable (G.edgeProduct (orbitEdge (ι := ι))) := by
  apply Finset.measurable_prod
  intro e _
  have h : Measurable (fun x : V → OrbitSample ι => (x (G.src e),x (G.dst e))) :=
    (measurable_pi_apply (G.src e)).prodMk (measurable_pi_apply (G.dst e))
  exact (measurable_orbitEdge (ι := ι) (G.test e)).comp h

theorem integrable_orbit_product {ι : Type*} [Countable ι] [Fintype E]
    (η : Measure (V → OrbitSample ι)) [IsFiniteMeasure η] :
    Integrable (G.edgeProduct orbitEdge) η := by
  apply (integrable_const (∏ e, ‖(G.test e).toBoundedContinuousFunction‖)).mono'
    G.measurable_orbit_product.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [edgeProduct,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => orbitEdge_bound ..)

private theorem constant_tag_of_nonzero {ι : Type*} [Fintype E] [Nonempty E]
    (hc : ∀ a b, G.Linked a b) {x : V → OrbitSample ι} (hx : G.edgeProduct orbitEdge x ≠ 0) :
    ∃ i : ι, ∀ a, x a ∈ fiber i := by
  classical
  have htag (e : E) : (x (G.src e)).1 = (x (G.dst e)).1 ∧ (x (G.src e)).1 ≠ (none : OrbitLabel ι) := by
    by_contra h
    exact Finset.prod_ne_zero_iff.mp hx e (Finset.mem_univ _) (by simp [orbitEdge,h])
  let e := Classical.arbitrary E
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (htag e).2
  exact ⟨i,fun a => (G.linked_eq (fun v => (x v).1) (fun t => (htag t).1) (hc a (G.src e))).trans hi⟩

end TestGraph

/-- Restricting the independent samples to specified labels restores the
product of the corresponding component measures with their full mass factors. -/
theorem orbitSample_rectangle {ι V : Type*} [Fintype V] (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ)
    (l : V → ι) (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1) :
    (Measure.pi (fun _ : V => orbitSampleLaw m μ)).restrict (univ.pi fun v => fiber (l v)) =
      (Measure.pi (fun v => m (l v) • (μ (l v) : Measure ℝ))).map
        (fun x v => tag (l v) (x v)) := by
  have := orbitSample_probability m μ hm h1
  rw [Measure.restrict_pi_pi]
  simp_rw [orbitSample_restrict]
  exact (Measure.pi_map_pi (fun v => (measurable_tag (l v)).aemeasurable)).symm

namespace TestGraph

theorem connected_orbit_moment {ι V E : Type*} [Countable ι] [Fintype V] [Fintype E]
    [Nonempty E] [Nonempty V] (G : TestGraph V E) (hc : ∀ a b, G.Linked a b)
    (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1) :
    G.moment orbitEdge (orbitSampleLaw m μ) = ∑' i, G.moment realEdge (m i • (μ i : Measure ℝ)) := by
  classical
  have := orbitSample_probability m μ hm h1
  let M := Measure.pi (fun _ : V => orbitSampleLaw m μ)
  let S := fun i : ι => univ.pi (fun _ : V => fiber i)
  have hS (i) : MeasurableSet (S i) := MeasurableSet.univ_pi (fun _ => measurableSet_fiber i)
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    let v := Classical.arbitrary V
    have ha : (x v).1 = some i := hi v (mem_univ _)
    have hb : (x v).1 = some j := hj v (mem_univ _)
    exact hij (Option.some.inj (ha.symm.trans hb))
  have hzero (x : V → OrbitSample ι) (hx : x ∉ ⋃ i, S i) : G.edgeProduct orbitEdge x = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := G.constant_tag_of_nonzero hc hn
    exact hx (mem_iUnion.mpr ⟨i,fun v _ => hi v⟩)
  change (∫ x, G.edgeProduct orbitEdge x ∂M) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,integral_iUnion hS hdis
    (G.integrable_orbit_product M).integrableOn]
  apply tsum_congr
  intro i
  change (∫ x, G.edgeProduct orbitEdge x ∂(Measure.pi _).restrict (univ.pi (fun _ : V => fiber i))) = _
  have hmap : Measurable (fun (x : V → ℝ) (v : V) => tag i (x v)) :=
    Measurable.of_eval fun v => (measurable_tag i).comp (measurable_pi_apply v)
  rw [orbitSample_rectangle m μ (fun _ => i) hm h1,integral_map hmap.aemeasurable
    (G.measurable_orbit_product (ι := ι)).aestronglyMeasurable]
  simp only [edgeProduct,orbitEdge_tag,moment,realEdge]

/-- All joint finite edge moments, allowing disconnected graphs and repeated
components. The probabilities on each side are evaluated by the same continuous
function on the coordinate closure. -/
theorem represented_graph_moment {ι : Type*} [Countable ι] {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {V E : Type} [Fintype V] [Fintype E] (G : TestGraph V E) (hloop : ∀ e, G.src e ≠ G.dst e) :
    HasMomentCoordinate p orbitEdge (orbitSampleLaw m μ) G := by
  classical
  have := orbitSample_probability m μ hm h1
  apply all_graph_moments_of_connected p orbitEdge (orbitSampleLaw m μ) _ G hloop
  intro V E _ _ A _ hcard hc
  let n := Fintype.card V-2
  have hn : Fintype.card V = n+2 := by dsimp [n]; omega
  let e := (Fintype.equivFinOfCardEq hn).symm
  let q := A.coordinate e (hc (e 0))
  have : Nonempty V := ⟨e 0⟩
  have : Nonempty E := by
    by_contra! he
    have h := A.linked_eq id (fun i => (he.false i).elim) (hc (e 0) (e 1))
    exact (Fin.zero_ne_one : (0 : Fin (n+2)) ≠ 1) (e.injective h)
  have hq (ν : Measure ℝ) [IsFiniteMeasure ν] : testIntegral q ν = A.moment realEdge ν :=
    A.coordinate_integral e (hc (e 0)) ν
  refine ⟨⟨fun a => (a.val q).val,continuous_subtype_val.comp ((continuous_apply q).comp continuous_subtype_val)⟩,
    fun ν => hq ν,?_⟩
  exact (hr q).trans ((tsum_congr fun i => hq (m i • (μ i : Measure ℝ))).trans
    (A.connected_orbit_moment hc m μ hm h1).symm)

end TestGraph
end WXZ.Occupation
