import WXZ.OccupationRankComponents

/-! Integrating the rank-component decomposition gives every relative coordinate
as a sum of orbit integrals, with total mass at most one. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace WXZ.Occupation
namespace RankLimits
variable {Q : ℕ → Rank → ℝ} (L : RankLimits Q)

def profile (i : ℕ) : FiniteMeasure ℝ :=
  ⟨(volume.restrict (L.component i)).map (L.position i),by infer_instance⟩

theorem profile_mass (i : ℕ) : ((L.profile i).mass : ℝ) = volume.real (L.component i) := by
  change ((volume.restrict (L.component i)).map (L.position i) univ).toReal = _
  rw [Measure.map_apply (L.measurable_position i) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  rfl

theorem profile_masses : Summable (fun i => ((L.profile i).mass : ℝ)) ∧
    (∑' i, ((L.profile i).mass : ℝ)) ≤ 1 := by
  simp only [L.profile_mass]
  refine ⟨summable_measure_toReal L.measurableSet_component L.disjoint_components,?_⟩
  simp only [Measure.real,← ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _),
    ← measure_iUnion L.disjoint_components L.measurableSet_component]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one

private theorem ae_first_two_distinct (k : ℕ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin (k+2) => (volume : Measure Rank)), u 0 ≠ u (0 : Fin (k+1)).succ := by
  let μ := Measure.pi (fun _ : Fin (k+1) => (volume : Measure Rank))
  have h : ∀ᵐ z ∂(volume : Measure Rank).prod μ, z.1 ≠ z.2 0 := by
    apply (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure Rank)) (ν := μ)
      (p := fun z => z.1 ≠ z.2 0) (by
        apply IsOpen.measurableSet
        exact isOpen_ne_fun continuous_fst (show Continuous (fun z : Rank × (Fin (k+1) → Rank) => z.2 0) by fun_prop))).mpr
    exact .of_forall fun a => (Measure.ae_eval_ne (fun _ => (volume : Measure Rank)) 0 a).mono fun _ hx => Ne.symm hx
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k+2) => (volume : Measure Rank)) 0
  simpa [MeasurableEquiv.piFinSuccAbove_apply,Fin.tail] using hmp.quasiMeasurePreserving.ae h

private def cube (k i : ℕ) : Set (Fin (k+2) → Rank) :=
  univ.pi fun _ => L.component i

private theorem disjoint_cubes (k) : Pairwise (fun i j => Disjoint (L.cube k i) (L.cube k j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun u hu hv => (Set.disjoint_left.mp (L.disjoint_components hij))
    (hu 0 (mem_univ _)) (hv 0 (mem_univ _))

private def withinTest (q : RelativeTest) (i : ℕ) (u : Fin (q.1+2) → Rank) : ℝ :=
  q.2 (fun j => L.position i (u 0)-L.position i (u j.succ))

private def limitingTest (q : RelativeTest) (u : Fin (q.1+2) → Rank) : ℝ :=
  ∑' i, (L.cube q.1 i).indicator (L.withinTest q i) u

private theorem limitingTest_on {q : RelativeTest} {u i} (h : u ∈ L.cube q.1 i) :
    L.limitingTest q u = L.withinTest q i u := by
  unfold limitingTest
  rw [tsum_eq_single i,indicator_of_mem h]
  intro j hji
  exact indicator_of_notMem (fun hj => (Set.disjoint_left.mp (L.disjoint_cubes _ hji)) hj h) _

private theorem limitingTest_off (q : RelativeTest) (u) (h : u ∉ ⋃ i, L.cube q.1 i) :
    L.limitingTest q u = 0 := by
  have he (i) : u ∉ L.cube q.1 i := fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)
  simp [limitingTest,indicator_of_notMem (he _)]

private theorem ae_tendsto_test (hm : ∀ n, Monotone (Q n)) (q : RelativeTest) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin (q.1+2) => (volume : Measure Rank)),
      Tendsto (fun n => q.2 (relative (Q := Q) n u)) atTop (𝓝 (L.limitingTest q u)) := by
  have hreg (j : Fin (q.1+2)) := (measurePreserving_eval (fun _ => (volume : Measure Rank)) j).quasiMeasurePreserving.ae L.convergence
  filter_upwards [ae_all_iff.mpr hreg,ae_first_two_distinct q.1] with u hu hne
  by_cases h : u ∈ ⋃ i, L.cube q.1 i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hc (j) := L.tendsto_position (hu j) (disjointed_subset _ i (hi j (mem_univ _)))
    rw [L.limitingTest_on hi]
    apply q.2.continuous.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro j
    exact ((hc 0).sub (hc j.succ)).congr (fun n => by unfold relative; ring)
  · rw [L.limitingTest_off q u h]
    apply (zero_at_infty q.2).comp (L.escape_of_no_common_component hm u hu hne ?_)
    rintro ⟨i,hi⟩; exact h (mem_iUnion.mpr ⟨i,fun j _ => hi j⟩)

theorem tendsto_test_sum (hm : ∀ n, Monotone (Q n)) (q : RelativeTest) :
    Tendsto (fun n => ∫ u, q.2 (relative (Q := Q) n u) ∂Measure.pi (fun _ => (volume : Measure Rank)))
      atTop (𝓝 (∑' i, testIntegral q (L.profile i))) := by
  let M := Measure.pi (fun _ : Fin (q.1+2) => (volume : Measure Rank))
  have hmeas (n) : AEStronglyMeasurable (fun u => q.2 (relative (Q := Q) n u)) M := by
    apply (q.2.continuous.measurable.comp _).aestronglyMeasurable
    exact Measurable.of_eval fun j => ((hm n).measurable.comp (measurable_pi_apply 0)).sub
      ((hm n).measurable.comp (measurable_pi_apply j.succ))
  have hlim := L.ae_tendsto_test hm q
  have hbound (n u) : ‖q.2 (relative (Q := Q) n u)‖ ≤ ‖q.2.toBCF‖ := q.2.toBCF.norm_coe_le_norm _
  have hint : Integrable (L.limitingTest q) M := (integrable_const ‖q.2.toBCF‖).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) (hlim.mono fun u hu =>
      le_of_tendsto hu.norm (.of_forall fun n => hbound n u))
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => ‖q.2.toBCF‖) hmeas
    (integrable_const _) (fun n => .of_forall (hbound n)) hlim
  suffices he : (∫ u, L.limitingTest q u ∂M) = ∑' i, testIntegral q (L.profile i) by rwa [← he]
  have hS (i) : MeasurableSet (L.cube q.1 i) := MeasurableSet.univ_pi fun _ => L.measurableSet_component i
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (L.limitingTest_off q),
    integral_iUnion hS (L.disjoint_cubes _) hint.integrableOn]
  apply tsum_congr
  intro i
  calc
    _ = ∫ u in L.cube q.1 i, L.withinTest q i u ∂M :=
      setIntegral_congr_fun (hS i) (fun _ hu => L.limitingTest_on hu)
    _ = _ := by
      let ρ := (volume : Measure Rank).restrict (L.component i)
      have hmap := Measure.pi_map_pi (fun _ : Fin (q.1+2) => (L.measurable_position i).aemeasurable (μ := ρ))
      change (∫ u, L.withinTest q i u ∂(Measure.pi _).restrict (univ.pi _)) =
        ∫ x : Fin (q.1+2) → ℝ, q.2 (fun j => x 0-x j.succ) ∂Measure.pi (fun _ => ρ.map (L.position i))
      rw [Measure.restrict_pi_pi,← hmap,integral_map]
      · rfl
      · exact (Measurable.of_eval fun j => (L.measurable_position i).comp (measurable_pi_apply j)).aemeasurable
      · exact (q.2.continuous.comp (continuous_pi fun j => (continuous_apply 0).sub (continuous_apply j.succ))).aestronglyMeasurable

end RankLimits

theorem has_orbit_decompositions : HasOrbitDecompositions := by
  intro p
  obtain ⟨ν,hν⟩ := exists_probability_sequence p
  obtain ⟨k,hk,⟨L⟩⟩ := exists_rankLimits (fun n => quantile (ν n)) (fun n => monotone_quantile _)
  obtain ⟨hm,h1⟩ := L.profile_masses
  refine ⟨ℕ,inferInstance,fun i => (L.profile i).mass,fun i => (L.profile i).normalize,hm,h1,?_⟩
  intro q
  have hcoord : Continuous (fun r : CoordinateClosure => (r.val q).val) :=
    continuous_subtype_val.comp ((continuous_apply q).comp continuous_subtype_val)
  have ht := hcoord.continuousAt.tendsto.comp (hν.comp hk.tendsto_atTop)
  have hsum := L.tendsto_test_sum (fun n => monotone_quantile _) q
  have he (i) : (L.profile i : Measure ℝ) = (L.profile i).mass • ((L.profile i).normalize : Measure ℝ) :=
    congrArg (fun η : FiniteMeasure ℝ => (η : Measure ℝ)) (L.profile i).self_eq_mass_smul_normalize
  simp_rw [← he]
  apply tendsto_nhds_unique ht
  exact hsum.congr (fun n => (testIntegral_quantile (ν (k n)) q).symm)

end WXZ.Occupation
