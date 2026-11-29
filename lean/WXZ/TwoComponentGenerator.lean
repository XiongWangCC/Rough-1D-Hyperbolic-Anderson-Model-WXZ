import WXZ.TwoComponentSelection
import WXZ.SeparatedOccupationGenerators

/-! Summing two local generator lower bounds in a represented orbit family. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WXZ.Occupation
open BrownianModel

private theorem generator_anchor {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v)
    (hs : HasCompactSupport v) (hp : ∀ x, 0 ≤ v x) (y : ℝ) :
    ∃ f : LocalTest, ∀ (ν : ProbabilityMeasure ℝ) (a : ℝ), anchorValue f ν a =
      ∫ x, generatorPotential (fun t => 1+v (t-(a-y))) x ∂(ν : Measure ℝ) := by
  let V := generatorPotential (fun t => 1+v t)
  have hVc : Continuous V := (generatorPairFunction hv hs hp).continuous
  let e : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft y)
  refine ⟨⟨⟨V ∘ e,hVc.comp e.continuous⟩,(generator_compact hs).comp_homeomorph e⟩,fun ν a => ?_⟩
  apply integral_congr_ae (.of_forall fun x => ?_)
  change V (y + -(a-x)) = _
  rw [show y + -(a-x) = x-(a-y) by ring]
  simp only [V,generatorPotential,iteratedDeriv_const_add (by decide : 0 < 2),iteratedDeriv_comp_sub_const]

private theorem support_radius {v : ℝ → ℝ} (hs : HasCompactSupport v) :
    ∃ R : ℝ, ∀ c x : ℝ, x ∈ tsupport (fun t => v (t-c)) → |x-c| ≤ R := by
  obtain ⟨R,_,hR⟩ := hs.isBounded.exists_pos_norm_le
  refine ⟨R,fun c => ?_⟩
  have hh : tsupport (fun t => v (t-c)) ⊆ {x | |x-c| ≤ R} := by
    apply closure_minimal _ (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const)
    exact fun x hx => hR _ (subset_tsupport _ hx)
  exact fun _ hx => hh hx

private theorem single_test_of_witness {μ : ProbabilityMeasure ℝ} {b : ℝ}
    (h : HasLocalGenerator (occupationPoint μ) b) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 3 v ∧ HasCompactSupport v ∧ (∀ x, 0 ≤ v x) ∧
      b ≤ ∫ x, generatorPotential (fun t => 1+v t) x ∂(μ : Measure ℝ) := by
  obtain ⟨_,_,hU,_,v,hv,hs,hp,hall⟩ := h
  obtain ⟨a,ha⟩ := hall μ hU
  exact ⟨_,translatedProfile_smooth hv a,translatedProfile_compact hs a,fun x =>
    Finset.sum_nonneg (fun k _ => hp k _),ha⟩

/-- Strict levels below the sum of the two mass-weighted local witnesses survive
throughout one neighborhood, also for repeated profiles and escaped mass. -/
theorem two_component_localGenerator {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {j k : ι} (hne : j ≠ k) (hj : 0 < m j) (hk : 0 < m k) {b d z : ℝ}
    (hwj : HasLocalGenerator (occupationPoint (μ j)) b)
    (hwk : HasLocalGenerator (occupationPoint (μ k)) d)
    (hz : z < (m j:ℝ)*b+(m k:ℝ)*d) : HasLocalGenerator p z := by
  obtain ⟨v,hv,hs,hp,hvint⟩ := single_test_of_witness hwj
  obtain ⟨u,hu,ht,hq,huint⟩ := single_test_of_witness hwk
  obtain ⟨y,_,hy⟩ := (μ j : Measure ℝ).nonempty_inter_support_of_pos (s := univ) (by simp)
  obtain ⟨w,_,hw⟩ := (μ k : Measure ℝ).nonempty_inter_support_of_pos (s := univ) (by simp)
  obtain ⟨f,hf⟩ := generator_anchor hv hs hp y
  obtain ⟨g,hg⟩ := generator_anchor hu ht hq w
  obtain ⟨B,hB⟩ := support_radius hs
  obtain ⟨C,hC⟩ := support_radius ht
  let l := ((m j:ℝ)*b + z-(m k:ℝ)*d)/2
  have hleft : l < (m j:ℝ)*anchorValue f (μ j) y := by
    rw [hf]; simp only [sub_self,sub_zero]
    exact (by dsimp [l]; linarith : l < (m j:ℝ)*b).trans_le (mul_le_mul_of_nonneg_left hvint (m j).coe_nonneg)
  have hright : z-l < (m k:ℝ)*anchorValue g (μ k) w := by
    rw [hg]; simp only [sub_self,sub_zero]
    exact (by dsimp [l]; linarith : z-l < (m k:ℝ)*d).trans_le (mul_le_mul_of_nonneg_left huint (m k).coe_nonneg)
  obtain ⟨U,ho,hpU,hall⟩ := two_component_anchors hr hm h1 hne hj hk f g hy hw hleft hright (B+C+|y-w|)
  let tests : Fin 2 → ℝ → ℝ := ![v,u]
  let levels : Fin 2 → ℝ := ![l,z-l]
  have hv' (i) : ContDiff ℝ 3 (tests i) := by fin_cases i <;> first | exact hv | exact hu
  have hs' (i) : HasCompactSupport (tests i) := by fin_cases i <;> first | exact hs | exact ht
  have hp' (i x) : 0 ≤ tests i x := by fin_cases i <;> first | exact hp x | exact hq x
  have he : ∑ i, levels i = z := by simp [levels,Fin.sum_univ_two]
  rw [← he]
  apply localGenerator_of_joint_centers ho hpU hv' hs' hp' levels
  intro ν hν
  obtain ⟨a,c,hac,ha,hc⟩ := hall ν hν
  have hdis : Disjoint (tsupport (fun x => v (x-(a-y)))) (tsupport (fun x => u (x-(c-w)))) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hB' := hB (a-y) x hx
    have hC' := hC (c-w) x hx'
    have heq : a-c = -(x-(a-y)) + (x-(c-w)) + (y-w) := by ring
    have hab := abs_add_le (-(x-(a-y))+(x-(c-w))) (y-w)
    have hab' := abs_add_le (-(x-(a-y))) (x-(c-w))
    rw [abs_neg] at hab'
    rw [heq] at hac
    linarith
  refine ⟨![a-y,c-w],?_,?_⟩
  · intro i t hit
    fin_cases i <;> fin_cases t <;> first | exact (hit rfl).elim | exact hdis | exact hdis.symm
  · intro i
    fin_cases i
    · exact ha.le.trans_eq (hf ν a)
    · exact hc.le.trans_eq (hg ν c)

/-- For two positive-mass smooth square densities the local lower bound is the
sum of their mass-weighted half-Dirichlet energies, with arbitrary strict slack. -/
theorem two_smooth_component_costs {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {j k : ι} (hne : j ≠ k) (hj : 0 < m j) (hk : 0 < m k)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hs : HasCompactSupport f) (hp : ∀ x, 0 ≤ f x)
    (hg : ContDiff ℝ 3 g) (ht : HasCompactSupport g) (hq : ∀ x, 0 ≤ g x)
    (hμj : (μ j : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (f x^2)))
    (hμk : (μ k : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (g x^2)))
    {z : ℝ} (hz : z < (m j:ℝ)*((∫ x, (deriv f x)^2)/2)+(m k:ℝ)*((∫ x, (deriv g x)^2)/2)) :
    HasLocalGenerator p z := by
  let F := (∫ x, (deriv f x)^2)/2
  let G := (∫ x, (deriv g x)^2)/2
  let δ := ((m j:ℝ)*F+(m k:ℝ)*G-z)/3
  have hδ : 0 < δ := by dsimp [δ,F,G]; linarith
  have hj' := NNReal.coe_pos.mpr hj
  have hk' := NNReal.coe_pos.mpr hk
  apply two_component_localGenerator hr hm h1 hne hj hk
    (localGenerator_smooth_square hf hs hp (μ j) hμj (show F-δ/(m j:ℝ) < F from sub_lt_self _ (div_pos hδ hj')))
    (localGenerator_smooth_square hg ht hq (μ k) hμk (show G-δ/(m k:ℝ) < G from sub_lt_self _ (div_pos hδ hk')))
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hj'.ne',mul_div_cancel₀ _ hk'.ne']
  dsimp [δ,F,G]
  linarith

end WXZ.Occupation
