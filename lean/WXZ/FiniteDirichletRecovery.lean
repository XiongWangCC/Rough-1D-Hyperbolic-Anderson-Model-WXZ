import WXZ.FamilyDirichletReduction
import WXZ.UnitTestProfile

/-! Reduction of countable family recovery to single-orbit Dirichlet
identification and simultaneous transfer on finite positive-mass subfamilies. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation

/-- The remaining one-orbit variational problem includes singular measures and
square densities whose square roots lack a weak derivative in L². -/
def SingleOrbitDirichletRecovery : Prop := ∀ μ : ProbabilityMeasure ℝ,
  (∀ z : ℝ, HasLocalGenerator (occupationPoint μ) z) ∨
    ∃ g : UnitProfile, (μ : Measure ℝ) = profileMeasure 1 g ∧
      ∀ b : ℝ, b < ‖g.dg‖^2/2 → HasLocalGenerator (occupationPoint μ) b

/-- Jointly transfer local tests on any finite subset of positive-mass indices. -/
def FiniteComponentTransfer : Prop := ∀ (ι : Type) [Countable ι] (p : CoordinateClosure)
    (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ), Summable (fun i => (m i:ℝ)) →
    (∑' i, (m i:ℝ)) ≤ 1 → RepresentsOrbitFamily p m μ →
    ∀ (J : Finset ι) (b : ι → ℝ), (∀ i ∈ J, 0 < m i) →
      (∀ i ∈ J, HasLocalGenerator (occupationPoint (μ i)) (b i)) →
      ∀ z : ℝ, z < ∑ i ∈ J, (m i:ℝ)*b i → HasLocalGenerator p z

/-- Nonnegative finite energy sums control both possible countable limits.
An unbounded family of finite sums gives witnesses at every real level. -/
theorem countable_cost_of_finite {ι : Type*} {p : CoordinateClosure} {E : ι → ℝ}
    (hE : ∀ i, 0 ≤ E i)
    (hf : ∀ (J : Finset ι) (z : ℝ), z < (∑ i ∈ J, E i)/2 → HasLocalGenerator p z) :
    (∀ z : ℝ, HasLocalGenerator p z) ∨
      (Summable E ∧ ∀ z : ℝ, z < (∑' i, E i)/2 → HasLocalGenerator p z) := by
  by_cases hs : Summable E
  · right; refine ⟨hs,fun z hz => ?_⟩
    obtain ⟨J,hJ⟩ := (hs.hasSum.eventually_const_lt (by linarith : 2*z < ∑' i, E i)).exists
    exact hf J z (by linarith)
  · left; intro z
    have h : ¬ ∀ J : Finset ι, ∑ i ∈ J, E i ≤ 2*z := fun h => hs (summable_of_sum_le hE h)
    push Not at h
    obtain ⟨J,hJ⟩ := h
    exact hf J z (by linarith)

/-- Once single orbits and finite transfer are known, no separate infinite
family selection theorem is needed. Zero-mass entries may have arbitrary laws. -/
theorem joint_recovery_of_finite (hs : SingleOrbitDirichletRecovery) (hf : FiniteComponentTransfer) :
    JointFamilyDirichletRecovery := by
  classical
  intro ι _ p m μ hm h1 hr
  by_cases hi : ∃ j, 0 < m j ∧ ∀ z : ℝ, HasLocalGenerator (occupationPoint (μ j)) z
  · obtain ⟨j,hj,hjtest⟩ := hi
    left; intro z
    apply component_localGenerator hr hm h1 j hj (hjtest ((z+1)/(m j:ℝ)))
    rw [mul_div_cancel₀ _ (NNReal.coe_pos.mpr hj).ne']; linarith
  have hcomponent (i : ι) : ∃ g : UnitProfile,
      m i • (μ i : Measure ℝ) = profileMeasure (m i:ℝ) g ∧
      (0 < m i → ∀ b : ℝ, b < ‖g.dg‖^2/2 → HasLocalGenerator (occupationPoint (μ i)) b) := by
    by_cases hi' : 0 < m i
    · rcases hs (μ i) with hinf|⟨g,hg,hgen⟩
      · exact (hi ⟨i,hi',hinf⟩).elim
      refine ⟨g,?_,fun _ => hgen⟩
      rw [hg]
      simp [profileMeasure]
    · have hz := le_antisymm (le_of_not_gt hi') zero_le
      exact ⟨unitProfile_nonempty.some,by simp [hz,profileMeasure],fun h => (hi' h).elim⟩
  choose g hg ht using hcomponent
  let E := fun i => (m i:ℝ)*‖(g i).dg‖^2
  have hE (i) : 0 ≤ E i := mul_nonneg (m i).coe_nonneg (sq_nonneg _)
  have hfinite (J : Finset ι) (z : ℝ) (hz : z < (∑ i ∈ J, E i)/2) : HasLocalGenerator p z := by
    let K := J.filter (fun i => 0 < m i)
    have hpos (i) (hi : i ∈ K) : 0 < m i := (Finset.mem_filter.mp hi).2
    have he : ∑ i ∈ K, E i = ∑ i ∈ J, E i := by
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro i hi hout
      have heq : m i = 0 := le_antisymm (le_of_not_gt (fun h => hout (Finset.mem_filter.mpr ⟨hi,h⟩))) zero_le
      simp [E,heq]
    let δ := ((∑ i ∈ J, E i)/2-z)/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let b := fun i => ‖(g i).dg‖^2/2-δ
    apply hf ι p m μ hm h1 hr K b hpos (fun i hi => ht i (hpos i hi) _ (sub_lt_self _ hδ))
    have hb (i) : (m i:ℝ)*b i = E i/2 - (m i:ℝ)*δ := by dsimp [b,E]; ring
    simp_rw [hb]
    rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_mul,he]
    have hmass := (hm.sum_le_tsum K fun i _ => (m i).coe_nonneg).trans h1
    have hslack := mul_le_mul_of_nonneg_right hmass hδ.le
    dsimp [δ] at *
    linarith
  rcases countable_cost_of_finite hE hfinite with hinf|⟨hS,hgen⟩
  · exact Or.inl hinf
  · exact Or.inr ⟨g,hg,hS,hgen⟩

end WXZ.Occupation

namespace WXZ.BrownianModel

theorem momentTheoremFor_of_finite_recovery {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hr : Occupation.HasOrbitDecompositions) (hs : Occupation.SingleOrbitDirichletRecovery)
    (hf : Occupation.FiniteComponentTransfer) : MomentTheoremFor W :=
  momentTheoremFor_of_family_recovery W hr (Occupation.joint_recovery_of_finite hs hf)

end WXZ.BrownianModel
