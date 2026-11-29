import WXZ.OccupationFamilyWitness

/-! Two deterministic targets suffice for the joint moment theorem:
representation of all closure points and joint Dirichlet recovery on each family. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation
variable {cap : ℝ} [Fact (cap ≤ 1)]

theorem represents_full_orbit (μ : ProbabilityMeasure ℝ) :
    RepresentsOrbitFamily (occupationPoint μ) (fun _ : Unit => (1:ℝ≥0)) (fun _ => μ) := by
  intro q
  change testIntegral q μ = _
  simp [tsum_fintype]

theorem band_of_represented_family {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    {H : ℝ} (hH : H < cap) (R : ℝ) :
    extendedBandFunctional hH R p =
      configurationFunctional H R (fun j => m j • (μ j : Measure ℝ)) := by
  unfold extendedBandFunctional configurationFunctional
  rw [hr (bandTest hH R)]
  exact congrArg Real.sqrt (tsum_congr (fun j => bandTest_integral hH R _))

/-- The existence direction needed for the upper bound includes the empty family,
repeated orbits, and mass lost in the unbounded spatial domain. -/
def HasOrbitDecompositions : Prop := ∀ p : CoordinateClosure,
  ∃ (ι : Type) (_ : Countable ι) (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ),
    Summable (fun j => (m j:ℝ)) ∧ (∑' j, (m j:ℝ)) ≤ 1 ∧ RepresentsOrbitFamily p m μ

/-- Every represented family either admits arbitrarily high neighborhood tests,
or has square Sobolev densities and tests below their summed Dirichlet cost.
The component equality includes its mass, allowing arbitrary zero-mass entries. -/
def JointFamilyDirichletRecovery : Prop := ∀ (ι : Type) [Countable ι] (p : CoordinateClosure)
    (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ), Summable (fun j => (m j:ℝ)) →
    (∑' j, (m j:ℝ)) ≤ 1 → RepresentsOrbitFamily p m μ →
    (∀ z : ℝ, HasLocalGenerator p z) ∨
      ∃ g : ι → UnitProfile, (∀ j, m j • (μ j : Measure ℝ) = profileMeasure (m j : ℝ) (g j)) ∧
        Summable (fun j => (m j:ℝ)*‖(g j).dg‖^2) ∧
        ∀ z : ℝ, z < (∑' j, (m j:ℝ)*‖(g j).dg‖^2)/2 → HasLocalGenerator p z

/-- Compactified band superlevels need only the existence of orbit decompositions
and the local lower test at the summed Dirichlet cost of a represented family. -/
theorem local_separation_of_orbit_decompositions (hr : HasOrbitDecompositions)
    (hd : JointFamilyDirichletRecovery) {H : ℝ} (hH : H < cap) (R : ℝ) :
    LocalDirichletSeparation hH R := by
  intro a ha x hx r hcost p hp ε hε
  obtain ⟨ι,hι,m,μ,hm,h1,hrep⟩ := hr p
  let : Countable ι := hι
  rcases hd ι p m μ hm h1 hrep with hinf|⟨g,hg,hs,htest⟩
  · exact hinf _
  · rw [band_of_represented_family hrep hH R] at hp
    simp_rw [hg] at hp
    have hb := hcost ι (fun j => (m j:ℝ)) g (fun j => (m j).coe_nonneg) hm h1 hs hp
    exact htest _ (by linarith)

end WXZ.Occupation

namespace WXZ.BrownianModel
/-- Joint moment asymptotics on the given noise from the two deterministic
orbit statements, shared by all Hurst parameters and positive band radii. -/
theorem momentTheoremFor_of_family_recovery {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hr : Occupation.HasOrbitDecompositions) (hd : Occupation.JointFamilyDirichletRecovery) :
    MomentTheoremFor W :=
  momentTheoremFor_of_local_separation W (fun _ hH R _ =>
    Occupation.local_separation_of_orbit_decompositions hr hd hH R)

end WXZ.BrownianModel
