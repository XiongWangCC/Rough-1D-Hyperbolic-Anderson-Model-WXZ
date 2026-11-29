import WXZ.TranslatedOccupationUpper

/-! Local deterministic certificates for the Brownian closed-set upper bound.
The compact cover uses arbitrary probability measures in each neighborhood, so
the remaining separation problem contains no Brownian process or clock. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation
variable {cap : ℝ} [Fact (cap ≤ 1)]
open BrownianModel

/-- Near this coordinate point, every probability measure admits real centers
at which the integral of the translated generator is at least the threshold. -/
def HasLocalGenerator (p : CoordinateClosure) (z : ℝ) : Prop :=
  ∃ (U : Set CoordinateClosure), IsOpen U ∧ p ∈ U ∧
    ∃ (m : ℕ) (v : Fin m → ℝ → ℝ), (∀ j, ContDiff ℝ 3 (v j)) ∧
      (∀ j, HasCompactSupport (v j)) ∧ (∀ j x, 0 ≤ v j x) ∧
      ∀ μ : ProbabilityMeasure ℝ, occupationPoint μ ∈ U →
        ∃ a : Fin m → ℝ, z ≤ ∫ x, generatorPotential (fun y => 1+translatedProfile v a y) x ∂(μ : Measure ℝ)

theorem hasLocalGenerator_nonpositive (p : CoordinateClosure) {z : ℝ} (hz : z ≤ 0) :
    HasLocalGenerator p z := by
  refine ⟨univ,isOpen_univ,mem_univ _,0,fun _ _ => 0,fun j => j.elim0,fun j => j.elim0,
    fun j => j.elim0, fun μ _ => ⟨fun j => j.elim0,?_⟩⟩
  simpa [generatorPotential, translatedProfile,iteratedDeriv_succ,iteratedDeriv_zero] using hz

/-- A finite subcover turns the translated-generator probability bound into the
upper rate on any compact subset admitting pointwise deterministic witnesses. -/
theorem compact_generator_upper {S : Set CoordinateClosure} (hS : IsCompact S) {z : ℝ}
    (hw : ∀ p ∈ S, HasLocalGenerator p z) (i : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ ht : 0 < t,
      law.real {ω | brownianOccupationPoint i ω ht ∈ S} ≤ Real.exp ((-z+δ)*t) := by
  classical
  choose U ho hu m v hv hs hp htest using fun p : S => hw p p.property
  obtain ⟨J,hcover⟩ := hS.elim_finite_subcover U ho (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hu _⟩)
  let d := δ/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hr := (eventually_all_finset J).2 (fun p _ =>
    translated_occupation_rate (hv p) (hs p) (hp p) i z hd)
  filter_upwards [hr, eventually_ge_atTop (Real.log ((J.card:ℝ)+1)/d)] with t hrate htlog
  intro ht
  let E := fun p : S => {ω | ∃ a, z ≤ occupationTest (generatorPotential
    (fun x => 1+translatedProfile (v p) a x)) i t.toNNReal ω}
  have hin : {ω | brownianOccupationPoint i ω ht ∈ S} ⊆ ⋃ p ∈ J, E p := by
    intro ω hω
    obtain ⟨p,hp'⟩ := mem_iUnion.mp (hcover hω)
    obtain ⟨hj,hu'⟩ := mem_iUnion.mp hp'
    obtain ⟨a,ha⟩ := htest p (brownianOccupationProbability i ω ht) hu'
    refine mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hj,a,?_⟩⟩
    change z ≤ ∫ x, _ ∂normalizedMeasure (realPath i ω) t at ha
    simpa only [occupationTest,Real.coe_toNNReal t ht.le] using ha
  have hcard : (J.card:ℝ) ≤ Real.exp (d*t) := by
    apply le_trans (by linarith : (J.card:ℝ) ≤ J.card+1)
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    simpa only [mul_comm] using (div_le_iff₀ hd).mp htlog
  calc
    _ ≤ law.real (⋃ p ∈ J, E p) := measureReal_mono hin (measure_ne_top law _)
    _ ≤ ∑ p ∈ J, law.real (E p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ J, Real.exp ((-z+d)*t) := Finset.sum_le_sum hrate
    _ = J.card * Real.exp ((-z+d)*t) := by simp
    _ ≤ Real.exp (d*t) * Real.exp ((-z+d)*t) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [d]; ring

/-- Deterministic local separation at the Dirichlet cost. Its quantifiers
include all points of the coordinate closure, including diffuse and singular limits. -/
def LocalDirichletSeparation {H : ℝ} (hH : H < cap) (R : ℝ) : Prop :=
  ∀ a > (0:ℝ), ∀ x ≥ (0:ℝ), ∀ r : ℝ,
    (∀ (ι : Type) [Countable ι] (m : ι → ℝ) (g : ι → UnitProfile),
      (∀ j, 0 ≤ m j) → Summable m → (∑' j, m j) ≤ 1 →
      Summable (fun j => m j * ‖(g j).dg‖ ^ 2) →
      x ≤ a * configurationFunctional H R (fun j => profileMeasure (m j) (g j)) →
      r ≤ (∑' j, m j * ‖(g j).dg‖ ^ 2)/2) →
    ∀ p : CoordinateClosure, x ≤ a * extendedBandFunctional hH R p →
      ∀ ε > (0:ℝ), HasLocalGenerator p (r-ε)

theorem occupation_superlevel_of_local_separation {H : ℝ} (hH : H < cap) (R : ℝ)
    (hsep : LocalDirichletSeparation hH R) (i : Fin 2) : OccupationSuperlevelUpper H R i := by
  intro a ha x hx r hcost δ hδ
  let S := {p | x ≤ a * extendedBandFunctional hH R p}
  have hS : IsClosed S := isClosed_le continuous_const ((continuous_extendedBandFunctional hH R).const_mul a)
  have hd : 0 < δ/2 := by linarith
  have h := compact_generator_upper hS.isCompact
    (fun p hp => hsep a ha x hx r hcost p hp (δ/2) hd) i hd
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hb ht
  have he : {ω | x ≤ a * pathBandFunctional H R t i ω} =
      {ω | brownianOccupationPoint i ω ht ∈ S} := by
    ext ω
    change (x ≤ a * _) ↔ (x ≤ a * extendedBandFunctional hH R (occupationPoint _))
    rw [extendedBandFunctional_eq]; rfl
  rw [he]
  exact (hb ht).trans_eq (by congr 2; ring)

end WXZ.Occupation

namespace WXZ.BrownianModel
/-- On the given noise, deterministic separation of compactified occupation
points suffices for Theorem 1.2 on every actual global solution. -/
theorem momentTheoremFor_of_local_separation {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hsep : -(1/4:ℝ) < H → ∀ hH : H < 1/2, ∀ R > (0:ℝ), Occupation.LocalDirichletSeparation hH R) :
    MomentTheoremFor W :=
  momentTheoremFor_of_occupation_superlevel W (fun hlo hH R hR =>
    Occupation.occupation_superlevel_of_local_separation hH R (hsep hlo hH R hR))

end WXZ.BrownianModel
