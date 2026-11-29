import WXZ.SquareRootPrimitive
import WXZ.FiniteComponentGenerator

/-! Sharp single-orbit Dirichlet recovery and its application to the moment
limit on the prescribed noise. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal
namespace WXZ.Occupation

theorem HasProbabilityScore.unique {μ : ProbabilityMeasure ℝ} {s t : Lp ℝ 2 (μ : Measure ℝ)}
    (hs : HasProbabilityScore μ s) (ht : HasProbabilityScore μ t) : s = t := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp s).locallyIntegrable (by norm_num))
    ((Lp.memLp t).locallyIntegrable (by norm_num))
  intro q hq hc
  simpa only [smul_eq_mul,mul_comm] using (hs q hq hc).symm.trans (ht q hq hc)

private theorem norm_sq_toLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [Real.inner_apply,hx,sq])

theorem profile_of_probability_score {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)]
    {s : Lp ℝ 2 (μ : Measure ℝ)} (hs : HasProbabilityScore μ s) :
    ∃ g : UnitProfile, (μ : Measure ℝ) = profileMeasure 1 g ∧ ‖g.dg‖^2 = ‖s‖^2/4 := by
  let w := scoreDensity μ s
  let u := fun x => √(w x)
  let d := fun x => -(s x*u x)/2
  obtain ⟨hp,hμ⟩ := scoreDensity_represents hs
  have hw : Continuous w := continuous_scoreDensity μ s
  have hm := hw.measurable.ennreal_ofReal
  have top (ν : Measure ℝ) : ∀ᵐ x ∂ν, ENNReal.ofReal (w x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hwt (f : ℝ → ℝ) : Integrable f (μ : Measure ℝ) ↔ Integrable (fun x => w x*f x) volume := by
    rw [hμ,integrable_withDensity_iff_integrable_smul' hm (top volume)]
    simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,w]
  have hmass (f : ℝ → ℝ) : (∫ x, f x ∂(μ : Measure ℝ)) = ∫ x, w x*f x := by
    rw [hμ,integral_withDensity_eq_integral_toReal_smul hm (top volume)]
    simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,w]
  have hint (f : ℝ → ℝ) (a b : ℝ) : (∫ x in a..b, f x ∂(μ : Measure ℝ)) = ∫ x in a..b, w x*f x := by
    rw [hμ]; unfold intervalIntegral
    simp only [setIntegral_withDensity_eq_setIntegral_toReal_smul hm (top _) f measurableSet_Ioc,
      ENNReal.toReal_ofReal (hp _),smul_eq_mul,w]
  have hi : Integrable w := by simpa using (hwt _).mp (integrable_const (μ := (μ : Measure ℝ)) (1:ℝ))
  have h1 : (∫ x, w x) = 1 := by simpa using (hmass (fun _ => 1)).symm
  have hu2 (x) : u x^2 = w x := Real.sq_sqrt (hp x)
  have hd2 (x) : d x^2 = (w x*(s x)^2)/4 := by dsimp [d]; rw [div_pow,neg_sq,mul_pow,hu2]; ring
  have mU : MemLp u 2 volume := (memLp_two_iff_integrable_sq hw.sqrt.aestronglyMeasurable).mpr (by change Integrable (fun x => u x^2) volume; simpa only [hu2] using hi)
  have hsm : Measurable (s : ℝ → ℝ) := (Lp.stronglyMeasurable s).measurable
  have mD : MemLp d 2 volume := by
    apply (memLp_two_iff_integrable_sq ((hsm.mul hw.sqrt.measurable).neg.div_const 2).aestronglyMeasurable).mpr
    change Integrable (fun x => d x^2) volume
    simp only [hd2]
    exact ((hwt _).mp ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable s)).mp (Lp.memLp s))).div_const 4
  have hws := (hwt _).mp ((Lp.memLp s).integrable (by norm_num))
  have hprim (a b : ℝ) : w b-w a = ∫ x in a..b, -(w x*s x) := by
    rw [intervalIntegral.integral_neg,← hint]; exact scoreDensity_sub μ s a b
  have hdloc := mD.locallyIntegrable (by norm_num)
  have huprim := squareRoot_primitive hw hp hsm hws.neg.locallyIntegrable hprim hdloc
  have hn : ‖mU.toLp u‖ = 1 := by
    have he := norm_sq_toLp mU; simp only [hu2,h1] at he; nlinarith [norm_nonneg (mU.toLp u)]
  let g : UnitProfile := ⟨mU.toLp u,mD.toLp d,hn,fun q hq hc => by
    calc
      _ = ∫ x, u x*deriv q x := integral_congr_ae (mU.coeFn_toLp.mono fun x hx => by rw [hx])
      _ = -(∫ x, d x*q x) := weakDerivative_of_primitive hdloc huprim q hq hc
      _ = _ := congrArg Neg.neg (integral_congr_ae (mD.coeFn_toLp.mono fun x hx => by rw [hx]))⟩
  refine ⟨g,?_,?_⟩
  · calc
      _ = volume.withDensity (fun x => ENNReal.ofReal (w x)) := hμ
      _ = _ := by
        simp only [profileMeasure,ENNReal.ofReal_one,one_smul]
        exact withDensity_congr_ae (mU.coeFn_toLp.mono fun x hx => congrArg ENNReal.ofReal (by
          change w x = ((mU.toLp u) x)^2; rw [hx,hu2]))
  · change ‖mD.toLp d‖^2 = _
    simp only [norm_sq_toLp,hd2,integral_div,score_norm_sq,hmass (fun x => (s x)^2)]

theorem single_orbit_dirichlet_recovery : SingleOrbitDirichletRecovery := by
  intro μ
  by_cases hinf : ∀ z, HasLocalGenerator (occupationPoint μ) z
  · exact Or.inl hinf
  push Not at hinf
  obtain ⟨b,hb⟩ := hinf
  let : NullSingletonClass (μ : Measure ℝ) := no_atoms_of_no_local hb
  obtain ⟨s,_,hs⟩ := probability_score_exists μ (score_bound_of_no_local μ hb)
  obtain ⟨g,hg,hcost⟩ := profile_of_probability_score hs
  refine Or.inr ⟨g,hg,fun z hz => ?_⟩
  by_contra hh
  obtain ⟨t,ht,htest⟩ := probability_score_exists μ (score_bound_of_no_local μ hh)
  rw [← hs.unique htest] at ht
  linarith

/-- The generator lower bound holds on every represented countable family. -/
theorem joint_family_dirichlet_recovery : JointFamilyDirichletRecovery :=
  joint_recovery_of_single single_orbit_dirichlet_recovery

end WXZ.Occupation

namespace WXZ.BrownianModel

theorem momentTheoremFor_of_orbit_decompositions {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hr : Occupation.HasOrbitDecompositions) : MomentTheoremFor W :=
  momentTheoremFor_of_single_recovery W hr Occupation.single_orbit_dirichlet_recovery

end WXZ.BrownianModel
