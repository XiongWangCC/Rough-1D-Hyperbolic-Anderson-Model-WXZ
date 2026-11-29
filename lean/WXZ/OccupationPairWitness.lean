import WXZ.OccupationLocalWitness

/-! A sufficient two-point coordinate criterion for a local occupation witness.
The second point of the product measure is the translation center. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ZeroAtInfty Topology
namespace WXZ.Occupation
open BrownianModel

/-- Relative two-point coordinate for any continuous real test vanishing at infinity. -/
def pairTest (f : C₀(ℝ, ℝ)) : RelativeTest :=
  ⟨0, ⟨⟨fun x => f (x 0),f.continuous.comp (continuous_apply 0)⟩, by
    let e := Homeomorph.funUnique (Fin 1) ℝ
    exact f.zero_at_infty'.comp (show Tendsto e (cocompact _) (cocompact _) from e.map_cocompact.le)⟩⟩

theorem pairTest_integral (f : C₀(ℝ, ℝ)) (μ : ProbabilityMeasure ℝ) :
    testIntegral (pairTest f) μ = ∫ y, (∫ x, f (x-y) ∂(μ : Measure ℝ)) ∂(μ : Measure ℝ) := by
  let F := fun z : ℝ × ℝ => f (z.1-z.2)
  have hF : Integrable F ((μ : Measure ℝ).prod μ) := by
    apply (integrable_const ‖f.toBCF‖).mono' ((f.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
    exact .of_forall fun _ => f.toBCF.norm_coe_le_norm _
  exact ((measurePreserving_finTwoArrow (μ : Measure ℝ)).integral_comp' F).trans (integral_prod_symm F hF)

/-- A strict pair-coordinate inequality produces a witness on an open neighborhood
in the full coordinate closure. This does not require choosing centers continuously. -/
theorem localGenerator_of_pair {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (hs : HasCompactSupport v)
    (hp : ∀ x, 0 ≤ v x) (f : C₀(ℝ, ℝ)) (he : ∀ x, f x = generatorPotential (fun y => 1+v y) x)
    (p : CoordinateClosure) {z : ℝ} (hz : z < (p.val (pairTest f)).val) : HasLocalGenerator p z := by
  let U := {q : CoordinateClosure | z < (q.val (pairTest f)).val}
  have hU : IsOpen U := isOpen_lt continuous_const
    (continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val))
  refine ⟨U,hU,hz,1,fun _ => v,fun _ => hv,fun _ => hs,fun _ => hp,fun μ hμ => ?_⟩
  change z < testIntegral (pairTest f) μ at hμ
  rw [pairTest_integral] at hμ
  have hex : ∃ y : ℝ, z ≤ ∫ x, f (x-y) ∂(μ : Measure ℝ) := by
    by_contra! hn
    have hF : Integrable (fun y => ∫ x, f (x-y) ∂(μ : Measure ℝ)) (μ : Measure ℝ) := by
      have hprod : Integrable (fun z : ℝ × ℝ => f (z.2-z.1)) ((μ : Measure ℝ).prod μ) := by
        apply (integrable_const ‖f.toBCF‖).mono' ((f.continuous.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
        exact .of_forall fun _ => f.toBCF.norm_coe_le_norm _
      exact hprod.integral_prod_left
    have h := integral_mono hF (integrable_const z) (fun y => (hn y).le)
    simp only [integral_const,probReal_univ,one_smul] at h
    exact (not_lt_of_ge h) hμ
  obtain ⟨y,hy⟩ := hex
  refine ⟨fun _ => y,hy.trans_eq (integral_congr_ae (.of_forall fun x => ?_))⟩
  change f (x-y) = _
  rw [he]
  simp only [translatedProfile,Fin.sum_univ_one,generatorPotential,
    iteratedDeriv_const_add (by decide : 0 < 2),iteratedDeriv_comp_sub_const]

theorem generator_compact {v : ℝ → ℝ} (hs : HasCompactSupport v) :
    HasCompactSupport (generatorPotential (fun x => 1+v x)) := by
  let f := fun x => 1+v x
  have hs2 : HasCompactSupport (iteratedDeriv 2 v) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hs.deriv.deriv
  have he : generatorPotential f = (-iteratedDeriv 2 v) * (fun x => (2*f x)⁻¹) := by
    funext x; simp only [generatorPotential,f,iteratedDeriv_const_add (by decide : 0 < 2),div_eq_mul_inv,Pi.mul_apply,Pi.neg_apply]
  exact he ▸ hs2.neg.mul_right

/-- Compact support and continuity of the actual generator put it in the pair-test space. -/
def generatorPairFunction {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (hs : HasCompactSupport v)
    (hp : ∀ x, 0 ≤ v x) : C₀(ℝ, ℝ) := by
  let f := fun x => 1+v x
  have hf : ContDiff ℝ 3 f := contDiff_const.add hv
  have hc : Continuous (generatorPotential f) := (hf.continuous_iteratedDeriv 2 (by norm_num)).neg.div
    (continuous_const.mul hf.continuous) (fun x => mul_ne_zero (by norm_num) (by dsimp [f]; linarith [hp x]))
  exact ⟨⟨generatorPotential f,hc⟩,(generator_compact hs).is_zero_at_infty⟩

/-- Smooth positive perturbations can make the generator arbitrarily large
at the origin. -/
theorem exists_generator_at_zero (z : ℝ) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 3 v ∧ HasCompactSupport v ∧ (∀ x, 0 ≤ v x) ∧
      z < generatorPotential (fun x => 1+v x) 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let k := 6*(|z|+1)
  let w := fun x : ℝ => 1+Real.cos (k*x)
  let v := fun x => b x * w x
  have hv : ContDiff ℝ 3 v := b.contDiff.mul (by dsimp [w]; fun_prop)
  have hs : HasCompactSupport v := b.hasCompactSupport.mul_right
  have hp (x) : 0 ≤ v x := mul_nonneg b.nonneg (by dsimp [w]; linarith [Real.neg_one_le_cos (k*x)])
  refine ⟨v,hv,hs,hp,?_⟩
  have he : v =ᶠ[𝓝 0] w := b.eventuallyEq_one.mono (fun x hx => by simp [v,hx])
  have hd1 : deriv w = fun x => -Real.sin (k*x)*k := by
    funext x
    simpa [w] using (((Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)).const_add 1).deriv
  have hd2 : iteratedDeriv 2 w 0 = -k^2 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,hd1]
    have h := (((Real.hasDerivAt_sin (k*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul k)).neg.mul_const k).deriv
    simpa [pow_two] using h
  rw [generatorPotential,iteratedDeriv_const_add (by decide : 0 < 2),he.iteratedDeriv_eq 2,hd2,he.eq_of_nhds]
  simp only [w,mul_zero,Real.cos_zero,neg_neg]
  dsimp [k]; nlinarith [sq_nonneg (|z|),abs_nonneg z,le_abs_self z]

/-- The point represented by a Dirac probability has local certificates at
every finite rate, as required for an infinite-energy singular orbit. -/
theorem localGenerator_dirac (u z : ℝ) :
    HasLocalGenerator (occupationPoint ⟨Measure.dirac u, inferInstance⟩) z := by
  obtain ⟨v,hv,hs,hp,hz⟩ := exists_generator_at_zero z
  let f := generatorPairFunction hv hs hp
  apply localGenerator_of_pair hv hs hp f (fun _ => rfl)
  change z < testIntegral (pairTest f) (⟨Measure.dirac u, inferInstance⟩ : ProbabilityMeasure ℝ)
  refine lt_of_lt_of_eq ?_ (pairTest_integral f (⟨Measure.dirac u, inferInstance⟩ : ProbabilityMeasure ℝ)).symm
  change z < ∫ y, (∫ x, f (x-y) ∂Measure.dirac u) ∂Measure.dirac u
  simp only [integral_dirac,sub_self]
  exact hz

end WXZ.Occupation
