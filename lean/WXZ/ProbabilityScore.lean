import WXZ.LogarithmicGeneratorBound
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

/-! Riesz representation of the distributional derivative on one probability
orbit. The resulting L² score keeps the squared norm bound from the generator. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace WXZ.Occupation

def HasProbabilityScore (μ : ProbabilityMeasure ℝ) (s : Lp ℝ 2 (μ : Measure ℝ)) : Prop :=
  ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
    (∫ x, deriv q x ∂(μ : Measure ℝ)) = ∫ x, s x*q x ∂(μ : Measure ℝ)

private def smoothTests : Submodule ℝ (ℝ → ℝ) where
  carrier := {q | ContDiff ℝ ∞ q ∧ HasCompactSupport q}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' _ _ hf := ⟨contDiff_const.smul hf.1,hf.2.smul_left⟩

private def testClass (μ : ProbabilityMeasure ℝ) : smoothTests →ₗ[ℝ] Lp ℝ 2 (μ : Measure ℝ) where
  toFun q := (q.property.1.continuous.memLp_of_hasCompactSupport (μ := (μ : Measure ℝ)) (p := 2) q.property.2).toLp q.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem testClass_ae (μ : ProbabilityMeasure ℝ) (q : smoothTests) :
    ⇑(testClass μ q) =ᵐ[(μ : Measure ℝ)] q.val :=
  (q.property.1.continuous.memLp_of_hasCompactSupport (μ := (μ : Measure ℝ)) (p := 2) q.property.2).coeFn_toLp

private def testDerivative (μ : ProbabilityMeasure ℝ) : smoothTests →ₗ[ℝ] ℝ where
  toFun q := ∫ x, deriv q.val x ∂(μ : Measure ℝ)
  map_add' q r := by
    have hd (q : smoothTests) := (contDiff_infty_iff_deriv.mp q.property.1).2.continuous.integrable_of_hasCompactSupport
      (μ := (μ : Measure ℝ)) q.property.2.deriv
    change (∫ x, deriv (q.val+r.val) x ∂(μ : Measure ℝ)) = _
    simp_rw [deriv_add (q.property.1.differentiable (by simp) _) (r.property.1.differentiable (by simp) _)]
    exact integral_add (hd q) (hd r)
  map_smul' c q := by
    change (∫ x, deriv (fun x => c*q.val x) x ∂(μ : Measure ℝ)) = _
    simp_rw [deriv_const_mul _ (q.property.1.differentiable (by simp) _)]
    exact integral_const_mul ..

theorem score_norm_sq (μ : ProbabilityMeasure ℝ) (s : Lp ℝ 2 (μ : Measure ℝ)) :
    ‖s‖^2 = ∫ x, (s x)^2 ∂(μ : Measure ℝ) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]; simp only [Real.inner_apply,sq]

theorem probability_score_exists (μ : ProbabilityMeasure ℝ) {b : ℝ} (hs : HasScoreBound μ b) :
    ∃ s : Lp ℝ 2 (μ : Measure ℝ), ‖s‖^2 ≤ 8*b ∧ HasProbabilityScore μ s := by
  let L := testClass μ
  let D := testDerivative μ
  let C := Real.sqrt (8*b)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC2 : C^2 = 8*b := Real.sq_sqrt (by linarith [hs.1])
  have bound (q : smoothTests) : ‖D q‖ ≤ C*‖L q‖ := by
    have he : ‖L q‖^2 = ∫ x, q.val x^2 ∂(μ : Measure ℝ) := (score_norm_sq μ _).trans
      (integral_congr_ae ((testClass_ae μ q).mono fun x hx => congrArg (fun a : ℝ => a^2) hx))
    have h := hs.2 q.val q.property.1 q.property.2
    change (D q)^2 ≤ _ at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow,hC2,he,Real.norm_eq_abs,sq_abs]; exact h
  have hker : LinearMap.ker L.rangeRestrict ≤ LinearMap.ker D := by
    intro q hq
    have he : L q = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hq)
    have hh := bound q
    rw [he,norm_zero,mul_zero,norm_le_zero_iff] at hh; exact hh
  have hsurj : Function.Surjective L.rangeRestrict := fun y => by
    obtain ⟨q,hq⟩ := y.property
    exact ⟨q,Subtype.ext hq⟩
  let T := L.rangeRestrict.liftOfSurjective hsurj ⟨D,hker⟩
  have hT (q) : T (L.rangeRestrict q) = D q := LinearMap.equivOfSurjective_apply hsurj hker
  have hTb (v) : ‖T v‖ ≤ C*‖v‖ := by
    obtain ⟨q,rfl⟩ := hsurj v; rw [hT]; exact bound q
  let A := T.mkContinuous C hTb
  obtain ⟨F,hF,hnorm⟩ := exists_extension_norm_eq (LinearMap.range L) A
  let s := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (μ : Measure ℝ))).symm F
  have hn : ‖s‖ ≤ C := by
    simpa [s,hnorm,A] using (hnorm.trans_le (T.mkContinuous_norm_le hC hTb) : ‖F‖ ≤ C)
  refine ⟨s,(pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq hC2,fun q hq hc => ?_⟩
  let t : smoothTests := ⟨q,hq,hc⟩
  have hh : inner ℝ s (L t) = D t := (InnerProductSpace.toDual_symm_apply ..).trans ((hF (L.rangeRestrict t)).trans (hT t))
  rw [L2.inner_def] at hh
  exact hh.symm.trans (integral_congr_ae ((testClass_ae μ t).mono fun x hx => by
    change (L t) x * s x = s x*q x
    rw [show (L t) x = q x from hx,mul_comm]))

end WXZ.Occupation
