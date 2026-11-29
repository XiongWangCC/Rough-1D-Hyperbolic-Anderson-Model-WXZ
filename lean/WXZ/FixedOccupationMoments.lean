import WXZ.BrownianCutoffMoments

/-! Compare the occupation moments at a deterministic time with the moments at an independent
exponential clock. The time integrand is nonnegative even before chronological ordering. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WXZ.BrownianModel

private def jointCharacter (i : Fin 2) {n : ℕ} (ξ t : Fin n → ℝ) : ℂ :=
  ∫ ω, ∏ j, Complex.exp (((ξ j * realPath i ω (t j) : ℝ) : ℂ) * Complex.I) ∂law

private theorem jointCharacter_positive (i : Fin 2) {n : ℕ} (ξ t : Fin n → ℝ) :
    ∃ u : ℝ, 0 ≤ u ∧ jointCharacter i ξ t = (u:ℂ) := by
  let v := fun j => (t j).toNNReal
  let σ := Tuple.sort v
  let T : Fin (n+1) → ℝ≥0 := Fin.cons 0 (v ∘ σ)
  have hT : Monotone T := by
    intro j k hjk
    cases j using Fin.cases with
    | zero => exact bot_le
    | succ j =>
      cases k using Fin.cases with
      | zero => exact False.elim ((not_le_of_gt (Fin.succ_pos j)) hjk)
      | succ k => exact Tuple.monotone_sort v (Fin.succ_le_succ_iff.mp hjk)
  have h := ordered_position_characters i T hT rfl (ξ ∘ σ)
  let a := fun k : Fin n => Real.exp (-((T k.succ:ℝ) - (T k.castSucc:ℝ)) * (suffixFrequency (ξ ∘ σ) k)^2 / 2)
  refine ⟨∏ k, a k, Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le, ?_⟩
  rw [Complex.ofReal_prod]
  refine Eq.trans (integral_congr_ae ?_) h
  exact .of_forall fun ω => (Equiv.prod_comp σ (fun j => Complex.exp (((ξ j * realPath i ω (t j) : ℝ) : ℂ) * Complex.I))).symm

private theorem integrable_character_cube (i : Fin 2) {n : ℕ} (ξ : Fin n → ℝ) (s : ℝ) :
    Integrable (Function.uncurry fun (ω : Sample) (t : Fin n → ℝ) =>
      ∏ j, Complex.exp (((ξ j * realPath i ω (t j) : ℝ) : ℂ) * Complex.I))
      (law.prod (Measure.pi fun _ => volume.restrict (Ioc 0 s))) := by
  have hm (j : Fin n) : Measurable (fun z : Sample × (Fin n → ℝ) => realPath i z.1 (z.2 j)) :=
    (measurable_realPath i).comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    exact Finset.measurable_prod _ fun j _ => by fun_prop
  · exact .of_forall fun z => by
      change ‖∏ j, Complex.exp (((ξ j * realPath i z.1 (z.2 j) : ℝ) : ℂ) * Complex.I)‖ ≤ 1
      simp only [norm_prod, Complex.norm_exp_ofReal_mul_I, Finset.prod_const_one, le_refl]

private theorem fixed_product_cube (i : Fin 2) {n : ℕ} (ξ : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) s (ξ j) ∂law) =
      ∫ t, jointCharacter i ξ t ∂Measure.pi (fun _ => volume.restrict (Ioc 0 s)) := by
  unfold jointCharacter
  rw [← integral_integral_swap (integrable_character_cube i ξ s)]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    dsimp only
    rw [integral_fintype_prod_eq_prod (fun j r => Complex.exp (((ξ j * realPath i ω r : ℝ) : ℂ) * Complex.I))]
    simp [Occupation.multiplier, intervalIntegral.integral_of_le hs]

/-- The fixed-time single-path occupation moment is real and nonnegative. -/
theorem fixed_multiplier_positive (i : Fin 2) {n : ℕ} (ξ : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u : ℝ, 0 ≤ u ∧ (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) s (ξ j) ∂law) = (u:ℂ) := by
  rw [fixed_product_cube i ξ hs]
  refine ⟨_, integral_nonneg (μ := Measure.pi (fun _ : Fin n => volume.restrict (Ioc 0 s))) (f := fun t => (jointCharacter i ξ t).re) (fun t => ?_), ?_⟩
  · obtain ⟨u,hu,he⟩ := jointCharacter_positive i ξ t
    simpa [he] using hu
  · rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact .of_forall fun t => by obtain ⟨u,_,h⟩ := jointCharacter_positive i ξ t; simp [h]

/-- At a fixed time s the nonnegative single-path moment is bounded by exp(s)
times the permutation resolvent of the stopped path. -/
theorem fixed_multiplier_le_stopped (i : Fin 2) {n : ℕ} [NeZero n] (ξ : Fin n → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) s (ξ j) ∂law).re ≤
      Real.exp s * permutationResolvent ξ := by
  let μ := Measure.pi fun _ : Fin n => volume.restrict (Ioi (0:ℝ))
  let B : Set (Fin n → ℝ) := univ.pi fun _ => Iic s
  let T := fun t : Fin n → ℝ => Finset.univ.sup' Finset.univ_nonempty t
  let K := jointCharacter i ξ
  let G := fun t => (Real.exp (-(T t)) : ℂ) * K t
  have hgi : Integrable G μ := integrable_weighted_position_characters i i ξ
  have he : (∫ t, G t ∂μ) = (permutationResolvent ξ : ℂ) :=
    (stopped_multiplier_product i i ξ).symm.trans (stopped_multiplier_prefix i i ξ)
  have hg (t) : (G t).re = Real.exp (-(T t)) * (K t).re := by simp only [G, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hp (t) : 0 ≤ (K t).re := by obtain ⟨u,hu,h⟩ := jointCharacter_positive i ξ t; simpa [K,h] using hu
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have hμ : μ.restrict B = Measure.pi (fun _ : Fin n => volume.restrict (Ioc 0 s)) := by
    rw [Measure.restrict_pi_pi]
    simp [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  have hki : IntegrableOn K B μ := by rw [IntegrableOn,hμ]; exact (integrable_character_cube i ξ s).integral_prod_right
  rw [fixed_product_cube i ξ hs, ← hμ]
  change RCLike.re (∫ t in B, K t ∂μ) ≤ _
  rw [← integral_re hki]
  have hscale := hgi.re.const_mul (Real.exp s)
  calc
    _ ≤ ∫ t in B, Real.exp s * (G t).re ∂μ := by
      apply setIntegral_mono_on hki.re hscale.integrableOn hB
      intro t ht
      change (K t).re ≤ Real.exp s * (G t).re
      rw [hg, ← mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_left (hp t)
      apply Real.one_le_exp
      have hT : T t ≤ s := Finset.sup'_le _ _ fun j _ => ht j (mem_univ j)
      linarith
    _ ≤ ∫ t, Real.exp s * (G t).re ∂μ := setIntegral_le_integral hscale
      (.of_forall fun t => by change 0 ≤ Real.exp s * (G t).re; rw [hg]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hp _)))
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact (integral_re hgi).trans (congrArg Complex.re he)

end WXZ.BrownianModel
