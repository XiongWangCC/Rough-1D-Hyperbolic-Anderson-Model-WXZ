import WXZ.FixedOccupationMoments
import WXZ.BrownianAnnulusEstimate

/-! At deterministic times the positive single-path frequency kernels compare with the
stopped resolvents, with a factor exp(s+t) for the independent paths together. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ComplexConjugate
namespace WXZ.BrownianModel

private def singleMoment (i : Fin 2) {n : ℕ} (s : ℝ) (ξ : Fin n → ℝ) :=
  (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) s (ξ j) ∂law).re

private def crossAt (s t : ℝ) (ω : Sample) (x : ℝ) :=
  Occupation.multiplier (realPath 0 ω) s x * conj (Occupation.multiplier (realPath 1 ω) t x)

private theorem measurable_crossAt (s t : ℝ) : Measurable (Function.uncurry (crossAt s t)) := by
  have hm (i : Fin 2) (u : ℝ) : Measurable (fun z : Sample × ℝ => Occupation.multiplier (realPath i z.1) u z.2) :=
    Occupation.measurable_multiplier ((measurable_realPath i).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const measurable_snd
  exact (hm 0 s).mul (Complex.continuous_conj.measurable.comp (hm 1 t))

private theorem norm_crossAt {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ω : Sample) (x : ℝ) :
    ‖crossAt s t ω x‖ ≤ s*t := by
  rw [crossAt, norm_mul, Complex.norm_conj]
  exact mul_le_mul (Occupation.multiplier_norm_le _ hs _) (Occupation.multiplier_norm_le _ ht _) (norm_nonneg _) hs

private theorem crossAt_mean {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {n : ℕ} (ξ : Fin n → ℝ) :
    (∫ ω, ∏ j, crossAt s t ω (ξ j) ∂law) = ((singleMoment 0 s ξ * singleMoment 1 t ξ : ℝ) : ℂ) := by
  let f := fun (u : ℝ) (p : ℝ≥0 → ℝ) => ∏ j, Occupation.multiplier (fun v => brownian v.toNNReal p) u (ξ j)
  have hm (u : ℝ) : Measurable (f u) := Finset.measurable_prod _ fun j _ =>
    Occupation.measurable_multiplier (measurable_brownian_uncurry.comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)) measurable_const measurable_const
  have hi : IndepFun (fun ω : Sample => ω (.inl (0:Fin 2))) (fun ω => ω (.inl (1:Fin 2))) law :=
    (iIndepFun_pi (μ := marginal) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)).indepFun (by decide)
  have he := hi.integral_fun_comp_mul_comp (measurable_pi_apply _).aemeasurable
    (measurable_pi_apply _).aemeasurable (hm s).aestronglyMeasurable
    (Complex.continuous_conj.measurable.comp (hm t)).aestronglyMeasurable
  simp only [crossAt, Finset.prod_mul_distrib, ← map_prod]
  change (∫ ω, f s (ω (.inl (0:Fin 2))) * conj (f t (ω (.inl (1:Fin 2)))) ∂law) = _
  refine he.trans ?_
  change (∫ ω, f s (ω (.inl (0:Fin 2))) ∂law) * (∫ ω, conj (f t (ω (.inl (1:Fin 2)))) ∂law) = _
  rw [integral_conj]
  obtain ⟨a,_,ha⟩ := fixed_multiplier_positive 0 ξ hs
  obtain ⟨b,_,hb⟩ := fixed_multiplier_positive 1 ξ ht
  change (∫ ω, ∏ j, Occupation.multiplier (realPath 0 ω) s (ξ j) ∂law) *
    conj (∫ ω, ∏ j, Occupation.multiplier (realPath 1 ω) t (ξ j) ∂law) = _
  simp only [singleMoment, ha, hb, Complex.ofReal_re, Complex.ofReal_mul, Complex.conj_ofReal]

private theorem crossAt_moment (ν : Measure ℝ) [IsFiniteMeasure ν] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (n : ℕ) :
    (∫ ω, (∫ x, crossAt s t ω x ∂ν)^n ∂law) =
      ↑(∫ ξ : Fin n → ℝ, singleMoment 0 s ξ * singleMoment 1 t ξ ∂Measure.pi (fun _ => ν)) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let F := fun (ω : Sample) (ξ : Fin n → ℝ) => ∏ j, crossAt s t ω (ξ j)
  have hm : Measurable (Function.uncurry F) := Finset.measurable_prod _ fun j _ =>
    (measurable_crossAt s t).comp (f := fun z : Sample × (Fin n → ℝ) => (z.1,z.2 j))
      (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  have hi : Integrable (Function.uncurry F) (law.prod μ) := by
    apply (integrable_const ((s*t)^n)).mono' hm.aestronglyMeasurable
    exact .of_forall fun z => by
      change ‖∏ j, crossAt s t z.1 (z.2 j)‖ ≤ _
      rw [norm_prod]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg (crossAt s t z.1 (z.2 j)))
        (fun j _ => norm_crossAt hs ht z.1 (z.2 j))
  calc
    _ = ∫ ω, ∫ ξ, F ω ξ ∂μ ∂law := by
      apply integral_congr_ae
      exact .of_forall fun ω => by
        dsimp [F, μ]
        rw [integral_fintype_prod_eq_prod (fun _ x => crossAt s t ω x)]
        simp
    _ = ∫ ξ, ∫ ω, F ω ξ ∂law ∂μ := integral_integral_swap hi
    _ = _ := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun ξ => crossAt_mean hs ht ξ)

theorem measurable_permutationResolvent (n : ℕ) : Measurable (permutationResolvent (n := n)) := by
  let f := fun ξ : Fin n → ℝ => ∏ j, (2:ℝ)/(2+(cumulativeFrequency ξ j)^2)
  have hf : Continuous f := continuous_finsetProd _ fun j _ => continuous_const.div
    (continuous_const.add (((continuous_apply j).comp (cumulativeFrequency (n := n)).continuous_of_finiteDimensional).pow 2))
    (fun _ => by positivity)
  exact Finset.measurable_sum _ fun σ _ =>
    hf.measurable.comp (Measurable.of_eval fun j => measurable_pi_apply (σ j))

theorem integrable_permutation_square (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    Integrable (fun ξ : Fin n → ℝ => permutationResolvent ξ ^ 2) (Measure.pi fun _ => ν) := by
  let f := fun ξ : Fin n → ℝ => ∏ j, (2:ℝ)/(2+(cumulativeFrequency ξ j)^2)
  have hm := measurable_permutationResolvent n
  refine (integrable_const ((n.factorial:ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun ξ => ?_)
  have h (σ : Equiv.Perm (Fin n)) : f (ξ ∘ σ) ≤ 1 := Finset.prod_le_one₀
    (fun _ _ => by positivity) (fun j _ => (div_le_one (by positivity)).2 (by linarith [sq_nonneg (cumulativeFrequency (ξ ∘ σ) j)]))
  have hB : permutationResolvent ξ ≤ n.factorial := by
    simpa [permutationResolvent, f, Fintype.card_perm] using Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) hB 2

/-- The deterministic-time annular moment is at most exp(s+t) times the stopped
annular moment. This also works for all positive odd signed orders. -/
theorem cutoff_sub_moment_le_stopped {H R S s t : ℝ} (hH : H < 1/2) (hR : 0 ≤ R)
    (hRS : R ≤ S) (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    (∫ ω, (cutoff H S s t ω - cutoff H R s t ω)^n ∂law) ≤
      Real.exp (s+t) * ∫ ω, (killedCutoff H S ω - killedCutoff H R ω)^n ∂law := by
  let B := Ioc (-S) S \ Ioc (-R) R
  let ν := (spectralMeasure H).restrict B
  have : IsFiniteMeasure ν := finite_spectral_restriction hH (R := S)
    (measurableSet_Ioc.diff measurableSet_Ioc) (sdiff_subset.trans Ioc_subset_Icc_self)
  have := finite_spectral_restriction hH (R := S) measurableSet_Ioc Ioc_subset_Icc_self
  have he (ω) : ((cutoff H S s t ω - cutoff H R s t ω : ℝ) : ℂ) = ∫ x, crossAt s t ω x ∂ν := by
    change _ = ∫ x in B, crossAt s t ω x ∂spectralMeasure H
    rw [Complex.ofReal_sub,cutoff_eq_band_at hH (hR.trans hRS),cutoff_eq_band_at hH hR]
    unfold B
    rw [setIntegral_sdiff measurableSet_Ioc _ (Ioc_subset_Ioc (neg_le_neg hRS) hRS)]
    · rfl
    apply (integrable_const (s*t)).mono' (((measurable_crossAt s t).comp
      (f := fun x : ℝ => (ω,x)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact .of_forall fun x => norm_crossAt hs ht ω x
  have hF : (∫ ω, (cutoff H S s t ω - cutoff H R s t ω)^n ∂law) =
      ∫ ξ : Fin n → ℝ, singleMoment 0 s ξ * singleMoment 1 t ξ ∂Measure.pi (fun _ => ν) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_pow, he]
    exact crossAt_moment ν hs ht n
  rw [hF,killedCutoff_sub_moment hH hR hRS, ← integral_const_mul]
  have h (i : Fin 2) {u : ℝ} (hu : 0 ≤ u) (ξ : Fin n → ℝ) :
      0 ≤ singleMoment i u ξ ∧ singleMoment i u ξ ≤ Real.exp u * permutationResolvent ξ := by
    obtain ⟨a,ha,heq⟩ := fixed_multiplier_positive i ξ hu
    exact ⟨by simpa only [singleMoment,heq,Complex.ofReal_re] using ha, fixed_multiplier_le_stopped i ξ hu⟩
  apply integral_mono_of_nonneg (.of_forall fun ξ => mul_nonneg (h 0 hs ξ).1 (h 1 ht ξ).1)
    ((integrable_permutation_square ν n).const_mul _)
  exact .of_forall fun ξ => (mul_le_mul (h 0 hs ξ).2 (h 1 ht ξ).2 (h 1 ht ξ).1
    ((h 0 hs ξ).1.trans (h 0 hs ξ).2)).trans_eq (by dsimp; rw [Real.exp_add]; ring)

/-- The deterministic-time second moment decays locally uniformly in the two times. -/
theorem cutoff_sub_second_bound {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s t R S : ℝ}, 0 ≤ s → 0 ≤ t → 1 ≤ R → R ≤ S →
      (∫ ω, |cutoff H S s t ω - cutoff H R s t ω|^2 ∂law) ≤
        Real.exp (s+t) * C * R^(-(4*H+1)) := by
  obtain ⟨C,hC,h⟩ := BrownianTail.killedCutoff_even_tail_bound hlo hhi
  refine ⟨C^2*(Nat.factorial 2:ℝ)^2, by positivity, ?_⟩
  intro s t R S hs ht hR hRS
  have hb := h 2 (by decide) R S hR hRS
  simp only [sq_abs] at hb ⊢
  have hx := cutoff_sub_moment_le_stopped hhi (by linarith) hRS hs ht 2
  exact hx.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by
    rw [show -(2*H+1/2)*((2:ℕ):ℝ) = -(4*H+1) by push_cast; ring]; ring))

end WXZ.BrownianModel
