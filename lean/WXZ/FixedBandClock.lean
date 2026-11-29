import WXZ.SmoothVariational
import WXZ.StoppedSelfEnergy

/-! The unit exponential clock on one Brownian path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

private theorem rawPathLaw (i : Fin 2) : HasLaw (fun ω : Sample => ω (.inl i)) gaussianLimit law :=
  ⟨(measurable_pi_apply _).aemeasurable,(measurePreserving_eval marginal (.inl i)).map_eq⟩

private theorem pathClockLaw (i : Fin 2) : HasLaw (pathClock i) (gaussianLimit.prod (expMeasure 1)) law := by
  apply (indepFun_iff_hasLaw_prodMk_prod (rawPathLaw i) (clock_law i)).1
  have h : iIndepFun (fun j (ω : Sample) => ω j) law :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  exact h.indepFun (show (.inl i : Index) ≠ .inr i by simp)

theorem stopped_path_observable_mass (i : Fin 2) {F : PathClock → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ ω, F (pathClock i ω) ∂law) = ∫⁻ t in Ici (0:ℝ),
      ENNReal.ofReal (Real.exp (-t)) * ∫⁻ ω, F (ω (.inl i),t) ∂law := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmD : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hμ : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have ht : Measurable (fun t : ℝ => ∫⁻ z, F (z,t) ∂gaussianLimit) := hm.lintegral_prod_left'
  rw [(pathClockLaw i).lintegral_comp hm.aemeasurable, lintegral_prod_symm _ hm.aemeasurable,
    hμ,lintegral_withDensity_eq_lintegral_mul volume hmD ht,
    ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  have hf : Measurable (fun z : ℝ≥0 → ℝ => F (z,t)) := hm.comp (measurable_id.prodMk measurable_const)
  by_cases ht : 0 ≤ t
  · simp only [Pi.mul_apply,indicator_of_mem (show t ∈ Ici 0 from ht),exponentialPDF_of_nonneg ht,one_mul]
    rw [(rawPathLaw i).lintegral_comp hf.aemeasurable]
    rfl
  · simp [indicator_of_notMem (show t ∉ Ici 0 from ht),exponentialPDF_of_neg (lt_of_not_ge ht)]

/-- Integration over a unit exponential clock turns any strictly subunit
eventual exponential rate for the fixed-time moment into finite stopped mass. -/
theorem stopped_self_integrable_of_fixed_rate {H R a r : ℝ} (hH : H < cap) (hR : 0 < R) (ha : 0 ≤ a)
    (hr : r < 1) (i : Fin 2)
    (hlarge : ∀ᶠ t : ℝ in atTop, (∫ ω, Real.exp (a*Real.sqrt (selfCutoff H R t i ω)) ∂law) ≤ Real.exp (r*t)) :
    Integrable (fun ω => Real.exp (a*Real.sqrt (selfCutoff H R (clock i ω) i ω))) law := by
  let F := singleStoppedExp H R a
  let g := fun t : ℝ => ∫ ω, F (ω (.inl i),t) ∂law
  have hpos (x) : 0 ≤ F x := (Real.exp_pos _).le
  let K := Real.sqrt (Occupation.bandMass H R)
  have hpoint {t : ℝ} (ht : 0 ≤ t) (ω : Sample) : F (ω (.inl i),t) ≤ Real.exp (a*K*t) := by
    have h := (Complex.abs_re_le_norm _).trans (Occupation.interaction_norm_le_mass hH hR ht ht (realPath i ω) (realPath i ω))
    have hself : selfCutoff H R t i ω ≤ Occupation.bandMass H R*t*t :=
      (le_abs_self _).trans h
    apply Real.exp_le_exp.2
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    apply Real.sqrt_le_iff.2
    constructor
    · exact mul_nonneg (Real.sqrt_nonneg _) ht
    · rw [mul_pow,show K^2 = Occupation.bandMass H R from Real.sq_sqrt (show 0 ≤ Occupation.bandMass H R from ENNReal.toReal_nonneg)]
      exact hself.trans_eq (by ring)
  have hi {t : ℝ} (ht : 0 ≤ t) : Integrable (fun ω : Sample => F (ω (.inl i),t)) law :=
    (integrable_const _).mono_nonneg ((measurable_singleStoppedExp H R a).comp ((measurable_pi_apply _).prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun _ => hpos _) (.of_forall (hpoint ht))
  have hreal {t : ℝ} (ht : 0 ≤ t) : ∫⁻ ω : Sample, ENNReal.ofReal (F (ω (.inl i),t)) ∂law = ENNReal.ofReal (g t) :=
    (ofReal_integral_eq_lintegral_ofReal (hi ht) (.of_forall fun _ => hpos _)).symm
  obtain ⟨T,hT⟩ := eventually_atTop.1 hlarge
  let S := max 0 T
  let c := max 0 r
  have hc : c < 1 := max_lt (by norm_num) hr
  let A := Real.exp (a*K*S)
  have hA : 1 ≤ A := Real.one_le_exp (mul_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (le_max_left 0 T))
  have hg {t : ℝ} (ht : 0 ≤ t) : g t ≤ A * Real.exp (c*t) := by
    rcases le_or_gt T t with h|h
    · apply (hT t h).trans
      exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right 0 r) ht)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hA)
    · have hlocal := integral_mono (hi ht) (integrable_const (Real.exp (a*K*t))) (hpoint ht)
      simp only [integral_const,probReal_univ,one_smul] at hlocal
      exact hlocal.trans ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h.le.trans (le_max_right 0 T))
        (mul_nonneg ha (Real.sqrt_nonneg _)))).trans (le_mul_of_one_le_right (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (le_max_left 0 r) ht))))
  let Y := fun ω => F (pathClock i ω)
  have hmY : Measurable Y := (measurable_singleStoppedExp H R a).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  change Integrable Y law
  refine ⟨hmY.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => hpos _)).2 ?_⟩
  rw [show (∫⁻ ω, ENNReal.ofReal (Y ω) ∂law) = _ from stopped_path_observable_mass i (measurable_singleStoppedExp H R a).ennreal_ofReal]
  have hen : IntegrableOn (fun t : ℝ => A * Real.exp ((c-1)*t)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi ((integrableOn_exp_mul_Ioi (by linarith : c-1 < 0) 0).const_mul A)
  refine lt_of_le_of_lt (setLIntegral_mono' (μ := volume) (g := fun t : ℝ => ENNReal.ofReal (A*Real.exp ((c-1)*t))) measurableSet_Ici (fun t ht => ?_)) ?_
  · rw [hreal ht]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hg ht)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply congrArg ENNReal.ofReal
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  · exact (hasFiniteIntegral_iff_ofReal (.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).1 hen.hasFiniteIntegral

/-- The manuscript's coefficient in (band_lap) is strictly below one at
every strictly subcritical one-path parameter. -/
theorem band_rate_lt_one {H G a : ℝ} (hH : -1 < H) (hG : 0 < G) (ha : 0 < a)
    (hcrit : a < (2/G)^((1+H)/2)/2) :
    (2:ℝ)^((1-H)/(1+H)) * a^(2/(1+H)) * G < 1 := by
  let p := 2/(1+H)
  have hh : 0 < 1+H := by linarith
  have hp : 0 < p := div_pos two_pos hh
  have h := Real.rpow_lt_rpow (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.le)
    (by linarith : 2*a < (2/G)^((1+H)/2)) hp
  rw [← Real.rpow_mul (by positivity),show (1+H)/2*p=1 by dsimp [p]; field_simp,
    Real.rpow_one,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha.le] at h
  rw [show (1-H)/(1+H)=p-1 by dsimp [p]; field_simp; ring,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  change 2^p/2 * a^p * G < 1
  linarith [(lt_div_iff₀ hG).mp h]

/-- The quantitative deterministic-time upper rate in (band_lap), in its
eventual form, implies (band_kill) with the manuscript's sharp threshold. -/
theorem stopped_self_integrable_of_band_laplace {H R a : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hR : 0 < R) (ha : 0 < a) (i : Fin 2)
    (hcrit : a < (2/variationalSupremum H 1)^((1+H)/2)/2)
    (hLap : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      Real.log (∫ ω, Real.exp (a*Real.sqrt (selfCutoff H R t i ω)) ∂law) / t ≤
        (2:ℝ)^((1-H)/(1+H))*a^(2/(1+H))*variationalSupremum H 1 + ε) :
    Integrable (fun ω => Real.exp (a*Real.sqrt (selfCutoff H R (clock i ω) i ω))) law := by
  let rate := (2:ℝ)^((1-H)/(1+H))*a^(2/(1+H))*variationalSupremum H 1
  have hrate : rate < 1 := band_rate_lt_one (by linarith) (variationalConstant_positive_scaling_lt_one hlo (hhi.trans_le Fact.out)).1 ha hcrit
  obtain ⟨r,h₁,h₂⟩ := exists_between hrate
  apply stopped_self_integrable_of_fixed_rate hhi hR ha.le h₂
  filter_upwards [hLap (r-rate) (sub_pos.2 h₁),eventually_gt_atTop (0:ℝ)] with t h ht
  let M := ∫ ω, Real.exp (a*Real.sqrt (selfCutoff H R t i ω)) ∂law
  change Real.log M / t ≤ rate + (r-rate) at h
  change M ≤ Real.exp (r*t)
  by_cases hM : 0 < M
  · apply (Real.log_le_iff_le_exp hM).mp
    rw [add_sub_cancel] at h
    exact (div_le_iff₀ ht).mp h
  · exact (le_of_not_gt hM).trans (Real.exp_pos _).le

/-- The remaining analytic input for Theorem 1.2 is the fixed-time, single-path
Laplace upper bound (band_lap). The hypothesis spells out the eventual upper
estimate so the integrals appearing in its conclusion use the actual path law. -/
theorem momentTheoremFor_of_fixed_band_laplace {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hLap : ∀ (_ : -(1/4:ℝ) < H) (_ : H < 1/2) {R a : ℝ}, 0 < R → 0 < a →
      ∀ (i : Fin 2) {ε : ℝ}, 0 < ε → ∀ᶠ t : ℝ in atTop,
        Real.log (∫ ω, Real.exp (a*Real.sqrt (selfCutoff H R t i ω)) ∂law) / t ≤
          (2:ℝ)^((1-H)/(1+H))*a^(2/(1+H))*variationalSupremum H 1 + ε) :
    MomentTheoremFor W := by
  apply momentTheoremFor_of_stopped_self_energy W
  intro hlo hhi R hR a ha hcrit i
  exact stopped_self_integrable_of_band_laplace hlo hhi (by linarith) ha i hcrit
    (fun _ hε => hLap hlo hhi (by linarith) ha i hε)

end WXZ.BrownianModel
