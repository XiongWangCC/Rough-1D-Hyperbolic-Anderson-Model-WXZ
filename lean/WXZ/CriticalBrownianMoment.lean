import WXZ.ExactSolutionMoments

/-! Remark 1.7. A finite exponential moment controls the physical kernel at
a rate depending on its parameter. Unit-norm Schwartz potentials test this
rate against the variational constant on the given Brownian model. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WXZ

private theorem le_of_cosh_bound {u v C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → Real.cosh (t*u) ≤ C*Real.exp (t*v)) : u ≤ v := by
  by_contra! huv
  let t := (2*C+1)/(u-v)
  have ht : 0 < t := div_pos (by linarith) (sub_pos.mpr huv)
  have he := h t ht
  rw [Real.cosh_eq] at he
  have heq : t*u-t*v = 2*C+1 := by rw [← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
  have hx : Real.exp (2*C+1) ≤ 2*C := by
    rw [← heq,Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-(t*u))]
  linarith [Real.add_one_le_exp (2*C+1)]

/-- The deterministic physical wave tested against a unit dual potential.
Dilation supplies the time power and the diagonal tensor has norm one. -/
private theorem unit_potential_term_bound {H B C t : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) (hB : 0 < B) (hC : 0 < C) (ht : 0 < t)
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v)
    (hunit : ‖v‖^2 = 1) (n : ℕ) (x : ℝ)
    (hcoef : ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤
      C/(n.factorial:ℝ)^(2*H+2) * (B^(2*H+2))^n) :
    ‖potentialPicardTerm V n t x‖ ≤ Real.sqrt C * ((B*t)^n/(n.factorial:ℝ))^(1+H) := by
  have hdiag := spectralDiagonalTensor_inner hhi n (dualSpectralToNoise H v) (dualSpectralToNoise H v)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map,hunit,one_pow] at hdiag
  have hd : ‖spectralDiagonalTensor n (dualSpectralToNoise H v)‖ = 1 := by
    nlinarith [norm_nonneg (spectralDiagonalTensor n (dualSpectralToNoise H v))]
  rw [← hv.inner_diagonal_eq_potentialPicardTerm hlo hhi ht.le n x]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hd,one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  have hdil := physicalSymmetricEnergy_dilate hhi ht n 1 x
  rw [mul_one,physicalSymmetricEnergy_independent_of_space H n 1 x 0] at hdil
  rw [physicalSymmetricTensor_norm_sq, hdil, ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),
    ← physicalSymmetricTensor_norm_sq hlo hhi zero_le_one]
  apply (mul_le_mul_of_nonneg_left hcoef (Real.rpow_nonneg ht.le _)).trans_eq
  have hf : 0 < (n.factorial:ℝ) := by positivity
  rw [mul_pow,Real.sq_sqrt hC.le,← Real.rpow_mul_natCast (div_nonneg (pow_nonneg (mul_pos hB ht).le _) hf.le),
    show (1+H)*(2:ℕ) = 2*H+2 by push_cast; ring, Real.div_rpow (pow_nonneg (mul_pos hB ht).le _) hf.le,
    ← Real.rpow_pow_comm (mul_pos hB ht).le,Real.mul_rpow hB.le ht.le,mul_pow,Real.rpow_mul_natCast ht.le]
  ring

/-- Positive spectral values of unit potentials are at most the squared
growth rate implied by a factorial envelope. The least upper bound of these
spectral values is the manuscript's variational constant. -/
private theorem potential_rate_of_kernel_bound {H B C η : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) (hB : 0 < B) (hC : 0 < C) (hη : 0 < η)
    (hcoef : ∀ n : ℕ, ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤
      C/(n.factorial:ℝ)^(2*H+2) * (B^(2*H+2))^n) :
    variationalSupremum H 1 ≤ ((1+H+η)*B)^2 := by
  have ha : 0 < 1+H := by linarith
  have hsup := potentialSphereValues_isLUB hlo hhi (κ := 1) zero_lt_one
  rw [Real.one_rpow,one_mul] at hsup
  apply hsup.2
  rintro _ ⟨V,v,hv,hunit,rfl⟩
  by_cases hΛ : 0 < potentialSpectralValue V
  · obtain ⟨D,hD,hseries⟩ := factorial_power_series_exp_slack ha hη
    have hs : Real.sqrt (potentialSpectralValue V) ≤ (1+H+η)*B := by
      apply le_of_cosh_bound (C := Real.sqrt C*D) (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hD))
      intro t ht
      apply (potentialWaveGrowth V hΛ t ht.le).trans
      apply ciSup_le
      intro x
      have hbt := (mul_pos hB ht).le
      have hsum := ((factorial_power_series_bound ha (by norm_num : (1:ℝ)<2) hbt).1).mul_left (Real.sqrt C)
      have hterm := fun n => unit_potential_term_bound hlo hhi hB hC ht hv hunit n x (hcoef n)
      have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsum
      calc
        ‖potentialPicard V t x‖ ≤ ∑' n, ‖potentialPicardTerm V n t x‖ := norm_tsum_le_tsum_norm hn
        _ ≤ ∑' n : ℕ, Real.sqrt C * ((B*t)^n/(n.factorial:ℝ))^(1+H) := hn.tsum_le_tsum hterm hsum
        _ ≤ Real.sqrt C*(D*Real.exp ((1+H+η)*(B*t))) := by
          rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hseries _ hbt) (Real.sqrt_nonneg _)
        _ = _ := by rw [show (1+H+η)*(B*t) = t*((1+H+η)*B) by ring, mul_assoc]
    nlinarith [Real.sq_sqrt hΛ.le, mul_nonneg (sub_nonneg.mpr hs)
      (add_nonneg (mul_pos (add_pos ha hη) hB).le (Real.sqrt_nonneg (potentialSpectralValue V)))]
  · exact (le_of_not_gt hΛ).trans (sq_nonneg _)

namespace BrownianModel

private theorem stopped_kernel_envelope {H lam r : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    (hlam : 0 < lam) (he : Integrable (fun ω => Real.exp (lam*Real.sqrt |stoppedInteraction hlo hhi ω|)) law)
    (hr : 4/lam^2 * ((2:ℝ)^(H-1)/(1+H)^(2+2*H)) < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤
      C/(n.factorial:ℝ)^(2*H+2)*r^n := by
  have hY := (Lp.stronglyMeasurable (stoppedInteraction hlo hhi)).measurable
  obtain ⟨A,hA,hcmp⟩ := physicalSymmetricTensor_brownian_comparison hlo hhi
  apply coefficient_envelope_of_brownian_comparison hY hlam _ _ hA hcmp hr
  · intro l _ hl
    exact he.mono_nonneg ((((continuous_abs.measurable.comp hY).sqrt).const_mul _).exp.aestronglyMeasurable)
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall fun ω =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl.le (Real.sqrt_nonneg _)))
  · exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by linarith) _)

/-- The first limsup in Remark 1.7, for absolute moments, directly from
integrability at the selected parameter. -/
theorem stopped_absolute_moment_root_limsup {H lam : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    (hlam : 0 < lam) (he : Integrable (fun ω => Real.exp (lam*Real.sqrt |stoppedInteraction hlo hhi ω|)) law) :
    limsup (fun n : ℕ => ((((∫ ω, |stoppedInteraction hlo hhi ω|^n ∂law)/(n.factorial:ℝ)^2)
        ^(1/(n:ℝ)) : ℝ) : EReal)) atTop ≤ ((4/lam^2 : ℝ) : EReal) := by
  let Y := stoppedInteraction hlo hhi
  let B := 4/lam^2
  let A := max 1 (∫ ω, Real.exp (lam*Real.sqrt |Y ω|) ∂law)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := div_pos (by norm_num) (sq_pos_of_pos hlam)
  have hlim : Tendsto (fun n : ℕ => A^(1/(n:ℝ))*B) atTop (𝓝 B) := by
    have h : Tendsto (fun n : ℕ => A^(1/(n:ℝ))) atTop (𝓝 1) := by
      simp_rw [one_div]
      exact ((continuous_iff_continuousAt.mpr fun _ => Real.continuousAt_const_rpow hA.ne').tendsto'
        0 1 (Real.rpow_zero A)).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [one_mul] using h.mul_const B
  apply le_trans (b := limsup (fun n : ℕ => ((A^(1/(n:ℝ))*B:ℝ):EReal)) atTop)
  · refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hf : 0 < (n.factorial:ℝ)^2 := by positivity
    have hb := (absoluteMoment_bound_of_sqrt_exp (Lp.stronglyMeasurable Y).measurable hlam he n).2
    have hnB : (∫ ω, |Y ω|^n ∂law)/(n.factorial:ℝ)^2 ≤ A*B^n := by
      apply (div_le_iff₀ hf).mpr
      exact hb.trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (pow_nonneg hB.le _) hf.le)).trans_eq (by ring))
    apply EReal.coe_le_coe_iff.mpr
    refine (Real.rpow_le_rpow (div_nonneg (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _) hf.le)
      hnB (one_div_pos.mpr hn').le).trans_eq ?_
    rw [Real.mul_rpow hA.le (pow_nonneg hB.le _),← Real.rpow_natCast_mul hB.le,
      mul_one_div_cancel hn'.ne',Real.rpow_one]
  · exact (EReal.tendsto_coe.mpr hlim).limsup_eq.le

/-- Retaining any integrable positive parameter in the chaos sum gives the
paper's improved rate, uniformly for the solution on each prescribed noise. -/
theorem solution_moment_upper_of_stopped_exponential {H lam : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) (hlam : 0 < lam)
    (he : Integrable (fun ω => Real.exp (lam*Real.sqrt |stoppedInteraction hlo hhi ω|)) law)
    {ε : ℝ} (hε : 0 < ε) :
    let critical := (2/variationalSupremum H 1)^((1+H)/2)
    let rate := leadingConstant H (variationalSupremum H 1)*(critical/lam)^(2/(1+2*H))
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P) {δ : GaussianDivergence W} {f : SquareIntegrableField P},
      IsSkorokhodSolutionOn ⊤ W δ f → ∀ {p : ℝ}, 2 ≤ p → ∀ t : ℝ≥0, ∀ x : ℝ,
      lpNorm (f.sample t x) (ENNReal.ofReal p) P ≤ C * Real.exp ((rate+ε)*MomentLimits.scale H (p,t)) := by
  let G := variationalSupremum H 1
  let critical := (2/G)^((1+H)/2)
  let d := 1+2*H
  let K := leadingConstant H G
  let rate := K*(critical/lam)^(2/d)
  let D := (2:ℝ)^(H-1)/(1+H)^(2+2*H)
  have hG : 0 < G := (variationalConstant_positive_scaling hlo hhi).1
  have hstar : 0 < critical := Real.rpow_pos_of_pos (div_pos (by norm_num) hG) _
  have hd : 0 < d := by dsimp [d]; linarith
  have hK : 0 < K := mul_pos (div_pos hd (by norm_num))
    (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr hG) (by linarith)) _)
  have hrate : 0 < rate := mul_pos hK (Real.rpow_pos_of_pos (div_pos hstar hlam) _)
  have hnorm : (2*K/d)^d = 4/critical^2*D :=
    (VariationalConstant.sharpCoefficient_base hlo hG).trans (brownian_rate_identity (by linarith) hG).symm
  have heq : (2*rate/d)^d = 4/lam^2*D := by
    rw [show 2*rate/d = (2*K/d)*(critical/lam)^(2/d) by dsimp [rate]; ring,
      Real.mul_rpow (div_nonneg (by positivity) hd.le) (Real.rpow_nonneg (div_pos hstar hlam).le _),
      ← Real.rpow_mul (div_pos hstar hlam).le,div_mul_cancel₀ _ hd.ne',Real.rpow_two,div_pow,hnorm]
    field_simp [hstar.ne',hlam.ne']
  obtain ⟨C,hC,hupper⟩ := physicalMoment_upper_of_coefficient_rate hlo hhi hrate (by
    intro δ hδ
    have hb : 0 < 2*rate/d := div_pos (mul_pos (by norm_num) hrate) hd
    have hr := Real.rpow_lt_rpow hb.le (lt_add_of_pos_right _ hδ) hd
    rw [heq] at hr
    obtain ⟨A,hA,hn⟩ := stopped_kernel_envelope hlo hhi hlam he hr
    refine ⟨A,hA,fun n => ?_⟩
    change _ ≤ A / _ * (2*rate/d+δ)^(d*(n:ℝ))
    rw [Real.rpow_mul_natCast (add_pos hb hδ).le]
    exact hn n) hε
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ W δ f hf p hp t x
  simpa only [← toReal_eLpNorm, eLpNorm_congr_ae (hf.sample_ae_physical W hlo hhi t x ENNReal.coe_lt_top)]
    using hupper W hp t x

/-- The fixed p=2, x=0 logarithmic limsup displayed in the remark. -/
theorem solution_order_two_limsup_of_stopped_exponential {H lam : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) (hlam : 0 < lam)
    (he : Integrable (fun ω => Real.exp (lam*Real.sqrt |stoppedInteraction hlo hhi ω|)) law)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : SpatialGaussianField H P) {δ : GaussianDivergence W} {f : SquareIntegrableField P}
    (hf : IsSkorokhodSolutionOn ⊤ W δ f) :
    limsup (fun t : ℝ => ((f.logMoment 0 2 t/MomentLimits.scale H (2,t) : ℝ) : EReal)) atTop ≤
      ((leadingConstant H (variationalSupremum H 1)*
        (((2/variationalSupremum H 1)^((1+H)/2))/lam)^(2/(1+2*H)) : ℝ) : EReal) := by
  let K := leadingConstant H (variationalSupremum H 1)*
    (((2/variationalSupremum H 1)^((1+H)/2))/lam)^(2/(1+2*H))
  have grow : Tendsto (fun t : ℝ => MomentLimits.scale H (2,t)) atTop atTop := by
    simpa only [MomentLimits.scale,show (2:ℝ)-1 = 1 by norm_num,Real.one_rpow,one_mul] using tendsto_rpow_atTop (show 0 < (2*H+2)/(2*H+1)
      from div_pos (by linarith) (by linarith))
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real h
  have hKb : K < b := EReal.coe_lt_coe_iff.mp hb
  let ε := (b-K)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hKb)
  have hgap : 0 < b-(K+ε) := by dsimp [ε]; linarith
  obtain ⟨C,hC,hupper⟩ := solution_moment_upper_of_stopped_exponential hlo hhi hlam he hε
  apply hb'.not_ge (limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ),grow.eventually_gt_atTop 0,
    grow.eventually_gt_atTop (Real.log C/(b-(K+ε)))] with t ht hs hlarge
  let s : ℝ≥0 := ⟨t,ht⟩
  have hpos := lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num : (0:ℝ)<2))
    (hf.sharpMoment_lower W hlo hhi (by norm_num : (2:ℝ) ≤ 2) s 0 ENNReal.coe_lt_top)
  have hl := Real.log_le_log hpos (hupper W hf (by norm_num : (2:ℝ) ≤ 2) s 0)
  rw [Real.log_mul (zero_lt_one.trans_le hC).ne' (Real.exp_ne_zero _),Real.log_exp] at hl
  change f.logMoment 0 2 t ≤ Real.log C+(K+ε)*MomentLimits.scale H (2,t) at hl
  apply EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hs).mpr ?_)
  have hg := (div_lt_iff₀ hgap).mp hlarge
  linarith only [hl,hg]

/-- The variable-parameter upper rate is strictly smaller at every
strictly supercritical parameter. -/
theorem supercritical_solution_rate_lt {H lam : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    (hcrit : (2/variationalSupremum H 1)^((1+H)/2) < lam) :
    leadingConstant H (variationalSupremum H 1)*
        (((2/variationalSupremum H 1)^((1+H)/2))/lam)^(2/(1+2*H)) <
      leadingConstant H (variationalSupremum H 1) := by
  have hG := (variationalConstant_positive_scaling hlo hhi).1
  have hstar := Real.rpow_pos_of_pos (div_pos (by norm_num : (0:ℝ)<2) hG) ((1+H)/2)
  have hd : 0 < 1+2*H := by linarith
  have hK : 0 < leadingConstant H (variationalSupremum H 1) := mul_pos (div_pos hd (by norm_num))
    (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr hG) (by linarith)) _)
  exact mul_lt_of_lt_one_right hK (Real.rpow_lt_one (div_pos hstar (hstar.trans hcrit)).le
    ((div_lt_one (hstar.trans hcrit)).mpr hcrit) (div_pos (by norm_num) hd))

/-- On the paper's Brownian law every strictly supercritical parameter
gives a nonintegrable exponential, with no auxiliary Gaussian noise input. -/
theorem stopped_supercritical_not_integrable {H lam : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    (hcrit : (2/variationalSupremum H 1)^((1+H)/2) < lam) :
    ¬ Integrable (fun ω => Real.exp (lam*Real.sqrt |stoppedInteraction hlo hhi ω|)) law := by
  intro he
  let G := variationalSupremum H 1
  let a := 1+H
  let critical := (2/G)^(a/2)
  let D := (2:ℝ)^(H-1)/a^(2+2*H)
  have hG : 0 < G := (variationalConstant_positive_scaling hlo hhi).1
  have ha : 0 < a := by dsimp [a]; linarith
  have hstar : 0 < critical := Real.rpow_pos_of_pos (div_pos (by norm_num) hG) _
  have hlam := hstar.trans hcrit
  have hD : 0 < D := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos ha _)
  let R := Real.sqrt G/a
  have hR : 0 < R := div_pos (Real.sqrt_pos.mpr hG) ha
  have hbase : 4/critical^2*D = R^(2*H+2) := by
    rw [show 4/critical^2*D = G^(1+H)/(1+H)^(2+2*H) from brownian_rate_identity (by linarith) hG]
    dsimp only [R,a]
    rw [Real.div_rpow (Real.sqrt_nonneg _) ha.le,Real.sqrt_eq_rpow,← Real.rpow_mul hG.le,
      show (1/2:ℝ)*(2*H+2) = 1+H by ring, add_comm (2*H) 2]
  have hlower : 4/lam^2*D < R^(2*H+2) := by
    rw [← hbase]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hstar)
      (sq_lt_sq₀ hstar.le hlam.le |>.mpr hcrit)) hD
  obtain ⟨r,hr,hr'⟩ := exists_between hlower
  have hrpos : 0 < r := (mul_pos (div_pos (by norm_num) (sq_pos_of_pos hlam)) hD).trans hr
  let B := r^(1/(2*H+2))
  have hbexp : 0 < 2*H+2 := by linarith
  have hB : 0 < B := Real.rpow_pos_of_pos hrpos _
  have hpow : B^(2*H+2) = r := by
    dsimp only [B]; rw [← Real.rpow_mul hrpos.le,one_div_mul_cancel hbexp.ne',Real.rpow_one]
  have hBR : B < R := by
    by_contra! hle
    exact hr'.not_ge (hpow ▸ Real.rpow_le_rpow hR.le hle hbexp.le)
  have hlt : a*B < Real.sqrt G := by
    rw [mul_comm]; exact (lt_div_iff₀ ha).mp hBR
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  let η := b/B-a
  have hη : 0 < η := sub_pos.mpr ((lt_div_iff₀ hB).mpr hb)
  have heq : (a+η)*B = b := by dsimp [η]; rw [add_sub_cancel,div_mul_cancel₀ _ hB.ne']
  obtain ⟨C,hC,hbound⟩ := stopped_kernel_envelope hlo hhi hlam he hr
  rw [← hpow] at hbound
  have hp := potential_rate_of_kernel_bound hlo hhi hB hC hη hbound
  change G ≤ ((a+η)*B)^2 at hp
  rw [heq] at hp
  exact (not_lt_of_ge hp) ((sq_lt_sq₀ ((mul_pos ha hB).trans hb).le (Real.sqrt_nonneg _)).mpr hb'
    |>.trans_eq (Real.sq_sqrt hG.le))

/-- Remark 1.7, stated as a supremum over the actual positive integrable
parameters. Membership at the threshold is left open. -/
theorem stopped_exponential_critical_supremum {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    sSup {lam : ℝ | 0 < lam ∧
      Integrable (fun ω => Real.exp (lam*Real.sqrt |stoppedInteraction hlo hhi ω|)) law} =
      (2/variationalSupremum H 1)^((1+H)/2) := by
  let crit := (2/variationalSupremum H 1)^((1+H)/2)
  have hcrit : 0 < crit := Real.rpow_pos_of_pos (div_pos (by norm_num)
    (variationalConstant_positive_scaling hlo hhi).1) _
  apply IsLUB.csSup_eq
  · constructor
    · intro lam hm
      exact le_of_not_gt fun h => stopped_supercritical_not_integrable hlo hhi h hm.2
    · intro b hb
      by_contra! h
      obtain ⟨s,hs,hsc⟩ := exists_between (max_lt h hcrit)
      exact ((le_max_left _ _).trans_lt hs).not_ge
        (hb ⟨(le_max_right _ _).trans_lt hs,stopped_subcritical_integrability hlo hhi s
          ((le_max_right _ _).trans_lt hs) hsc⟩)
  · exact ⟨crit/2,half_pos hcrit,stopped_subcritical_integrability hlo hhi _ (half_pos hcrit) (half_lt_self hcrit)⟩

end BrownianModel
end WXZ
