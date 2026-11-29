import WXZ.PhysicalPotentialPairing
import WXZ.PotentialTranslation
import WXZ.SchwartzPotentialDilation
import WXZ.PotentialOptimization
import WXZ.PotentialClassical
import WXZ.PotentialEigenfunction
import WXZ.GlobalMomentBounds
import WXZ.MomentLimits

/-! Lower moment estimates from the translated potential wave and the common variational constant. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}
variable (W : SpatialGaussianField H P) (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

/-- Hölder's inequality with the exact Gaussian cost for a Wick test at conjugate exponent. -/
theorem norm_integral_mul_wickExponential_le {p : ℝ} (hp : 2 ≤ p) {f : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) (h : spectralSpace H) :
    ‖∫ ω, f ω * wickExponential W h ω ∂P‖ ≤
      lpNorm f (ENNReal.ofReal p) P * Real.exp (‖h‖^2 / (2*(p-1))) := by
  let q := Real.conjExponent p
  have hc : p.HolderConjugate q := .conjExponent (by linarith)
  have hq : 0 < q := hc.right_pos
  have hq₂ : q ≤ 2 := by
    rw [hc.conjugate_eq, div_le_iff₀ hc.sub_one_pos]
    linarith
  have hz : MemLp (wickExponential W h) (ENNReal.ofReal q) P :=
    (wickExponential_memLp_two W h).mono_exponent (by
      simpa using ENNReal.ofReal_le_ofReal hq₂)
  have hfreq : (∫ ω, ‖f ω‖^p ∂P)^(1/p) = lpNorm f (ENNReal.ofReal p) P := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by exact ENNReal.ofReal_ne_zero_iff.mpr hc.left_pos)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hc.left_pos.le, one_div]
  have hwick : (∫ ω, ‖wickExponential W h ω‖^q ∂P)^(1/q) =
      Real.exp (‖h‖^2/(2*(p-1))) := by
    let q' : ℝ≥0 := ⟨q,hq.le⟩
    have hq' : 0 < q' := hq
    have he := wickExponential_lpNorm W h hq'
    rw [lpNorm_nnreal_eq_integral_norm_rpow hq'.ne' hz.aestronglyMeasurable] at he
    rw [one_div]
    refine he.trans (congrArg Real.exp ?_)
    change (q-1)*‖h‖^2/2 = _
    rw [hc.conjugate_eq]
    field_simp [hc.sub_one_ne_zero]
    ring
  calc
    _ ≤ ∫ ω, ‖f ω * wickExponential W h ω‖ ∂P := norm_integral_le_integral_norm _
    _ = ∫ ω, ‖f ω‖ * ‖wickExponential W h ω‖ ∂P := by simp only [norm_mul]
    _ ≤ _ := (integral_mul_norm_le_Lp_mul_Lq hc hf hz).trans_eq (by rw [hfreq,hwick])

/-- Translating the test allows all spatial values of its deterministic wave to be
controlled by the random solution at one prescribed point. -/
theorem potentialPicard_sup_le_physicalMoment {p : ℝ} (hp : 2 ≤ p) (t : ℝ≥0)
    (x : ℝ) {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) :
    (⨆ y : ℝ, ‖potentialPicard V t y‖) ≤
      lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P *
        Real.exp (‖v‖^2/(2*(p-1))) := by
  apply ciSup_le
  intro y
  obtain ⟨v',hv',hn⟩ := hv.translate hhi (x-y)
  have e := hv'.expectation_wickExponential_eq_potentialPicard W hlo hhi t x
  have et := potentialPicard_translate V.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ V)
    (x-y) t.2 x
  change potentialPicard (SchwartzMap.compSubConstCLM ℝ (x-y) V) t x = _ at et
  rw [sub_sub_cancel] at et
  refine (congrArg norm (e.trans et).symm).le.trans ?_
  simpa only [LinearIsometryEquiv.norm_map,hn] using
    norm_integral_mul_wickExponential_le W hp (physicalCandidateField_all_moments W hlo hhi hp t x)
      (dualSpectralToNoise H v')

/-- Growth estimate for the deterministic wave in Lemma 2.2, at its spectral value. -/
def PotentialWaveGrowth : Prop :=
  ∀ (V : SchwartzMap ℝ ℝ), 0 < potentialSpectralValue V → ∀ (t : ℝ), 0 ≤ t →
    Real.cosh (t * Real.sqrt (potentialSpectralValue V)) ≤ ⨆ y : ℝ, ‖potentialPicard V t y‖

/-- Lemma 2.2 for every real Schwartz potential of positive spectral value. -/
theorem potentialWaveGrowth : PotentialWaveGrowth :=
  fun V hV _ ht => potentialWave_growth_of_inputs V hV
    (hasPositivePotentialEigenfunction V hV) (hasClassicalPotentialWave V) ht

/-- The fixed-test exponential lower bound, after optimal dilation of the potential. -/
theorem physicalMoment_fixedPotential_lower {p : ℝ} (hp : 2 ≤ p)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H}
    (hv : SchwartzPotentialRep V v) (hΛ : 0 < potentialSpectralValue V) :
    Real.exp (MomentLimits.scale H (p,t) * (Real.sqrt (potentialSpectralValue V) - ‖v‖^2/2))/2 ≤
      lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P := by
  let a := ((p-1)*(t:ℝ))^(1/(2*H+1))
  have hpt : 0 < p-1 := by linarith
  have ht' : 0 < (t:ℝ) := ht
  have ha : 0 < a := Real.rpow_pos_of_pos (mul_pos hpt ht') _
  obtain ⟨hn,hs⟩ := VariationalConstant.testPotential_scaling hlo hp ht'
  change a^(2*H+2) = (p-1)*(a*t) at hn
  change a*t = MomentLimits.scale H (p,t) at hs
  obtain ⟨va,hva,hnorm⟩ := hv.dilate hhi ha
  have hspec : potentialSpectralValue (schwartzPotentialDilate ha V) = a^2*potentialSpectralValue V :=
    potentialSpectralValue_dilate V.continuous.aestronglyMeasurable
      (.of_forall (SchwartzMap.norm_le_seminorm ℝ V)) ha
  have hb := (potentialWaveGrowth _ (hspec.symm ▸ mul_pos (sq_pos_of_pos ha) hΛ) t t.2).trans
    (potentialPicard_sup_le_physicalMoment W hlo hhi hp t x hva)
  rw [hspec,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,hnorm,hn] at hb
  have hcost : (p-1)*(a*t)*‖v‖^2 / (2*(p-1)) = (a*t)*‖v‖^2/2 := by
    field_simp [hpt.ne']
  rw [hcost] at hb
  have he : Real.exp ((t:ℝ)*(a*Real.sqrt (potentialSpectralValue V)))/2 ≤
      Real.cosh ((t:ℝ)*(a*Real.sqrt (potentialSpectralValue V))) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-((t:ℝ)*(a*Real.sqrt (potentialSpectralValue V))))]
  rw [← hs, show a*(t:ℝ)*(Real.sqrt (potentialSpectralValue V)-‖v‖^2/2) =
    (t:ℝ)*(a*Real.sqrt (potentialSpectralValue V)) - (a*t)*‖v‖^2/2 by ring, Real.exp_sub]
  rw [div_right_comm, div_le_iff₀ (Real.exp_pos _)]
  exact he.trans hb

/-- Lemma 5.2 in the logarithmic form of the manuscript, at a prescribed spatial point. -/
theorem physicalMoment_fixedPotential_log_lower {p : ℝ} (hp : 2 ≤ p)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H}
    (hv : SchwartzPotentialRep V v) (hΛ : 0 < potentialSpectralValue V) :
    MomentLimits.scale H (p,t) * (Real.sqrt (potentialSpectralValue V) - ‖v‖^2/2) - Real.log 2 ≤
      Real.log (lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P) := by
  have hb := physicalMoment_fixedPotential_lower W hlo hhi hp ht x hv hΛ
  have hn := lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num)) hb
  apply (Real.le_log_iff_exp_le hn).mpr
  rwa [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]

/-- The lower half of Proposition 5.1 for the actual global field, including t=0. -/
theorem physicalMoment_sharp_lower {p : ℝ} (hp : 2 ≤ p)
    (t : ℝ≥0) (x : ℝ) :
    Real.exp (MomentLimits.scale H (p,t) * leadingConstant H (variationalSupremum H 1))/2 ≤
      lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P := by
  rcases eq_or_lt_of_le t.2 with hzero | ht
  · have ht : t = 0 := NNReal.coe_injective hzero.symm
    subst t
    have hexp : (2*H+2)/(2*H+1) ≠ 0 := by
      apply ne_of_gt
      exact div_pos (by linarith) (by linarith)
    have hunit := ((physicalCandidateField W hlo hhi).memLp (0:ℝ) x).coeFn_toLp
    change ⇑((physicalCandidateField W hlo hhi).value 0 x) =ᵐ[P] _ at hunit
    rw [physicalCandidateField_initial W hlo hhi] at hunit
    have he := hunit.symm.trans ((memLp_const (μ := P) (p := 2) (1:ℝ)).coeFn_toLp)
    have hp' : 0 < p := by linarith
    simp only [NNReal.coe_zero,MomentLimits.scale,Real.zero_rpow hexp,mul_zero,zero_mul,Real.exp_zero]
    rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm,
      lpNorm_const' (ENNReal.ofReal_ne_zero_iff.mpr hp') ENNReal.ofReal_ne_top]
    norm_num
  · let N := lpNorm ((physicalCandidateField W hlo hhi).sample t x) (ENNReal.ofReal p) P
    let s := MomentLimits.scale H (p,t)
    have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos (by linarith : 0<p-1) _)
      (Real.rpow_pos_of_pos ht _)
    have hsup := positivePotentialValues_isLUB_of_spheres hlo hhi
      (fun _ => potentialSphereValues_isLUB hlo hhi)
    have hbound : ∀ z ∈ positivePotentialValues H, Real.exp (s*z) ≤ 2*N := by
      rintro _ ⟨V,v,hv,hΛ,rfl⟩
      have hb := physicalMoment_fixedPotential_lower W hlo hhi hp ht x hv hΛ
      change Real.exp (s * _) / 2 ≤ N at hb
      linarith
    obtain ⟨z,hz⟩ := hsup.nonempty
    have hn : 0 < 2*N := (Real.exp_pos _).trans_le (hbound z hz)
    have htop := hsup.2 (show Real.log (2*N)/s ∈ upperBounds (positivePotentialValues H) by
      intro z hz
      apply (le_div_iff₀ hs).mpr
      rw [mul_comm]
      exact (Real.le_log_iff_exp_le hn).mpr (hbound z hz))
    have he := (Real.le_log_iff_exp_le hn).mp ((mul_comm _ s) ▸ (le_div_iff₀ hs).mp htop)
    change Real.exp (s*_) / 2 ≤ N
    linarith

include hlo hhi in
/-- Fixed-test lower bound for any solution satisfying Definition 2.3 before its horizon. -/
theorem IsSkorokhodSolutionOn.fixedPotential_log_lower {T : ℝ≥0∞} {δ : GaussianDivergence W}
    {u : SquareIntegrableField P} (hu : IsSkorokhodSolutionOn T W δ u)
    {p : ℝ} (hp : 2 ≤ p) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (hT : (t : ℝ≥0∞) < T)
    {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v)
    (hΛ : 0 < potentialSpectralValue V) :
    MomentLimits.scale H (p,t) * (Real.sqrt (potentialSpectralValue V) - ‖v‖^2/2) - Real.log 2 ≤
      u.logMoment x p t := by
  simpa only [SquareIntegrableField.logMoment, ← toReal_eLpNorm,
    eLpNorm_congr_ae (hu.sample_ae_physical W hlo hhi t x hT)] using
    (physicalMoment_fixedPotential_log_lower W hlo hhi hp ht x hv hΛ)

include hlo hhi in
/-- The sharp lower bound transfers to every Skorokhod solution before its horizon. -/
theorem IsSkorokhodSolutionOn.sharpMoment_lower {T : ℝ≥0∞} {δ : GaussianDivergence W}
    {u : SquareIntegrableField P} (hu : IsSkorokhodSolutionOn T W δ u)
    {p : ℝ} (hp : 2 ≤ p) (t : ℝ≥0) (x : ℝ) (ht : (t : ℝ≥0∞) < T) :
    Real.exp (MomentLimits.scale H (p,t) * leadingConstant H (variationalSupremum H 1))/2 ≤
      lpNorm (u.sample t x) (ENNReal.ofReal p) P := by
  simpa only [← toReal_eLpNorm, eLpNorm_congr_ae (hu.sample_ae_physical W hlo hhi t x ht)] using
    (physicalMoment_sharp_lower W hlo hhi hp t x)

end WXZ
