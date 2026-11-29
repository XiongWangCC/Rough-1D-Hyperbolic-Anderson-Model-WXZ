import WXZ.PotentialSphereData
import WXZ.PotentialWaveEquation

/-! Translation of a potential preserves its covariance-dual cost and translates
the deterministic wave it tests. This moves the spatial supremum to any fixed point. -/

noncomputable section

open MeasureTheory Set

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- Translating a real Schwartz potential contributes only the angular Fourier phase. -/
theorem angularSchwartz_translate (V : SchwartzMap ℝ ℝ) (a ξ : ℝ) :
    angularSchwartz (SchwartzMap.compSubConstCLM ℝ a V) ξ =
      Complex.exp (((ξ * a : ℝ) : ℂ) * Complex.I) * angularSchwartz V ξ := by
  rw [angularSchwartz_apply, angularSchwartz_apply, fourierPositive, fourierPositive, ← integral_const_mul]
  rw [← integral_sub_right_eq_self
    (fun y : ℝ => Complex.exp (((ξ*a : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((ξ*y : ℝ) : ℂ) * Complex.I) * (V y : ℂ))) a]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.compSubConstCLM_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A translated test has an admissible dual representative with the original norm. -/
theorem SchwartzPotentialRep.translate {H : ℝ} (hH : H < cap) {V : SchwartzMap ℝ ℝ}
    {v : dualSpectralSpace H} (hv : SchwartzPotentialRep V v) (a : ℝ) :
    ∃ w : dualSpectralSpace H,
      SchwartzPotentialRep (SchwartzMap.compSubConstCLM ℝ a V) w ∧ ‖w‖ = ‖v‖ := by
  let V' := SchwartzMap.compSubConstCLM ℝ a V
  let μ := spectralMeasure (1-H)
  have hn : ∀ᵐ ξ ∂μ, ‖angularSchwartz V' ξ‖ = ‖v.val ξ‖ := by
    filter_upwards [(equivalent_spectral_ae _).mpr hv] with ξ he
    change ‖angularSchwartz (SchwartzMap.compSubConstCLM ℝ a V) ξ‖ = _
    rw [angularSchwartz_translate, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, he]
  have hm := (memLp_congr_norm (angularSchwartz V').continuous.aestronglyMeasurable
    (Lp.memLp v.val).aestronglyMeasurable hn).mpr (Lp.memLp v.val)
  obtain ⟨w, hw⟩ := schwartzPotentialRep_of_memLp hH V' hm
  refine ⟨w, hw, ?_⟩
  change ‖w.val‖ = ‖v.val‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae ((equivalent_spectral_ae _).mpr hw),
    eLpNorm_congr_norm_ae hm.aestronglyMeasurable (Lp.memLp v.val).aestronglyMeasurable hn]

/-- Spatial translation commutes with the full physical Duhamel convolution. -/
theorem potentialWaveDuhamel_translate (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (a t x : ℝ) :
    potentialWaveDuhamel (fun y => V (y-a)) (fun s y => u s (y-a)) t x =
      potentialWaveDuhamel V u t (x-a) := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  dsimp only
  rw [← integral_sub_right_eq_self (fun y => waveKernel (t-s) (x-a-y) * (V y * u s y)) a]
  simp only [sub_sub_sub_cancel_right]

/-- The ordered kernel wave for the translated potential at x equals the original wave at x−a. -/
theorem potentialPicard_translate {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hM : ∀ z, ‖V z‖ ≤ M) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    potentialPicard (fun y => V (y-a)) t x = potentialPicard V t (x-a) := by
  let u s y := potentialPicard V s (y-a)
  have hmeas : Measurable (Function.uncurry u) :=
    (potentialPicard_measurable hV).comp (show Measurable (fun p : ℝ × ℝ => (p.1, p.2-a)) by fun_prop)
  have hb : ∀ s ∈ Icc 0 t, ∀ y, ‖u s y‖ ≤ Real.cosh (t * Real.sqrt M) := by
    intro s hs y
    apply (potentialPicard_norm_le_cosh hV hM hs.1 _).trans
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hs.1 (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg ht (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _)
  symm
  apply potentialPicard_unique_on_strip (hV.comp (measurable_id.sub_const a))
    (fun z => hM (z-a)) hmeas ht hb _ t ⟨ht,le_rfl⟩ x
  intro s hs y
  change potentialPicard V s (y-a) = 1 + potentialWaveDuhamel (fun z => V (z-a)) u s y
  rw [show potentialWaveDuhamel (fun z => V (z-a)) u s y = _ from
    potentialWaveDuhamel_translate V (potentialPicard V) a s y]
  exact potentialPicard_mild hV hM hs.1 (y-a)

end WXZ
