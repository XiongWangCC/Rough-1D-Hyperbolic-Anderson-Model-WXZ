import WXZ.HermitianSpectralSpace
import WXZ.Plancherel
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The Fourier multiplier in `(E_H')` and the unweighted pairing in
`(id_lap-phi-psi)`. The reciprocal density is allowed to be singular at zero. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff FourierTransform Topology
namespace WXZ

/-- Symbol of `(-Δ)^(H-1/2)` in angular frequencies. -/
def dualSpectralWeight (H ξ : ℝ) : ℝ := |ξ| ^ (2*H-1)

private theorem measurable_dualWeight (H : ℝ) : Measurable (dualSpectralWeight H) := by
  unfold dualSpectralWeight
  fun_prop

private theorem measurable_density_all (H : ℝ) : Measurable (spectralDensity H) := by
  unfold spectralDensity
  fun_prop

/-- The spectral density is positive Lebesgue-almost everywhere for every exponent. -/
theorem equivalent_spectral_ae (H : ℝ) {E : Type*} {f g : ℝ → E} :
    f =ᵐ[spectralMeasure H] g ↔ f =ᵐ[volume] g := by
  refine withDensity_ae_eq (measurable_density_all H).ennreal_ofReal.aemeasurable ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with ξ hξ
  exact (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hξ) _)
    (mul_pos (by norm_num) Real.pi_pos))).ne'

private theorem spectralDensity_dualWeight (H : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    spectralDensity H ξ * dualSpectralWeight H ξ = (2*Real.pi)⁻¹ := by
  unfold spectralDensity dualSpectralWeight
  rw [div_mul_eq_mul_div, ← Real.rpow_add (abs_pos.mpr hξ)]
  ring_nf
  simp

private theorem spectralDensity_reciprocal (H ξ : ℝ) :
    spectralDensity (1-H) ξ = (2*Real.pi)⁻¹ * dualSpectralWeight H ξ := by
  unfold spectralDensity dualSpectralWeight
  rw [show 1 - 2*(1-H) = 2*H-1 by ring]
  ring

private theorem spectralDensity_mul_sq (H : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (z : ℂ) :
    spectralDensity H ξ * ‖dualSpectralWeight H ξ • z‖^2 =
      spectralDensity (1-H) ξ * ‖z‖^2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ dualSpectralWeight H ξ from Real.rpow_nonneg (abs_nonneg _) _),
    mul_pow, spectralDensity_reciprocal, ← spectralDensity_dualWeight H hξ]
  ring

/-- The squared norm identity holds before assuming either side finite. -/
theorem spectralMultiplier_energy (H : ℝ) (F : ℝ → ℂ) (hF : Measurable F) :
    (∫⁻ ξ, ENNReal.ofReal (‖dualSpectralWeight H ξ • F ξ‖^2) ∂spectralMeasure H) =
      ∫⁻ ξ, ENNReal.ofReal (‖F ξ‖^2) ∂spectralMeasure (1-H) := by
  have hm := (measurable_dualWeight H).smul hF
  rw [spectralMeasure, spectralMeasure,
    lintegral_withDensity_eq_lintegral_mul (g := fun ξ => ENNReal.ofReal (‖dualSpectralWeight H ξ • F ξ‖^2)) volume (measurable_density_all H).ennreal_ofReal
      ((hm.norm.pow_const 2).ennreal_ofReal),
    lintegral_withDensity_eq_lintegral_mul (g := fun ξ => ENNReal.ofReal (‖F ξ‖^2)) volume (measurable_density_all (1-H)).ennreal_ofReal
      ((hF.norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with ξ hξ
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (spectralDensity_nonneg _ _), spectralDensity_mul_sq H hξ]

private theorem multiplier_memLp_of_measurable (H : ℝ) (F : ℝ → ℂ) (hF : Measurable F)
    (hL : MemLp F 2 (spectralMeasure (1-H))) :
    MemLp (fun ξ => dualSpectralWeight H ξ • F ξ) 2 (spectralMeasure H) := by
  have hm : Measurable (fun ξ => dualSpectralWeight H ξ • F ξ) := (measurable_dualWeight H).smul hF
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _), spectralMultiplier_energy H _ hF]
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mp hL.norm.integrable_sq.2

private theorem multiplier_memLp (H : ℝ) (F : Lp ℂ 2 (spectralMeasure (1-H))) :
    MemLp (fun ξ => dualSpectralWeight H ξ • F ξ) 2 (spectralMeasure H) :=
  multiplier_memLp_of_measurable H F (Lp.stronglyMeasurable F).measurable (Lp.memLp F)

/-- The fractional Laplacian from the reciprocal weighted L² realization to the noise weight. -/
def spectralMultiplier (H : ℝ) (F : Lp ℂ 2 (spectralMeasure (1-H))) : Lp ℂ 2 (spectralMeasure H) :=
  (multiplier_memLp H F).toLp _

theorem spectralMultiplier_ae (H : ℝ) (F : Lp ℂ 2 (spectralMeasure (1-H))) :
    ⇑(spectralMultiplier H F) =ᵐ[volume] fun ξ => dualSpectralWeight H ξ • F ξ :=
  (equivalent_spectral_ae H).mp (multiplier_memLp H F).coeFn_toLp

private theorem integral_spectral_real (H : ℝ) (u : ℝ → ℝ) :
    ∫ ξ, u ξ ∂spectralMeasure H = ∫ ξ, spectralDensity H ξ * u ξ := by
  rw [spectralMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density_all H).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul]

/-- The dual pairing takes the unweighted Fourier integral with one factor `(2π)⁻¹`. -/
theorem spectralMultiplier_inner (H : ℝ) (F : Lp ℂ 2 (spectralMeasure (1-H)))
    (g : Lp ℂ 2 (spectralMeasure H)) :
    inner ℝ (spectralMultiplier H F) g = (2*Real.pi)⁻¹ * ∫ ξ, inner ℝ (F ξ) (g ξ) := by
  rw [L2.inner_def, integral_spectral_real, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [spectralMultiplier_ae H F, (volume : Measure ℝ).ae_ne 0] with ξ he hξ
  simp only [he, real_inner_smul_left,
    ← mul_assoc, spectralDensity_dualWeight H hξ]

/-- The multiplier preserves the weighted L² norm. -/
theorem spectralMultiplier_norm (H : ℝ) (F : Lp ℂ 2 (spectralMeasure (1-H))) :
    ‖spectralMultiplier H F‖ = ‖F‖ := by
  have e : ‖spectralMultiplier H F‖^2 = ‖F‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
      integral_spectral_real, integral_spectral_real]
    apply integral_congr_ae
    filter_upwards [spectralMultiplier_ae H F, (volume : Measure ℝ).ae_ne 0] with ξ he hξ
    simp only [real_inner_self_eq_norm_sq, he, spectralDensity_mul_sq H hξ]
  nlinarith [norm_nonneg (spectralMultiplier H F), norm_nonneg F]

private theorem dualWeight_product (H : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    dualSpectralWeight H ξ * dualSpectralWeight (1-H) ξ = 1 := by
  unfold dualSpectralWeight
  rw [← Real.rpow_add (abs_pos.mpr hξ), show 2*H-1 + (2*(1-H)-1) = 0 by ring, Real.rpow_zero]

private theorem spectralMultiplier_surjective (H : ℝ) : Function.Surjective (spectralMultiplier H) := by
  intro g
  have hi := multiplier_memLp_of_measurable (1-H) g (Lp.stronglyMeasurable g).measurable
    (by simpa only [sub_sub_cancel] using Lp.memLp g)
  let v := hi.toLp _
  refine ⟨v, Lp.ext ((equivalent_spectral_ae H).mpr ?_)⟩
  filter_upwards [spectralMultiplier_ae H v, (equivalent_spectral_ae (1-H)).mp hi.coeFn_toLp,
    (volume : Measure ℝ).ae_ne 0] with ξ ha hb hc
  rw [ha, show v ξ = dualSpectralWeight (1-H) ξ • g ξ from hb, smul_smul, dualWeight_product H hc, one_smul]

private def spectralMultiplierIsometry (H : ℝ) :
    Lp ℂ 2 (spectralMeasure (1-H)) →ₗᵢ[ℝ] Lp ℂ 2 (spectralMeasure H) :=
    { toFun := spectralMultiplier H
      map_add' := fun a b => by
        apply Lp.ext
        apply (equivalent_spectral_ae H).mpr
        filter_upwards [spectralMultiplier_ae H (a+b), spectralMultiplier_ae H a,
          spectralMultiplier_ae H b, (equivalent_spectral_ae (1-H)).mp (Lp.coeFn_add a b),
          (equivalent_spectral_ae H).mp (Lp.coeFn_add (spectralMultiplier H a) (spectralMultiplier H b))]
          with ξ h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₄,h₅,Pi.add_apply,h₂,h₃,smul_add]
      map_smul' := fun c a => by
        apply Lp.ext
        apply (equivalent_spectral_ae H).mpr
        filter_upwards [spectralMultiplier_ae H (c • a), spectralMultiplier_ae H a,
          (equivalent_spectral_ae (1-H)).mp (Lp.coeFn_smul c a),
          (equivalent_spectral_ae H).mp (Lp.coeFn_smul c (spectralMultiplier H a))] with ξ h₁ h₂ h₃ h₄
        change (spectralMultiplier H (c • a)) ξ = (c • spectralMultiplier H a : Lp ℂ 2 _) ξ
        rw [h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₂,smul_comm]
      norm_map' := spectralMultiplier_norm H }

/-- Isometric isomorphism from the reciprocal spectral L² space. Its inverse
multiplies by the reciprocal symbol away from the frequency zero. -/
def spectralMultiplierEquiv (H : ℝ) :
    Lp ℂ 2 (spectralMeasure (1-H)) ≃ₗᵢ[ℝ] Lp ℂ 2 (spectralMeasure H) :=
  LinearIsometryEquiv.ofSurjective (spectralMultiplierIsometry H) (spectralMultiplier_surjective H)

theorem spectralMultiplierEquiv_apply (H : ℝ) (v : Lp ℂ 2 (spectralMeasure (1-H))) :
    spectralMultiplierEquiv H v = spectralMultiplier H v :=
  congrFun (LinearIsometryEquiv.coe_ofSurjective (spectralMultiplierIsometry H) (spectralMultiplier_surjective H)) v

/-- Almost-everywhere inverse multiplier from noise weight to reciprocal weight. -/
theorem spectralMultiplierEquiv_symm_ae (H : ℝ) (g : Lp ℂ 2 (spectralMeasure H)) :
    ⇑((spectralMultiplierEquiv H).symm g) =ᵐ[volume] fun ξ => |ξ|^(1-2*H) • g ξ := by
  let v := (spectralMultiplierEquiv H).symm g
  have he : spectralMultiplier H v = g := (spectralMultiplierEquiv_apply H v).symm.trans
    ((spectralMultiplierEquiv H).apply_symm_apply g)
  filter_upwards [spectralMultiplier_ae H v, (volume : Measure ℝ).ae_ne 0] with ξ h hξ
  change v ξ = _
  rw [he] at h
  rw [h, ← mul_smul, dualSpectralWeight, ← Real.rpow_add (abs_pos.mpr hξ),
    show 1-2*H+(2*H-1)=0 by ring, Real.rpow_zero, one_smul]

/-- Exactly the Hermitian reciprocal-weighted representatives map to the real noise space. -/
theorem spectralMultiplier_mem_iff_hermitian {H cap : ℝ} [Fact (cap ≤ 1)] (hH : H < cap) (F : Lp ℂ 2 (spectralMeasure (1-H))) :
    spectralMultiplier H F ∈ spectralSpace H ↔ ∀ᵐ ξ ∂volume, F (-ξ) = starRingEnd ℂ (F ξ) := by
  rw [mem_spectralSpace_iff_hermitian hH, show (∀ᵐ ξ ∂spectralMeasure H,
    (spectralMultiplier H F) (-ξ) = starRingEnd ℂ (spectralMultiplier H F ξ)) ↔
    ∀ᵐ ξ ∂volume, (spectralMultiplier H F) (-ξ) = starRingEnd ℂ (spectralMultiplier H F ξ) from
      equivalent_spectral_ae H]
  have h := spectralMultiplier_ae H F
  have hn := h.comp_tendsto (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  apply Filter.eventually_congr
  filter_upwards [h, hn, (volume : Measure ℝ).ae_ne 0] with ξ ha hb hc
  have hw : (dualSpectralWeight H ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [ha, show spectralMultiplier H F (-ξ) = dualSpectralWeight H (-ξ) • F (-ξ) from hb]
  simp only [dualSpectralWeight, abs_neg, Complex.real_smul, map_mul, Complex.conj_ofReal]
  exact mul_right_inj' hw

/-- The reciprocal-weighted realization of the real dual space, with the same
Hermitian condition as its image in the noise space. -/
def dualSpectralSpace (H : ℝ) : Submodule ℝ (Lp ℂ 2 (spectralMeasure (1-H))) :=
  (spectralSpace H).comap (spectralMultiplierEquiv H).toLinearEquiv.toLinearMap

private theorem mem_comapIsometry {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃ₗᵢ[ℝ] G) (K : Submodule ℝ G) (v : E) :
    v ∈ K.comap e.toLinearEquiv.toLinearMap ↔ e v ∈ K := Iff.rfl

theorem mem_dualSpectralSpace_iff {H cap : ℝ} [Fact (cap ≤ 1)] (hH : H < cap) (F : Lp ℂ 2 (spectralMeasure (1-H))) :
    F ∈ dualSpectralSpace H ↔ ∀ᵐ ξ ∂volume, F (-ξ) = starRingEnd ℂ (F ξ) :=
  (mem_comapIsometry (spectralMultiplierEquiv H) (spectralSpace H) F).trans
    ((congrArg (· ∈ spectralSpace H) (spectralMultiplierEquiv_apply H F)).to_iff.trans
      (spectralMultiplier_mem_iff_hermitian hH F))

private def restrictIsometry {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃ₗᵢ[ℝ] G) (K : Submodule ℝ G) :
    K.comap e.toLinearEquiv.toLinearMap ≃ₗᵢ[ℝ] K where
  toFun v := ⟨e v.val, v.property⟩
  invFun v := ⟨e.symm v.val, by change e (e.symm v.val) ∈ K; rw [e.apply_symm_apply]; exact v.property⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_add' v w := Subtype.ext (e.map_add v.val w.val)
  map_smul' c v := Subtype.ext (e.map_smul c v.val)
  norm_map' v := e.norm_map v.val

/-- The real fractional Laplacian is an isometric isomorphism onto the complete noise space. -/
def dualSpectralToNoise (H : ℝ) : dualSpectralSpace H ≃ₗᵢ[ℝ] spectralSpace H :=
  restrictIsometry (spectralMultiplierEquiv H) (spectralSpace H)

instance (H : ℝ) : CompleteSpace (dualSpectralSpace H) := by
  apply (completeSpace_iff_isComplete_range (dualSpectralToNoise H).isometry.isUniformInducing).mpr
  rw [(dualSpectralToNoise H).surjective.range_eq]
  exact isComplete_univ

theorem dualSpectralSpace_norm_sq (H : ℝ) (v : dualSpectralSpace H) :
    ‖v‖^2 = (2*Real.pi)⁻¹ * ∫ ξ, |ξ|^(2*H-1) * ‖v.val ξ‖^2 := by
  change ‖v.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  let f := fun x : ℝ => ‖v.val x‖^2
  have hd : Measurable (fun x : ℝ => ENNReal.ofReal (spectralDensity (1-H) x)) := by unfold spectralDensity; fun_prop
  have he := integral_withDensity_eq_integral_toReal_smul (μ := volume) hd (.of_forall fun _ => ENNReal.ofReal_lt_top) f
  simp only [real_inner_self_eq_norm_sq]
  refine he.trans (integral_congr_ae ?_)
  filter_upwards with ξ
  change (ENNReal.ofReal (spectralDensity (1-H) ξ)).toReal * ‖v.val ξ‖^2 = _
  rw [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _),spectralDensity,
    show 1-2*(1-H) = 2*H-1 by ring]
  ring

/-- Riesz representation identifies the real reciprocal-weighted space with the continuous dual. -/
def dualSpectralToFunctional (H : ℝ) : dualSpectralSpace H ≃ₗᵢ[ℝ] StrongDual ℝ (spectralSpace H) :=
  (dualSpectralToNoise H).trans (InnerProductSpace.toDual ℝ (spectralSpace H))

theorem dualSpectralToFunctional_apply (H : ℝ) (v : dualSpectralSpace H) (g : spectralSpace H) :
    dualSpectralToFunctional H v g = (2*Real.pi)⁻¹ * ∫ ξ, inner ℝ (v.val ξ) (g.val ξ) :=
  by
    change inner ℝ (spectralMultiplierEquiv H v.val) g.val = _
    rw [spectralMultiplierEquiv_apply, spectralMultiplier_inner]

private theorem memLp_dual_iff_integrable_power (H : ℝ) (g : ℝ → ℂ) (hm : Measurable g) :
    MemLp g 2 (spectralMeasure (1-H)) ↔ Integrable (fun x => |x|^(2*H-1) * ‖g x‖^2) := by
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, spectralMeasure,
    integrable_withDensity_iff_integrable_smul₀' (by unfold spectralDensity; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change Integrable (fun x => (ENNReal.ofReal (spectralDensity (1-H) x)).toReal • ‖g x‖^2) ↔ _
  simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul]
  simp only [spectralDensity, show 1-2*(1-H) = 2*H-1 by ring, div_eq_inv_mul, mul_assoc]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero))) _

/-- Every Schwartz Fourier test has finite reciprocal-weighted norm when 0 < H < 1/2. -/
theorem schwartz_memLp_dual_of_pos {H : ℝ} (hlo : 0 < H) (hhi : H < 1/2) (g : SchwartzMap ℝ ℂ) :
    MemLp g 2 (spectralMeasure (1-H)) := by
  rw [memLp_dual_iff_integrable_power H _ g.continuous.measurable]
  let f := fun x : ℝ => |x|^(2*H-1) * ‖g x‖^2
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hf0 (x : ℝ) : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  let K : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  have hin : IntegrableOn f (ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C := K^2) (α := 1-2*H) (by simp) (by simp; linarith) _ hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _), Real.norm_eq_abs, show -(1-2*H)=2*H-1 by ring, mul_comm (K^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℝ g x) 2)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hout : IntegrableOn f (ball 0 1)ᶜ := by
    apply ((g.memLp 2 volume).norm.integrable_sq.integrableOn).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
    have h1 : 1 ≤ |x| := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
  simpa only [Set.union_compl_self, integrableOn_univ] using hin.union hout

/-- For H ≤ 0 a continuous dual Fourier test of finite energy must vanish at zero. -/
theorem dual_memLp_zero_of_nonpos {H : ℝ} (hH : H ≤ 0) {g : ℝ → ℂ} (hg : Continuous g)
    (hL : MemLp g 2 (spectralMeasure (1-H))) : g 0 = 0 := by
  by_contra hn
  let b := ‖g 0‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr hn)
  have he : ∀ᶠ x in 𝓝 (0:ℝ), b < ‖g x‖ := hg.norm.continuousAt.eventually (lt_mem_nhds (by
    dsimp [b]; linarith [norm_pos_iff.mpr hn]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  have hi := (memLp_dual_iff_integrable_power H g hg.measurable).mp hL
  have hbad : IntegrableOn (fun x : ℝ => x^(2*H-1)) (Ioo 0 r) := by
    apply ((hi.const_mul (b^2)⁻¹).integrableOn).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hdist : dist x 0 < r := by simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
    have hgx := (hball hdist).le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), abs_of_pos hx.1,
      mul_left_comm _ (x ^ (2*H-1)), ← div_eq_inv_mul]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hx.1.le _) ((one_le_div (by positivity : 0 < b^2)).mpr
      (pow_le_pow_left₀ hb.le hgx 2))
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hbad]

/-- Compact frequency sets avoiding zero have finite mass for either weight,
including reciprocal densities which are not integrable in a neighborhood of zero. -/
theorem spectralMeasure_compact_away (J : ℝ) {K : Set ℝ} (hc : IsCompact K) (h0 : 0 ∉ K) :
    spectralMeasure J K < ⊤ := by
  have hm : ContinuousOn (spectralDensity J) K := by
    intro x hx
    have hn : x ≠ 0 := fun h => h0 (h ▸ hx)
    exact ((continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hn))).div_const _).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.bddAbove_image hm
  rw [spectralMeasure, withDensity_apply _ hc.measurableSet]
  refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal C) measurable_const
    (fun x hx => ENNReal.ofReal_le_ofReal (hC ⟨x,hx,rfl⟩))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

/-- Every continuous compactly supported test away from zero has finite weighted L² norm. -/
theorem spectralMemLp_compact_away {E : Type*} [NormedAddCommGroup E] (J : ℝ) {g : ℝ → E}
    (hg : Continuous g) (hc : HasCompactSupport g) (h0 : 0 ∉ tsupport g) :
    MemLp g 2 (spectralMeasure J) := by
  have hm := spectralMeasure_compact_away J hc h0
  obtain ⟨C,hC⟩ := hg.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have h := memLp_indicator_const (μ := spectralMeasure J) 2 hc.measurableSet.nullMeasurableSet C (Or.inr hm.ne)
  refine h.mono' hg.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport g
  · rw [Set.indicator_of_mem hx]
    exact hC ⟨x,rfl⟩
  · simp [hx, image_eq_zero_of_notMem_tsupport hx]

/-- Orthogonality to real smooth scalar tests supported away from zero is enough
to separate complex weighted L² functions. The proof works with singular weights. -/
theorem spectral_eq_zero_of_away_smooth_tests (J : ℝ) (f : Lp ℂ 2 (spectralMeasure J))
    (htest : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → 0 ∉ tsupport g →
      ∫ x, g x • f x ∂spectralMeasure J = 0) : f = 0 := by
  let U : Set ℝ := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hloc : LocallyIntegrableOn (fun x => f x) U (spectralMeasure J) := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro k hk hc
    exact integrableOn_Lp_of_measure_ne_top f (by norm_num) (spectralMeasure_compact_away J hc
      (fun h => hk h rfl)).ne
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g dg cg hg =>
    htest g dg cg (fun h => hg h rfl))
  have hne : ∀ᵐ x ∂spectralMeasure J, x ≠ 0 :=
    (withDensity_absolutelyContinuous volume _).ae_le ((volume : Measure ℝ).ae_ne 0)
  apply Lp.ext
  filter_upwards [hz, hne, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := spectralMeasure J)] with x hx hn h0
  exact (hx hn).trans h0.symm

/-- Weighted L² classes represented by smooth compact tests with support away from zero. -/
def awaySmoothSpace (J : ℝ) : Submodule ℂ (Lp ℂ 2 (spectralMeasure J)) where
  carrier := {f | ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    0 ∉ tsupport g ∧ ⇑f =ᵐ[spectralMeasure J] g}
  zero_mem' := ⟨0, contDiff_zero_fun, .zero, by simp, Lp.coeFn_zero ℂ 2 (spectralMeasure J)⟩
  add_mem' := by
    rintro a b ⟨g,dg,cg,og,eg⟩ ⟨h,dh,ch,oh,eh⟩
    exact ⟨g+h, dg.add dh, cg.add ch, fun hx => (tsupport_add g h hx).elim og oh,
      (Lp.coeFn_add a b).trans (eg.add eh)⟩
  smul_mem' := by
    rintro c a ⟨g,dg,cg,og,eg⟩
    exact ⟨c • g, dg.const_smul c, cg.smul_left, fun hx => og (tsupport_smul_subset_right (fun _ : ℝ => c) g hx),
      (Lp.coeFn_smul c a).trans (eg.const_smul c)⟩

/-- Density holds in every power weight; no local finiteness at zero is required. -/
theorem awaySmoothSpace_dense (J : ℝ) : (awaySmoothSpace J).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  apply spectral_eq_zero_of_away_smooth_tests J
  intro g dg cg hg
  let b := Complex.ofRealCLM ∘ g
  have db : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp dg
  have cb : HasCompactSupport b := cg.comp_left (map_zero _)
  have ob : 0 ∉ tsupport b := fun hb => hg (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) g hb)
  have hL := spectralMemLp_compact_away J db.continuous cb ob
  let u := hL.toLp b
  have hu : u ∈ awaySmoothSpace J := ⟨b,db,cb,ob,hL.coeFn_toLp⟩
  have he := hf u (Submodule.le_topologicalClosure _ hu)
  rw [L2.inner_def] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [hL.coeFn_toLp] with x hx
  change g x • f x = inner ℂ (u x) (f x)
  rw [show u x = ((g x : ℝ) : ℂ) from hx, RCLike.inner_apply, Complex.real_smul, Complex.conj_ofReal,
    mul_comm]

/-- Real physical Schwartz tests specified by smooth compact Fourier support disjoint from zero. -/
def dualAwayFourierTests (H : ℝ) : Set (Lp ℂ 2 (spectralMeasure (1-H))) :=
  {v | ∃ φ : SchwartzMap ℝ ℝ, HasCompactSupport (angularSchwartz φ) ∧ 0 ∉ tsupport (angularSchwartz φ) ∧
    ⇑v =ᵐ[volume] angularSchwartz φ}

private def dualHermitianProjection (J : ℝ) : Lp ℂ 2 (spectralMeasure J) →L[ℝ] Lp ℂ 2 (spectralMeasure J) :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + spectralConjugateReflection J)

private theorem dualProjection_ae (J : ℝ) (f : Lp ℂ 2 (spectralMeasure J)) :
    ⇑(dualHermitianProjection J f) =ᵐ[volume] fun x => (f x + starRingEnd ℂ (f (-x)))/2 := by
  apply (equivalent_spectral_ae J).mp
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (f + spectralConjugateReflection J f),
    Lp.coeFn_add f (spectralConjugateReflection J f), spectralConjugateReflection_ae f] with x h₁ h₂ h₃
  change ((1/2 : ℝ) • (f + spectralConjugateReflection J f) : Lp ℂ 2 (spectralMeasure J)) x = _
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, Complex.real_smul]
  push_cast
  ring

private theorem projection_mem_dualAwayTests (H : ℝ) {v : Lp ℂ 2 (spectralMeasure (1-H))}
    (hv : v ∈ awaySmoothSpace (1-H)) : dualHermitianProjection (1-H) v ∈ dualAwayFourierTests H := by
  obtain ⟨g, dg, cg, og, eg⟩ := hv
  let h : ℝ → ℂ := fun x => starRingEnd ℂ (g (-x))
  have dh : ContDiff ℝ ∞ h := Complex.conjCLE.contDiff.comp (dg.comp contDiff_neg)
  have ch : HasCompactSupport h := (cg.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))
  have oh : 0 ∉ tsupport h := by
    intro hh
    have h' := tsupport_comp_subset (g := starRingEnd ℂ) (map_zero _) (g ∘ Neg.neg) hh
    have h'' := tsupport_comp_subset_preimage g continuous_neg h'
    exact og (by simpa only [Set.mem_preimage, neg_zero] using h'')
  let k := (1/2 : ℝ) • (g+h)
  have dk : ContDiff ℝ ∞ k := (dg.add dh).const_smul (1/2 : ℝ)
  have ck : HasCompactSupport k := (cg.add ch).smul_left
  have ok : 0 ∉ tsupport k := fun hk => (tsupport_add g h (tsupport_smul_subset_right (fun _ : ℝ => (1/2 : ℝ)) (g+h) hk)).elim og oh
  have hk (x : ℝ) : k x = (g x + starRingEnd ℂ (g (-x)))/2 := by
    change (1/2 : ℝ) • (g x + starRingEnd ℂ (g (-x))) = _
    rw [Complex.real_smul]; push_cast; ring
  have hh (x : ℝ) : k (-x) = starRingEnd ℂ (k x) := by simp [hk, add_comm, map_ofNat]
  obtain ⟨φ, hφ⟩ := exists_angularSchwartz_of_hermitian (ck.toSchwartzMap dk) hh
  have hφ' : (angularSchwartz φ : ℝ → ℂ) = k := funext hφ
  refine ⟨φ, hφ' ▸ ck, hφ' ▸ ok, ?_⟩
  have e := (equivalent_spectral_ae (1-H)).mp eg
  filter_upwards [e, e.comp_tendsto (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae,
    dualProjection_ae (1-H) v] with x ha hb hc
  rw [hc, ha, show v (-x) = g (-x) from hb, hφ', hk]

/-- Density of real physical Schwartz tests whose Fourier transforms are compactly
supported away from the origin, including the whole regime H ≤ 0. -/
theorem closure_dualAwayFourierTests {H cap : ℝ} [Fact (cap ≤ 1)] (hH : H < cap) :
    closure (dualAwayFourierTests H) = (dualSpectralSpace H : Set (Lp ℂ 2 (spectralMeasure (1-H)))) := by
  have hnoise : IsClosed (spectralSpace H : Set (Lp ℂ 2 (spectralMeasure H))) := Submodule.isClosed_topologicalClosure _
  have hc : IsClosed (dualSpectralSpace H : Set (Lp ℂ 2 (spectralMeasure (1-H)))) :=
    hnoise.preimage (spectralMultiplierEquiv H).continuous
  apply Set.Subset.antisymm
  · apply closure_minimal _ hc
    rintro f ⟨φ, _, _, hf⟩
    apply (mem_dualSpectralSpace_iff hH _).mpr
    filter_upwards [hf, hf.comp_tendsto (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae]
      with x ha hb
    exact hb.trans ((angularSchwartz_neg φ x).trans (congrArg (starRingEnd ℂ) ha.symm))
  · intro f hf
    have hi := (mem_dualSpectralSpace_iff hH f).mp hf
    have he : dualHermitianProjection (1-H) f = f := by
      apply Lp.ext
      apply (equivalent_spectral_ae (1-H)).mpr
      filter_upwards [dualProjection_ae (1-H) f, hi] with x hx h
      simpa [h, add_div] using hx
    have hd : f ∈ closure (awaySmoothSpace (1-H) : Set _) := by
      change f ∈ (awaySmoothSpace (1-H)).topologicalClosure
      rw [awaySmoothSpace_dense]
      trivial
    rw [← he]
    exact closure_minimal (t := (dualHermitianProjection (1-H)) ⁻¹' closure (dualAwayFourierTests H))
      (fun v hv => subset_closure (projection_mem_dualAwayTests H hv))
      (isClosed_closure.preimage (dualHermitianProjection (1-H)).continuous) hd

/-- Positive angular L² Fourier representative, including the change from
mathlib's negative cycle frequency to the paper's positive angular frequency. -/
def physicalL2Fourier (u : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) : ℂ :=
  (𝓕 u) (angularFrequencyChange ξ)

private theorem positiveAngularFrequencyChange (ξ : ℝ) :
    angularFrequencyChange ξ = (-2 * Real.pi)⁻¹ * ξ := by
  simp only [angularFrequencyChange, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul]

theorem physicalL2Fourier_inner (v g : Lp ℂ 2 (volume : Measure ℝ)) :
    (2*Real.pi)⁻¹ * ∫ ξ, inner ℝ (physicalL2Fourier v ξ) (physicalL2Fourier g ξ) =
      ∫ x, inner ℝ (v x) (g x) := by
  let c := -2*Real.pi
  let b := fun y : ℝ => inner ℝ ((𝓕 v) y) ((𝓕 g) y)
  have hc : c < 0 := by dsimp [c]; nlinarith [Real.pi_pos]
  have he := Measure.integral_comp_mul_left b c⁻¹
  simp only [inv_inv, abs_of_neg hc, smul_eq_mul] at he
  simp only [physicalL2Fourier, positiveAngularFrequencyChange]
  change (2*Real.pi)⁻¹ * (∫ x : ℝ, b (c⁻¹*x)) = _
  rw [he, ← mul_assoc, show (2*Real.pi)⁻¹ * -c = 1 by dsimp [c]; field_simp, one_mul]
  change inner ℝ (𝓕 v) (𝓕 g) = inner ℝ v g
  let e : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    { (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearEquiv.toLinearMap.restrictScalars ℝ with
      norm_map' := (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map }
  exact e.inner_map_map v g

theorem physicalL2Fourier_schwartz (φ : SchwartzMap ℝ ℝ) :
    physicalL2Fourier ((φ.postcompCLM Complex.ofRealCLM).toLp 2) =ᵐ[volume] angularSchwartz φ := by
  have h := (𝓕 (φ.postcompCLM Complex.ofRealCLM)).coeFn_toLp 2 volume
  have hn := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (r := (-2*Real.pi)⁻¹) (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))).ae_eq_comp h
  filter_upwards [hn] with x hx
  change (𝓕 ((φ.postcompCLM Complex.ofRealCLM).toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) (angularFrequencyChange x) =
    (𝓕 (φ.postcompCLM Complex.ofRealCLM) : SchwartzMap ℝ ℂ) (angularFrequencyChange x)
  rw [SchwartzMap.toLp_fourier_eq, positiveAngularFrequencyChange]
  exact hx

/-- The unweighted Fourier pairing is absolutely integrable. -/
theorem integrable_spectral_dual_pair (H : ℝ) (v : Lp ℂ 2 (spectralMeasure (1-H)))
    (g : Lp ℂ 2 (spectralMeasure H)) : Integrable (fun ξ => inner ℝ (v ξ) (g ξ)) := by
  have hw := (integrable_withDensity_iff_integrable_smul₀' (μ := volume)
    (measurable_density_all H).ennreal_ofReal.aemeasurable (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
      (L2.integrable_inner (𝕜 := ℝ) (spectralMultiplier H v) g)
  have hs : Integrable (fun ξ => (2*Real.pi)⁻¹ * inner ℝ (v ξ) (g ξ)) := hw.congr (by
    filter_upwards [spectralMultiplier_ae H v, (volume : Measure ℝ).ae_ne 0] with ξ h hξ
    simp only [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul, h,
      real_inner_smul_left, ← mul_assoc, spectralDensity_dualWeight H hξ])
  have hc : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  simpa only [← mul_assoc, mul_inv_cancel₀ hc, one_mul] using
    hs.const_mul (2*Real.pi)

theorem integrable_spectral_dual_product (H : ℝ) (v : Lp ℂ 2 (spectralMeasure (1-H)))
    (g : Lp ℂ 2 (spectralMeasure H)) : Integrable (fun ξ => v ξ * starRingEnd ℂ (g ξ)) := by
  have hd : Measurable (fun x : ℝ => ENNReal.ofReal (spectralDensity H x)) := by unfold spectralDensity; fun_prop
  have h := (integrable_withDensity_iff_integrable_smul₀' (μ := volume) hd.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
    ((Lp.memLp (spectralMultiplier H v)).norm.integrable_mul (Lp.memLp g).norm)
  have hm : Measurable (fun ξ => v ξ * starRingEnd ℂ (g ξ)) :=
    (Lp.stronglyMeasurable v).measurable.mul (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable g).measurable)
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  apply ((h.const_mul (2*Real.pi))).congr
  filter_upwards [spectralMultiplier_ae H v, (volume : Measure ℝ).ae_ne 0] with ξ he hξ
  simp only [Pi.mul_apply, ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), smul_eq_mul, he,
    norm_mul, norm_smul, Real.norm_eq_abs, RCLike.norm_conj]
  rw [abs_of_nonneg (show 0 ≤ dualSpectralWeight H ξ from Real.rpow_nonneg (abs_nonneg _) _)]
  unfold spectralDensity dualSpectralWeight
  have hc : 2*Real.pi ≠ 0 := by positivity
  have hrec : |ξ|^(1-2*H) * |ξ|^(2*H-1) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr hξ),show 1-2*H+(2*H-1)=0 by ring,Real.rpow_zero]
  field_simp
  linear_combination (norm := ring) ‖v ξ‖ * ‖g ξ‖ * hrec

/-- Original complex-valued unweighted Fourier pairing for Hermitian data. -/
theorem dualSpectralToFunctional_complex {H cap : ℝ} [Fact (cap ≤ 1)] (hH : H < cap) (v : dualSpectralSpace H) (g : spectralSpace H) :
    ((dualSpectralToFunctional H v g : ℝ) : ℂ) = ((2*Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ ξ, v.val ξ * starRingEnd ℂ (g.val ξ) := by
  let Z := fun ξ => v.val ξ * starRingEnd ℂ (g.val ξ)
  have hi := integrable_spectral_dual_product H v.val g.val
  have hZ : (fun ξ => starRingEnd ℂ (Z ξ)) =ᵐ[volume] fun ξ => Z (-ξ) := by
    have hv := (mem_dualSpectralSpace_iff hH _).mp v.property
    have hg := (equivalent_spectral_ae H).mp (spectralSpace_hermitian g)
    filter_upwards [hv,hg] with ξ hv hg
    simp [Z,hv,hg]
  have hreal : ((∫ ξ, Z ξ).re : ℂ) = ∫ ξ, Z ξ := Complex.conj_eq_iff_re.mp (by
    rw [← integral_conj]
    exact (integral_congr_ae hZ).trans (integral_neg_eq_self Z volume))
  rw [dualSpectralToFunctional_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  have hR : (∫ ξ, inner ℝ (v.val ξ) (g.val ξ)) = (∫ ξ, Z ξ).re := by
    refine Eq.trans ?_ (integral_re (show Integrable Z from hi))
    apply integral_congr_ae
    filter_upwards with ξ
    rw [real_inner_comm, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  rw [hR]
  exact hreal

/-- For a real Schwartz potential in the dual and a noise vector also represented by
an ordinary real L² function, covariance duality agrees with the physical-space integral. -/
theorem dualSpectralToFunctional_physical (H : ℝ) (v : dualSpectralSpace H) (g : spectralSpace H)
    (φ : SchwartzMap ℝ ℝ) (u : Lp ℝ 2 (volume : Measure ℝ))
    (hv : ⇑v.val =ᵐ[volume] angularSchwartz φ)
    (hg : ⇑g.val =ᵐ[volume] physicalL2Fourier (Complex.ofRealCLM.compLp u)) :
    dualSpectralToFunctional H v g = ∫ x, φ x * u x := by
  let b := (φ.postcompCLM Complex.ofRealCLM).toLp 2 volume
  let a := Complex.ofRealCLM.compLp u
  have he : ⇑v.val =ᵐ[volume] physicalL2Fourier b := hv.trans (physicalL2Fourier_schwartz φ).symm
  rw [dualSpectralToFunctional_apply H v g]
  calc
    _ = (2*Real.pi)⁻¹ * ∫ ξ, inner ℝ (physicalL2Fourier b ξ) (physicalL2Fourier a ξ) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [he, hg] with ξ h₁ h₂ using congrArg₂ (inner ℝ) h₁ h₂
    _ = ∫ x, inner ℝ (b x) (a x) := physicalL2Fourier_inner b a
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(φ.postcompCLM Complex.ofRealCLM).coeFn_toLp 2 volume,
        Complex.ofRealCLM.coeFn_compLp u] with x hb ha
      rw [show b x = (φ x : ℂ) from hb, show a x = (u x : ℂ) from ha]
      simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]

end WXZ
