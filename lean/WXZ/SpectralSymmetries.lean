import WXZ.SpectralTestSeparation
import Mathlib.Analysis.Complex.OperatorNorm

/-! Frequency reflection and permutation act by contractions on product-space tests. -/
noncomputable section
open MeasureTheory
namespace WXZ

theorem spectral_neg_preserving (H : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (spectralMeasure H) (spectralMeasure H) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, spectralMeasure,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x => ENNReal.ofReal (spectralDensity H x)) s
  simpa [spectralDensity] using e

private def averageTest {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X → X} (he : MeasurePreserving e μ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + (Lp.compMeasurePreservingₗᵢ ℝ e he).toContinuousLinearMap)

private theorem averageTest_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X → X} (he : MeasurePreserving e μ μ) (v : Lp ℝ 2 μ) :
    ‖averageTest he v‖ ≤ ‖v‖ := by
  change ‖(1/2 : ℝ) • (v + Lp.compMeasurePreserving e he v)‖ ≤ _
  rw [norm_smul]
  have h := norm_add_le v (Lp.compMeasurePreserving e he v)
  rw [Lp.norm_compMeasurePreserving] at h
  norm_num
  linarith

private theorem averageTest_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X → X} (he : MeasurePreserving e μ μ) {v : Lp ℝ 2 μ} {a : X → ℝ}
    (hv : ⇑v =ᵐ[μ] a) :
    ⇑(averageTest he v) =ᵐ[μ] fun x => (a x + a (e x))/2 := by
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (v + Lp.compMeasurePreserving e he v),
    Lp.coeFn_add v (Lp.compMeasurePreserving e he v), Lp.coeFn_compMeasurePreserving v he,
    hv, hv.comp_tendsto he.quasiMeasurePreserving.tendsto_ae] with x h1 h2 h3 h4 h5
  change ((1/2 : ℝ) • (v + Lp.compMeasurePreserving e he v) : Lp ℝ 2 μ) x = _
  rw [h1, Pi.smul_apply, h2]
  change (1/2 : ℝ) * (v x + Lp.compMeasurePreserving e he v x) = _
  rw [h3]
  change (1/2 : ℝ) * (v x + v (e x)) = _
  rw [h4, show v (e x) = a (e x) from h5]
  ring

def symEvenTest (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  ((v p + v (-p.1,-p.2))/2 + (v p.swap + v (-p.2,-p.1))/2)/2

/-- Transfer the real, permutation-symmetric and jointly even part of a complex
representative to ordinary real-valued tests, at no cost in L² norm. -/
theorem exists_real_spectral_projection {H : ℝ}
    (F : Lp ℂ 2 ((spectralMeasure H).prod (spectralMeasure H))) :
    let μ := (spectralMeasure H).prod (spectralMeasure H)
    ∃ E : Lp ℝ 2 μ, ‖E‖ ≤ ‖F‖ ∧ ∀ (v : Lp ℝ 2 μ) (a : ℝ × ℝ → ℝ), ⇑v =ᵐ[μ] a →
      inner ℝ E v = ∫ p, (F p).re * symEvenTest a p ∂μ := by
  intro μ
  let neg := (spectral_neg_preserving H).prod (spectral_neg_preserving H)
  let swap : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  let A := (averageTest swap).comp (averageTest neg)
  let R := Complex.reCLM.compLp F
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound (by norm_num) fun v => by
    simpa only [A, ContinuousLinearMap.comp_apply, one_mul] using (averageTest_norm swap (averageTest neg v)).trans (averageTest_norm neg v)
  refine ⟨A.adjoint R, ?_, fun v a hv => ?_⟩
  · have h := A.adjoint.le_opNorm R
    rw [ContinuousLinearMap.adjoint.norm_map] at h
    have hR := Complex.reCLM.norm_compLp_le F
    rw [Complex.reCLM_norm, one_mul] at hR
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg R) hA)).trans hR
  · rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    have h := averageTest_ae swap (averageTest_ae neg hv)
    apply integral_congr_ae
    filter_upwards [h, Complex.reCLM.coeFn_compLp F] with p h1 h2
    change inner ℝ (Complex.reCLM.compLp F p) (averageTest swap (averageTest neg v) p) = _
    rw [h1, h2]
    exact mul_comm _ _

end WXZ
