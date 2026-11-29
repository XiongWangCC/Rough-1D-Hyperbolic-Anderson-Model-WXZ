import WXZ.FiniteChaos
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Evaluation of a Bochner spectral moment through a jointly measurable
representative. Localization on finite-measure sets accommodates the infinite
spectral measure. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}

/-- The probability integral of a weighted joint representative gives the
spectral representative of the same Bochner integral, almost everywhere. -/
theorem weighted_spectral_marginal_ae (Z : Lp ℝ 2 P) (V : Lp (spectralSpace H) 2 P)
    (B : Ω × ℝ → ℂ) (hB : MemLp B 2 (P.prod (spectralMeasure H)))
    (hr : ∀ᵐ ω ∂P, (fun ξ => B (ω,ξ)) =ᵐ[spectralMeasure H] (V ω).val) :
    (fun ξ => ∫ ω, Z ω • B (ω,ξ) ∂P) =ᵐ[spectralMeasure H]
      (∫ ω, Z ω • V ω ∂P).val := by
  let μ := spectralMeasure H
  let f (ω : Ω) : Lp ℂ 2 μ := Z ω • (V ω).val
  have hi : Integrable (fun ω => Z ω • V ω) P :=
    memLp_one_iff_integrable.mp ((Lp.memLp Z).smul (Lp.memLp V))
  let L := (spectralSpace H).subtypeL
  have hf : Integrable f P := L.integrable_comp hi
  have he : (∫ ω, f ω ∂P) = (∫ ω, Z ω • V ω ∂P).val := L.integral_comp_comm hi
  rw [← he]
  have hloc (s : Set ℝ) (hs : MeasurableSet s) (hsf : μ s < ∞) :
      Integrable (fun p : Ω × ℝ => Z p.1 • B p) (P.prod (μ.restrict s)) := by
    let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hsf⟩
    exact memLp_one_iff_integrable.mp (((Lp.memLp Z).comp_fst (μ.restrict s)).smul
      (hB.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hsf
    exact (hloc s hs hsf).integral_prod_right
  · intro s hs hsf
    let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hsf⟩
    exact ((Lp.memLp (∫ ω, f ω ∂P)).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  · intro s hs hsf
    let d := indicatorConstLp (μ := μ) 2 hs hsf.ne (1 : ℂ)
    calc
      _ = ∫ ω, (∫ ξ in s, Z ω • B (ω,ξ) ∂μ) ∂P :=
        (integral_integral_swap (hloc s hs hsf)).symm
      _ = ∫ ω, inner ℂ d (f ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [hr] with ω hω
        rw [show inner ℂ d (f ω) = _ from L2.inner_indicatorConstLp_one hs hsf.ne _]
        apply integral_congr_ae
        apply ae_restrict_of_ae
        filter_upwards [hω, Lp.coeFn_smul (Z ω) (V ω).val] with ξ heξ hsξ
        exact (congrArg (Z ω • ·) heξ).trans hsξ.symm
      _ = _ := (integral_inner hf d).trans (L2.inner_indicatorConstLp_one hs hsf.ne _)

/-- The Wick test of a vector on the given noise can be evaluated in either
order, with one exceptional set of output frequencies for each direction and order. -/
theorem wick_marginal_ae (W : SpatialGaussianField H P) (h : spectralSpace H) (n : ℕ)
    (V : Lp (spectralSpace H) 2 P) (B : Ω × ℝ → ℂ)
    (hB : MemLp B 2 (P.prod (spectralMeasure H)))
    (hr : ∀ᵐ ω ∂P, (fun ξ => B (ω,ξ)) =ᵐ[spectralMeasure H] (V ω).val) :
    (fun ξ => ∫ ω, wickPower W h n ω • B (ω,ξ) ∂P) =ᵐ[spectralMeasure H]
      (∫ ω, wickPowerLp W h n ω • V ω ∂P).val := by
  refine Filter.EventuallyEq.trans ?_ (weighted_spectral_marginal_ae (wickPowerLp W h n) V B hB hr)
  filter_upwards with ξ
  apply integral_congr_ae
  filter_upwards [wickPowerLp_ae W h n] with ω hω
  rw [hω]

end WXZ
