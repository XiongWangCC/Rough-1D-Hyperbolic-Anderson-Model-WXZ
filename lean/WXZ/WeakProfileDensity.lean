import ChenH1.Density

/-! Simultaneous approximation of a real weak Sobolev profile and its given weak derivative. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace WXZ

/-- The scalar coordinate on one-dimensional Euclidean space. -/
private def realCoordinate : ChenH1.Rd 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x default‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]

private theorem coordinate_deriv {ψ : ChenH1.Rd 1 → ℝ} (hψ : Differentiable ℝ ψ) (y : ℝ) :
    deriv (ψ ∘ realCoordinate.symm) y =
      fderiv ℝ ψ (realCoordinate.symm y) (realCoordinate.symm 1) := by
  exact ((hψ (realCoordinate.symm y)).hasFDerivAt.comp y
    (realCoordinate.symm.toContinuousLinearEquiv.hasFDerivAt)).hasDerivAt.deriv

private theorem coordinate_direction {ψ : ChenH1.Rd 1 → ℝ} (hψ : Differentiable ℝ ψ)
    (x v : ChenH1.Rd 1) :
    fderiv ℝ ψ x v = realCoordinate v * deriv (ψ ∘ realCoordinate.symm) (realCoordinate x) := by
  rw [coordinate_deriv hψ, realCoordinate.symm_apply_apply]
  have hv : realCoordinate v • realCoordinate.symm 1 = v := by
    apply realCoordinate.injective
    simp
  calc
    fderiv ℝ ψ x v = fderiv ℝ ψ x (realCoordinate v • realCoordinate.symm 1) := by rw [hv]
    _ = _ := by rw [map_smul, smul_eq_mul]

private theorem coordinate_grad {ψ : ChenH1.Rd 1 → ℝ} (hψ : Differentiable ℝ ψ) (y : ℝ) :
    realCoordinate (ChenH1.grad ψ (realCoordinate.symm y)) = deriv (ψ ∘ realCoordinate.symm) y := by
  rw [coordinate_deriv hψ, ← InnerProductSpace.toDual_symm_apply (x := realCoordinate.symm 1)]
  change _ = inner ℝ (ChenH1.grad ψ (realCoordinate.symm y)) (realCoordinate.symm 1)
  rw [← realCoordinate.inner_map_map, realCoordinate.apply_symm_apply, Real.inner_apply, mul_one]

/-- Every real `L²` profile with a prescribed `L²` weak derivative admits a single sequence
of smooth compactly supported profiles converging in `L²` together with their derivatives. -/
theorem weakH1_testApprox_real (g d : Lp ℝ 2 (volume : Measure ℝ))
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, g x * deriv ψ x) = -(∫ x, d x * ψ x)) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => deriv (φ n) x - d x) 2 volume) atTop (𝓝 0) := by
  let e := realCoordinate
  let G (z : ChenH1.Rd 1) := g (e z)
  let D (z : ChenH1.Rd 1) := e.symm (d (e z))
  have hg : MemLp G 2 volume := (Lp.memLp g).comp_measurePreserving e.measurePreserving
  have hd : MemLp D 2 volume := ((Lp.memLp d).comp_measurePreserving e.measurePreserving).continuousLinearMap_comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hchange (a : ℝ → ℝ) : (∫ z : ChenH1.Rd 1, a (e z)) = ∫ x, a x :=
    e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding a
  have hGD : ChenH1.HasWeakGradient G D := by
    intro ψ hψ v
    let φ := ψ ∘ e.symm
    have hφ : ContDiff ℝ ∞ φ := hψ.1.comp e.symm.toContinuousLinearEquiv.contDiff
    have hφc : HasCompactSupport φ := hψ.2.comp_homeomorph e.symm.toHomeomorph
    have hx (z : ChenH1.Rd 1) : G z * fderiv ℝ ψ z v = e v * (g (e z) * deriv φ (e z)) := by
      rw [coordinate_direction (hψ.1.differentiable (by simp))]
      change g (e z) * (e v * deriv φ (e z)) = _
      ring
    have hy (z : ChenH1.Rd 1) : inner ℝ (D z) v * ψ z = e v * (d (e z) * φ (e z)) := by
      rw [← e.inner_map_map, Real.inner_apply]
      simp [D, φ, mul_left_comm, mul_comm]
    simp_rw [hx, hy]
    rw [integral_const_mul, integral_const_mul, hchange (fun x => g x * deriv φ x),
      hchange (fun x => d x * φ x), hw φ hφ hφc, mul_neg]
  obtain ⟨ψ, hψ, hG, hD⟩ := ChenH1.h1TestDense 1 G D hg hd hGD
  refine ⟨fun n => ψ n ∘ e.symm, fun n =>
    ⟨(hψ n).1.comp e.symm.toContinuousLinearEquiv.contDiff,
      (hψ n).2.comp_homeomorph e.symm.toHomeomorph⟩, ?_, ?_⟩
  · apply hG.congr'
    filter_upwards with n
    let a (z : ChenH1.Rd 1) := ψ n z - G z
    have ha : AEStronglyMeasurable a volume := (hψ n).1.continuous.aestronglyMeasurable.sub hg.aestronglyMeasurable
    convert (eLpNorm_comp_measurePreserving (p := 2) ha e.symm.measurePreserving).symm using 1
    simp [a, G, Function.comp_def]
  · apply hD.congr'
    filter_upwards with n
    let b (z : ChenH1.Rd 1) := ChenH1.grad (ψ n) z - D z
    have hb : AEStronglyMeasurable b volume := (ChenH1.continuous_grad (hψ n)).aestronglyMeasurable.sub hd.aestronglyMeasurable
    have hb' : AEStronglyMeasurable (e ∘ b) volume := e.continuous.comp_aestronglyMeasurable hb
    calc
      eLpNorm b 2 volume = eLpNorm (e ∘ b) 2 volume := eLpNorm_congr_norm_ae hb hb'
        (.of_forall fun z => (e.norm_map (b z)).symm)
      _ = eLpNorm ((e ∘ b) ∘ e.symm) 2 volume :=
        (eLpNorm_comp_measurePreserving hb' e.symm.measurePreserving).symm
      _ = _ := by
        congr 1
        funext x
        simp [Function.comp_def, b, D, e, coordinate_grad ((hψ n).1.differentiable (by simp))]

end WXZ
