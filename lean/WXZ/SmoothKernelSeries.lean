import WXZ.ChaosSolvabilityCriterion
import WXZ.SmoothVariational
import WXZ.PhysicalSymmetricFourier

/-! Summability of the symmetrized physical wave-kernel energies on the
white and Riesz branches. Bounds are uniform in space and on finite time strips. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace WXZ
namespace SmoothKernel

private def weight (ξ : ℝ) := (sqrt (1+ξ^2))⁻¹

private theorem weight_pos (ξ : ℝ) : 0 < weight ξ := by unfold weight; positivity

private theorem wave_le {r T : ℝ} (hr : 0 ≤ r) (hT : r ≤ T) (ξ : ℝ) :
    ‖((r*sinc (r*ξ):ℝ):ℂ)‖ ≤ sqrt (1+T^2)*weight ξ := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hsin : (r*ξ)*sinc (r*ξ) = sin (r*ξ) := by
    by_cases hz : r*ξ=0
    · simp [hz]
    · rw [sinc_of_ne_zero hz, ←mul_div_assoc, mul_comm (r*ξ), mul_div_cancel_right₀ _ hz]
  have h₁ := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (abs_sinc_le_one (r*ξ))
  have h₂ := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (abs_sin_le_one (r*ξ))
  rw [←hsin,sq_abs,mul_pow,mul_pow,one_pow] at h₂
  rw [sq_abs,one_pow] at h₁
  rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,sq_abs,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  nlinarith only [h₂,mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h₁),sq_le_sq₀ hr (hr.trans hT) |>.mpr hT]

private theorem shifted_energy {H : ℝ} (hl : 1/2 ≤ H) (hu : H<1) :
    ∃ C : ℝ, 0<C ∧ ∀ b : ℝ,
      (∫⁻ ξ, ENNReal.ofReal ((weight (b+ξ))^2) ∂spectralMeasure H) ≤ ENNReal.ofReal C := by
  let C := 1+2*(∫ ξ : ℝ, |ξ|^(1-2*H)/(1+ξ^2))+(2*π)⁻¹*(∫ ξ : ℝ, (1+ξ^2)⁻¹)
  have hn : 0 ≤ ∫ ξ : ℝ, |ξ|^(1-2*H)/(1+ξ^2) := integral_nonneg fun _ => by positivity
  have hn' : 0 ≤ ∫ ξ : ℝ, (1+ξ^2)⁻¹ := integral_nonneg fun _ => by positivity
  refine ⟨C,by dsimp [C]; positivity,fun b => ?_⟩
  let F := fun ξ : ℝ => (weight (b+ξ):ℂ)
  have he (ξ : ℝ) : ‖F ξ‖^2 = (1+(b+ξ)^2)⁻¹ := by
    dsimp [F,weight]; rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt (by positivity)]
  have hf (ξ : ℝ) : ‖F ξ‖ ≤ 1 := by
    change ‖(↑(weight (b+ξ)):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos _).le,weight]
    apply inv_le_one_of_one_le₀
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (b+ξ)]
  obtain ⟨hm,hb⟩ := smooth_bounded_multiplier_energy hl hu
    (show Measurable F by dsimp [F,weight]; fun_prop) hf (by
      simp_rw [he]; exact integrable_inv_one_add_sq.comp_add_left b)
  have hw (ξ : ℝ) : (weight (b+ξ))^2 = ‖F ξ‖^2 := by simp [F,Real.norm_eq_abs]
  simp_rw [hw]
  rw [← ofReal_integral_eq_lintegral_ofReal (hm.integrable_norm_pow (by decide))
    (.of_forall fun ξ => sq_nonneg ‖F ξ‖)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [he] at hb
  rw [integral_add_left_eq_self (μ := volume) (fun ξ : ℝ => (1+ξ^2)⁻¹) b] at hb
  dsimp [C]; simp_rw [he]; linarith

private def major (T : ℝ) (L : List ℝ) := (L.map fun ξ => sqrt (1+T^2)*weight ξ).prod

private theorem ordered_bound (T : ℝ) (L : List ℝ) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ‖orderedWave L t‖ ≤ (major T L/(L.length.factorial:ℝ))*t^L.length := by
  induction L generalizing t with
  | nil => simp [orderedWave,major]
  | cons ξ tail ih =>
    let n := tail.length
    let B := sqrt (1+T^2)*weight ξ
    have hB : 0 ≤ B := mul_nonneg (sqrt_nonneg _) (weight_pos _).le
    have hm : 0 ≤ major T tail := List.prod_nonneg fun b hb => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
      exact mul_nonneg (sqrt_nonneg _) (weight_pos _).le
    rw [orderedWave,posConvolution]
    rcases ht.eq_or_lt with rfl | hp
    · simp
    rw [indicator_of_mem (show t ∈ Ioi 0 from hp)]
    let D := major T tail/(n.factorial:ℝ)*B
    apply (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => D*s^n) hp.le _
      ((continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _)).trans_eq
    · rw [intervalIntegral.integral_const_mul,integral_pow]
      simp only [List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        zero_pow (Nat.succ_ne_zero _),sub_zero]
      change D*(t^(n+1)/((n:ℝ)+1)) = (B*major T tail/(((n:ℝ)+1)*(n.factorial:ℝ)))*t^(n+1)
      dsimp [D]; field_simp
    · refine .of_forall fun s hs => ?_
      simp only [ContinuousLinearMap.mul_apply',norm_mul]
      exact (mul_le_mul (ih hs.1.le (hs.2.trans hT))
        (wave_le (sub_nonneg.mpr hs.2) (show t-s ≤ T by linarith [hs.1]) ξ) (norm_nonneg _)
        (mul_nonneg (div_nonneg hm (by positivity)) (pow_nonneg hs.1.le _))).trans_eq (by dsimp [D,n]; ring)

private def chain {n : ℕ} (ξ : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ j, ENNReal.ofReal ((weight (cumulativeFrequency ξ j))^2)

private theorem chain_meas (n : ℕ) : Measurable (chain (n := n)) := by
  unfold chain weight
  apply Finset.measurable_prod
  intro j _
  have hm := (cumulativeFrequency_measurePreserving n).measurable
  fun_prop

private theorem chain_snoc {n : ℕ} (ξ : Fin n → ℝ) (z : ℝ) :
    chain (Fin.snoc ξ z) = chain ξ * ENNReal.ofReal ((weight ((∑ i, ξ i)+z))^2) := by
  rw [chain,Fin.prod_univ_castSucc]
  have init (i : Fin n) : cumulativeFrequency (Fin.snoc ξ z) i.castSucc = cumulativeFrequency ξ i := by
    simp [cumulativeFrequency_apply,Fin.sum_univ_castSucc,not_le.mpr i.castSucc_lt_last]
  have last : cumulativeFrequency (Fin.snoc ξ z) (Fin.last n) = (∑ i, ξ i)+z := by
    simp [cumulativeFrequency_apply,Fin.sum_univ_castSucc,Fin.le_last]
  simp only [init,last,chain]

private theorem chain_integral (H C : ℝ)
    (hb : ∀ b : ℝ, (∫⁻ ξ, ENNReal.ofReal ((weight (b+ξ))^2) ∂spectralMeasure H) ≤ ENNReal.ofReal C)
    (n : ℕ) :
    (∫⁻ ξ : Fin n → ℝ, chain ξ ∂Measure.pi (fun _ => spectralMeasure H)) ≤ (ENNReal.ofReal C)^n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    let μ := spectralMeasure H
    let ν := Measure.pi (fun _ : Fin n => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)).symm
    rw [← mp.lintegral_comp_emb e.symm.measurableEmbedding]
    change (∫⁻ p, (chain ∘ e.symm) p ∂μ.prod ν) ≤ _
    rw [lintegral_prod_symm _ ((chain_meas _).comp e.symm.measurable).aemeasurable]
    calc
      _ = ∫⁻ ξ : Fin n → ℝ, ∫⁻ z, chain ξ * ENNReal.ofReal ((weight ((∑ i, ξ i)+z))^2) ∂μ ∂ν := by
        apply lintegral_congr; intro ξ; apply lintegral_congr; intro z
        simpa [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_last'] using chain_snoc ξ z
      _ ≤ ∫⁻ ξ : Fin n → ℝ, chain ξ * ENNReal.ofReal C ∂ν := by
        apply lintegral_mono; intro ξ
        dsimp only
        rw [lintegral_const_mul' _ _ (by unfold chain; rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]; exact ENNReal.ofReal_ne_top)]
        exact mul_le_mul_right (hb _) _
      _ ≤ _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,pow_succ]
        exact mul_le_mul_left ih _


/-- On every bounded time interval the ordered and the physical symmetric
energies have a common factorial-squared bound, uniformly in the spatial
point. The order-zero energy is included. -/
theorem smooth_kernel_factorial_bound {H T : ℝ} (hl : 1/2 ≤ H) (hu : H<1) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ T → ∀ x : ℝ,
      physicalSymmetricEnergy H n t x ≤ orderedSpectralEnergy H n t ∧
      orderedSpectralEnergy H n t ≤ ENNReal.ofReal (K^n/(n.factorial:ℝ)^2) := by
  obtain ⟨C,hC,hb⟩ := shifted_energy hl hu
  let A := sqrt (1+T^2)*T
  have hA : 0 ≤ A := mul_nonneg (sqrt_nonneg _) hT
  refine ⟨A^2*C,by positivity,fun n t ht htT x => ⟨?_,?_⟩⟩
  · rw [physicalSymmetricEnergy_eq]; exact symmetrizedSpectralEnergy_le H n t
  let D := A^n/(n.factorial:ℝ)
  have hD : 0 ≤ D := div_nonneg (pow_nonneg hA _) (by positivity)
  have hpoint (ξ : Fin n → ℝ) : ENNReal.ofReal (‖orderedSpectralKernel n t ξ‖^2) ≤
      ENNReal.ofReal (D^2) * chain ξ := by
    let W := ∏ j, weight (cumulativeFrequency ξ j)
    have hw : 0 ≤ W := Finset.prod_nonneg fun i _ => (weight_pos _).le
    have h := ordered_bound T (List.ofFn (cumulativeFrequency ξ)).reverse ht htT
    simp only [major,List.map_reverse,List.prod_reverse,List.length_reverse,List.length_ofFn,
      List.map_ofFn,List.prod_ofFn,Function.comp_def,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] at h
    have hnorm : ‖orderedSpectralKernel n t ξ‖ ≤ D*W := by
      refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htT n)
        (div_nonneg (mul_nonneg (pow_nonneg (sqrt_nonneg _) _) hw) (by positivity))).trans_eq ?_)
      dsimp [D,A,W]; rw [mul_pow]; ring
    have he : chain ξ = ENNReal.ofReal (W^2) := by
      rw [chain,← ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _),Finset.prod_pow]
    rw [he,← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ _))
  apply (lintegral_mono hpoint).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right (chain_integral H C hb n) _).trans_eq
  rw [← ENNReal.ofReal_pow hC.le,← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  change (A^n/(n.factorial:ℝ))^2 * C^n = (A^2*C)^n/(n.factorial:ℝ)^2
  rw [div_pow,mul_pow (A^2) C,←pow_mul,←pow_mul,Nat.mul_comm n 2]; ring

/-- The deterministic series in Proposition 1.4 is finite for every
white or Riesz parameter, including on the global horizon. -/
theorem smooth_physicalChaosCondition {H : ℝ} (hl : 1/2 ≤ H) (hu : H<1) (T : ℝ≥0∞) :
    PhysicalChaosCondition H T := by
  intro t x _
  obtain ⟨K,hK,h⟩ := smooth_kernel_factorial_bound hl hu t.2
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial K)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hs.tsum_ofReal_lt_top
  obtain ⟨h₁,h₂⟩ := h (n+1) t.2 le_rfl x
  apply (mul_le_mul_right (h₁.trans h₂) _).trans_eq
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp

/-- Across the complete H < 1 range, the paper's deterministic chaos
criterion holds on a positive horizon exactly above the rough threshold. -/
theorem physicalChaosCondition_iff_lt_one {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hu : H<1) {T : ℝ≥0∞} (hT : 0<T) : PhysicalChaosCondition H T ↔ -(1/4:ℝ)<H := by
  refine ⟨fun h => h.above_threshold hT,fun hl => ?_⟩
  rcases lt_or_ge H (1/2) with h | h
  · exact physicalChaosCondition_of_above_threshold W hl h T
  · exact smooth_physicalChaosCondition h hu T

end SmoothKernel
end WXZ
