import WXZ.RealSpectralTensorPower
import WXZ.SmoothSpectrum
import WXZ.PhysicalSymmetricFourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform ordered-kernel estimates for white and Riesz noise. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace WXZ.SmoothKernel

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

private def dampedMajor (L : List ℝ) := (L.map fun ξ => 16*weight ξ).prod

/-- Exponential damping pays for each wave factor before the time simplex
is integrated. This keeps the base independent of the terminal time. -/
private theorem ordered_damped (L : List ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖orderedWave L t‖ ≤ exp (t/2)*dampedMajor L := by
  induction L generalizing t with
  | nil => simpa [orderedWave,dampedMajor] using one_le_exp (show 0 ≤ t/2 by positivity)
  | cons ξ L ih =>
    have hM : 0 ≤ dampedMajor L := List.prod_nonneg fun b hb => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
      positivity [weight_pos z]
    rw [orderedWave,posConvolution]
    rcases ht.eq_or_lt with rfl | hp
    · simp [dampedMajor] at hM ⊢
      exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (weight_pos ξ).le) (mul_nonneg (by positivity) hM)
    rw [indicator_of_mem (show t ∈ Ioi 0 from hp)]
    let M := 4*weight ξ*dampedMajor L*exp (t/4)
    have hM' : 0 ≤ M := by dsimp [M]; positivity [weight_pos ξ]
    apply (intervalIntegral.norm_integral_le_of_norm_le (g := fun s : ℝ => M*exp (s/4)) hp.le _
      (by apply Continuous.intervalIntegrable; fun_prop)).trans
    · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div exp (by norm_num : (4:ℝ)≠0),
        integral_exp,zero_div,exp_zero,smul_eq_mul]
      have he : exp (t/2) = exp (t/4)*exp (t/4) := by rw [← exp_add]; congr 1; ring
      rw [he]
      change M * (4*(exp (t/4)-1)) ≤ _ * (16*weight ξ*dampedMajor L)
      dsimp [M]
      nlinarith only [mul_nonneg (mul_nonneg (weight_pos ξ).le hM) (exp_pos (t/4)).le]
    · refine .of_forall fun s hs => ?_
      let r := t-s
      have hr : 0 ≤ r := sub_nonneg.mpr hs.2
      have hw := wave_le hr le_rfl ξ
      have hb : sqrt (1+r^2) ≤ 4*exp (r/4) := by
        have hg : sqrt (1+r^2) ≤ 1+r := by apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith
        linarith [add_one_le_exp (r/4)]
      have he : exp (s/2)*exp (r/4) = exp (t/4)*exp (s/4) := by
        rw [← exp_add,← exp_add]; congr 1; dsimp [r]; ring
      simp only [ContinuousLinearMap.mul_apply',norm_mul]
      refine (mul_le_mul (ih hs.1.le) (hw.trans (mul_le_mul_of_nonneg_right hb (weight_pos _).le))
        (norm_nonneg _) (mul_nonneg (exp_pos _).le hM)).trans_eq ?_
      dsimp [M]; linear_combination 4 * weight ξ * dampedMajor L * he

private theorem damped_energy {H : ℝ} (hl : 1/2 ≤ H) (hu : H<1) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ,
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (exp (-(2*t)))*orderedSpectralEnergy H n t) ≤
        ENNReal.ofReal (C^n) := by
  obtain ⟨C,hC,hb⟩ := shifted_energy hl hu
  refine ⟨16^2*C,by positivity,fun n => ?_⟩
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      orderedSpectralEnergy H n t ≤ ENNReal.ofReal (exp t * (16^2*C)^n) := by
    have hpoint (ξ : Fin n → ℝ) : ENNReal.ofReal (‖orderedSpectralKernel n t ξ‖^2) ≤
        ENNReal.ofReal (exp t * (16^2)^n) * chain ξ := by
      have h := ordered_damped (List.ofFn (cumulativeFrequency ξ)).reverse ht
      simp only [dampedMajor,List.map_reverse,List.prod_reverse,List.map_ofFn,List.prod_ofFn,
        Function.comp_def,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
      rw [chain, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _),Finset.prod_pow,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
      have he : exp (t/2)^2 = exp t := by rw [sq,← exp_add]; congr 1; ring
      rw [mul_pow,he,mul_pow,pow_right_comm (16:ℝ) n 2]; ring
    apply (lintegral_mono hpoint).trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul_right (chain_integral H C hb n) _).trans_eq
    rw [← ENNReal.ofReal_pow hC.le,← ENNReal.ofReal_mul (by positivity),mul_pow (16^2:ℝ) C,mul_assoc]
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (exp (-t)) * ENNReal.ofReal ((16^2*C)^n) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      apply (mul_le_mul_right (hbound t ht.le) _).trans_eq
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc,
        ← exp_add,show -(2*t)+t = -t by ring]
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_Ioi 0) (.of_forall fun _ => (exp_pos _).le),integral_exp_neg_Ioi]
      simp

end WXZ.SmoothKernel

namespace WXZ

/-- Homogeneous Gamma and factorial bounds for the physical ordered kernels
on the entire positive range of the one-dimensional model. -/
theorem physicalOrderedEnergy_bounds_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1) :
    ∃ K : ℝ, 0<K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ), 0≤t → ∀ x : ℝ,
      physicalOrderedEnergy H n t x < ⊤ ∧
      physicalOrderedEnergy H n t x ≤ ENNReal.ofReal (K^n*t^((2*H+2)*n)/Gamma ((2*H+2)*n+1)) ∧
      physicalOrderedEnergy H n t x ≤ ENNReal.ofReal (K^n*t^((2*H+2)*n)/(n.factorial:ℝ)^(2*H+2)) := by
  rcases lt_or_ge H (1/2) with h | h
  · exact physicalOrderedEnergy_gamma_factorial_bounds H hl h
  obtain ⟨C,hC,hd⟩ := SmoothKernel.damped_energy h hu
  obtain ⟨K,hK,hb⟩ := energy_gamma_factorial_bounds (b := 2*H+2) (by linarith) hC
    (orderedSpectralEnergy H) (fun n _ t ht => by simpa using orderedSpectralEnergy_dilate_pos (H := H) ht n 1)
    (fun n _ => hd n)
  refine ⟨K,hK,fun n hn t ht x => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [physicalOrderedEnergy_time_zero]; simp
  simpa only [physicalOrderedEnergy_eq] using hb n hn t ht

theorem physicalSymmetricEnergy_bounds_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1) :
    ∃ K : ℝ, 0<K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℝ), 0≤t → ∀ x : ℝ,
      physicalSymmetricEnergy H n t x < ⊤ ∧
      physicalSymmetricEnergy H n t x ≤ ENNReal.ofReal (K^n*t^((2*H+2)*n)/Gamma ((2*H+2)*n+1)) ∧
      physicalSymmetricEnergy H n t x ≤ ENNReal.ofReal (K^n*t^((2*H+2)*n)/(n.factorial:ℝ)^(2*H+2)) := by
  obtain ⟨K,hK,h⟩ := physicalOrderedEnergy_bounds_lt_one hl hu
  refine ⟨K,hK,fun n hn t ht x => ?_⟩
  have he : physicalSymmetricEnergy H n t x ≤ physicalOrderedEnergy H n t x := by
    rw [physicalSymmetricEnergy_eq,physicalOrderedEnergy_eq]; exact symmetrizedSpectralEnergy_le H n t
  obtain ⟨hf,hg,hb⟩ := h n hn t ht x
  exact ⟨he.trans_lt hf,he.trans hg,he.trans hb⟩

theorem mem_spectralTensorPower_of_lt_one {H : ℝ} (hu : H < 1) {n : ℕ}
    (f : KernelL2 (Fin n) (spectralMeasure H))
    (hf : ∀ᵐ ξ ∂Measure.pi (fun _ => spectralMeasure H), starRingEnd ℂ (f (-ξ)) = f ξ) :
    f ∈ spectralTensorPower H n := by
  let := spectralMeasure_temperate_lt_one hu
  let := spectralMeasure_finiteOnCompacts_lt_one hu
  exact mem_spectralTensorPower_of_temperate_hermitian f hf

end WXZ
