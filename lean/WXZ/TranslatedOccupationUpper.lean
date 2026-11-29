import WXZ.TranslatedTestCover
import WXZ.BrownianRange

/-! Upper probability bounds for occupation tests with unrestricted real centers. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
namespace WXZ.BrownianModel

private theorem translated_test_continuous {m : ℕ} {v : Fin m → ℝ → ℝ}
    (hv : ∀ j, ContDiff ℝ 3 (v j)) (hp : ∀ j x, 0 ≤ v j x) (a : Fin m → ℝ) :
    Continuous (generatorPotential (fun x => 1 + translatedProfile v a x)) := by
  let f := fun x => 1 + translatedProfile v a x
  have hf : ContDiff ℝ 3 f := contDiff_const.add (translatedProfile_smooth hv a)
  exact (hf.continuous_iteratedDeriv 2 (by norm_num)).neg.div
    (continuous_const.mul hf.continuous) (fun x => mul_ne_zero (by norm_num) (by
      have h : 0 ≤ translatedProfile v a x := Finset.sum_nonneg (fun j _ => hp j _)
      dsimp [f]; linarith))

private theorem occupationTest_compare {V W : ℝ → ℝ} (hV : Continuous V) (hW : Continuous W)
    (i : Fin 2) {T : ℝ≥0} (hT : 0 < T) (ω : Sample) {ε : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) (T:ℝ), V (realPath i ω s) ≤ W (realPath i ω s) + ε) :
    occupationTest V i T ω ≤ occupationTest W i T ω + ε := by
  have hc : Continuous (realPath i ω) := (continuous_brownian (ω (.inl i))).comp continuous_real_toNNReal
  have h1 := hV.comp hc
  have h2 := hW.comp hc
  have hg := intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg (h1.intervalIntegrable ..)
    ((h2.add continuous_const).intervalIntegrable ..) h
  simp only [Pi.add_apply] at hg
  rw [intervalIntegral.integral_add (h2.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hg
  rw [occupationTest_time hV.measurable, occupationTest_time hW.measurable]
  apply (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr T.coe_nonneg)).trans_eq
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_pos.mpr hT).ne', one_mul]
  rfl

/-- Scanning all real translation centers incurs a polynomial prefactor on the
quadratic range window and a superexponentially small escape probability. -/
theorem translated_occupation_superlevel {m : ℕ} {v : Fin m → ℝ → ℝ}
    (hv : ∀ j, ContDiff ℝ 3 (v j)) (hs : ∀ j, HasCompactSupport (v j))
    (hp : ∀ j x, 0 ≤ v j x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Fin 2) (T : ℝ≥0), 0 < T → ∀ z : ℝ,
      law {ω | ∃ a : Fin m → ℝ, z ≤ occupationTest
        (generatorPotential (fun x => 1+translatedProfile v a x)) i T ω} ≤
        ENNReal.ofReal (2*Real.exp (-(T:ℝ)^3/2) +
          K*(1+(T:ℝ)^2)^m*Real.exp (-(T:ℝ)*(z-ε))) := by
  classical
  obtain ⟨D,hD,hnet⟩ := translated_generator_cover hv hs hp hε
  choose M hM using fun j => (hs j).exists_bound_of_continuous (hv j).continuous
  let C := 1+∑ j, M j
  have hC : 0 ≤ C := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (norm_nonneg _).trans (hM j 0))
    dsimp [C]; linarith
  refine ⟨D*C,mul_nonneg hD hC,fun i T hT z => ?_⟩
  obtain ⟨J,hcard,hcov⟩ := hnet ((T:ℝ)^2) (sq_nonneg _)
  let V := fun a x => generatorPotential (fun y => 1+translatedProfile v a y) x
  let E := {ω | ∃ s ≤ T, (T:ℝ)^2 < |path i s ω|}
  let G := ⋃ b ∈ J, {ω | z-ε ≤ occupationTest (V b) i T ω}
  have hsub : {ω | ∃ a, z ≤ occupationTest (V a) i T ω} ⊆ E ∪ G := by
    rintro ω ⟨a,ha⟩
    by_cases he : ω ∈ E
    · exact Or.inl he
    · obtain ⟨b,hb,hab⟩ := hcov a
      apply Or.inr
      refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
      have h := occupationTest_compare (translated_test_continuous hv hp a)
        (translated_test_continuous hv hp b) i hT ω (ε := ε) (by
          intro s hst
          have hr : |realPath i ω s| ≤ (T:ℝ)^2 := le_of_not_gt (fun hn =>
            he ⟨s.toNNReal, (Real.toNNReal_le_iff_le_coe).mpr hst.2, hn⟩)
          exact sub_le_iff_le_add'.mp (le_abs_self _ |>.trans (hab _ hr)))
      change z-ε ≤ occupationTest (V b) i T ω
      change occupationTest (V a) i T ω ≤ occupationTest (V b) i T ω + ε at h
      linarith
  have hfin := finite_occupation_generator_superlevel J (translatedProfile v)
    (fun a _ => translatedProfile_smooth hv a) (fun a _ => translatedProfile_compact hs a)
    (fun a _ x => Finset.sum_nonneg (fun j _ => hp j _))
    (C := C) (fun a _ x => add_le_add_right (Finset.sum_le_sum (fun j _ =>
      (le_abs_self _).trans (hM j (x-a j)))) 1) i hT (z-ε)
  apply (measure_mono hsub).trans ((measure_union_le E G).trans _)
  apply (add_le_add (path_range_quadratic i hT) hfin).trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add_right
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring)

private theorem eventual_polynomial_exp (K : ℝ) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, K*(1+t^2)^m ≤ Real.exp (d*t) := by
  let L := |K| *2^m+1
  have hL : 0 < L := by dsimp [L]; positivity
  have ho := (isLittleO_pow_exp_pos_mul_atTop (2*m) hd).bound (inv_pos.mpr hL)
  filter_upwards [ho,eventually_ge_atTop (1:ℝ)] with t h ht
  have ht0 := zero_le_one.trans ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0 _), abs_of_pos (Real.exp_pos _)] at h
  have hsq : 1 ≤ t^2 := one_le_pow₀ ht
  calc
    K*(1+t^2)^m ≤ |K| *(2*t^2)^m := mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (abs_nonneg _)
    _ ≤ L*t^(2*m) := by
      rw [mul_pow, pow_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (by positivity)
    _ ≤ _ := by
      apply (le_inv_mul_iff₀ hL).mp
      exact h

/-- At the real-time large-deviation speed the polynomial number of centers and
the path escape term have no effect on the exponent. -/
theorem translated_occupation_rate {m : ℕ} {v : Fin m → ℝ → ℝ}
    (hv : ∀ j, ContDiff ℝ 3 (v j)) (hs : ∀ j, HasCompactSupport (v j))
    (hp : ∀ j x, 0 ≤ v j x) (i : Fin 2) (z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, law.real {ω | ∃ a : Fin m → ℝ, z ≤ occupationTest
      (generatorPotential (fun x => 1+translatedProfile v a x)) i t.toNNReal ω} ≤
        Real.exp ((-z+δ)*t) := by
  let d := δ/3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨K,hK,h⟩ := translated_occupation_superlevel hv hs hp hd
  filter_upwards [eventual_polynomial_exp K m hd, eventual_polynomial_exp 2 0 hd,
    eventually_ge_atTop (max 2 (2*|z|):ℝ)] with t hpoly htwo ht
  simp only [pow_zero, mul_one] at htwo
  have ht2 := (le_max_left ..).trans ht
  have ht0 : 0 < t := by linarith
  have hsq : 2*z ≤ t^2 := by
    nlinarith [(le_max_right ..).trans ht,le_abs_self z,
    mul_nonneg ht0.le (show 0 ≤ t-1 from by linarith)]
  have htail : -t^3/2 ≤ -z*t := by nlinarith only [mul_le_mul_of_nonneg_right hsq ht0.le]
  have hh := h i t.toNNReal (Real.toNNReal_pos.mpr ht0) z
  rw [Real.coe_toNNReal _ ht0.le] at hh
  apply (ENNReal.toReal_mono (by finiteness) hh).trans
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hfirst := mul_le_mul htwo (Real.exp_le_exp.mpr htail) (Real.exp_pos _).le (Real.exp_pos _).le
  have hsecond := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(t)*(z-d))).le
  rw [← Real.exp_add] at hfirst hsecond
  let A := Real.exp ((-z+2*d)*t)
  have hA1 : 2*Real.exp (-t^3/2) ≤ A := hfirst.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hd.le ht0.le]))
  have hA2 : K*(1+t^2)^m*Real.exp (-t*(z-d)) ≤ A := hsecond.trans_eq (by dsimp [A]; congr 1; ring)
  calc
    _ ≤ 2*A := by linarith only [hA1,hA2]
    _ ≤ Real.exp (d*t)*A := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by dsimp [A]; rw [← Real.exp_add]; congr 1; dsimp [d]; ring

end WXZ.BrownianModel
