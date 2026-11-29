import WXZ.HeatGenerator
import WXZ.OccupationRiemann

/-! Continuous-time Brownian occupation tests for the upper bound in Lemma 3.4. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WXZ.BrownianModel

/-- The local occupation test coming from the one-dimensional diffusion generator. -/
def generatorPotential (f : ℝ → ℝ) (x : ℝ) := -iteratedDeriv 2 f x / (2*f x)

/-- The positive test and its third derivative are bounded. The same constant
bounding the test controls the exponential moment at every elapsed time. -/
theorem continuous_heat_occupation_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {C M : ℝ}
    (h1 : ∀ x, 1 ≤ f x) (hC : ∀ x, f x ≤ C) (hM : ∀ x, |iteratedDeriv 3 f x| ≤ M)
    (i : Fin 2) (T : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (∫ s in 0..(T:ℝ), generatorPotential f (realPath i ω s))) ∂law)
      ≤ ENNReal.ofReal C := by
  have hC1 := (h1 0).trans (hC 0)
  by_cases hT0 : T = 0
  · simpa [hT0] using ENNReal.ofReal_le_ofReal hC1
  have hT : 0 < (T:ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_ne (bot_le) (Ne.symm hT0))
  have hV : Continuous (generatorPotential f) := (hf.continuous_iteratedDeriv 2 (by norm_num)).neg.div
    (continuous_const.mul hf.continuous) (fun x => mul_ne_zero (by norm_num) (zero_lt_one.trans_le (h1 x)).ne')
  obtain ⟨A,hA,hweight⟩ := exists_heat_weight_lower hf h1 hC hM
  let d := fun n : ℕ => T / (n:ℝ≥0)
  let X := fun n (k : ℕ) => path i ((k:ℝ≥0)*d n)
  let S := fun n ω => ∑ k ∈ Finset.range n, (d n:ℝ)*generatorPotential f (X n k ω)
  let Y := fun n ω => ENNReal.ofReal (Real.exp (S n ω - A*(T:ℝ)*Real.sqrt (d n)))
  have hX (n k) : Measurable (X n k) := (measurable_path i).comp (measurable_const.prodMk measurable_id)
  have hY (n) : Measurable (Y n) := by
    have hm : Measurable (S n) := Finset.measurable_sum _ fun k _ =>
      (hV.measurable.comp (hX n k)).const_mul _
    exact (hm.sub_const _).exp.ennreal_ofReal
  have hd (n) : (d n:ℝ) = (T:ℝ)/(n:ℝ) := by simp [d]
  have hdlim : Tendsto (fun n => (d n:ℝ)) atTop (𝓝 0) := by
    simpa only [hd] using tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)
  have hlim (ω : Sample) : Tendsto (fun n => Y n ω) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (∫ s in 0..(T:ℝ), generatorPotential f (realPath i ω s))))) := by
    have hp : Continuous (realPath i ω) := (continuous_brownian (ω (.inl i))).comp continuous_real_toNNReal
    have hsum : Tendsto (fun n => S n ω) atTop (𝓝 (∫ s in 0..(T:ℝ), generatorPotential f (realPath i ω s))) := by
      convert Occupation.regular_occupation_sum (hV.comp hp) hT using 1 <;> try rfl
      funext n
      apply Finset.sum_congr rfl
      intro k _
      have he : (((k:ℝ≥0)*d n : ℝ≥0):ℝ) = (k:ℝ)*((T:ℝ)/n) := by simp [hd]
      simp only [X, Function.comp_apply,realPath,← he,Real.toNNReal_coe,hd]
    have herr : Tendsto (fun n => A*(T:ℝ)*Real.sqrt (d n)) atTop (𝓝 0) := by
      simpa using (hdlim.sqrt.const_mul (A*(T:ℝ)))
    simpa only [Y, sub_zero,Function.comp_apply] using ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp (hsum.sub herr))
  have hbound (n : ℕ) (hn : 0 < n) : ∫⁻ ω, Y n ω ∂law ≤ ENNReal.ofReal C := by
    apply (lintegral_mono _).trans (heat_occupation_grid_bound i (d n) (fun x => ENNReal.ofReal (f x))
      hf.continuous.measurable.ennreal_ofReal (fun x => by simpa using ENNReal.ofReal_le_ofReal (h1 x))
      ENNReal.ofReal_ne_top (fun x => ENNReal.ofReal_le_ofReal (hC x)) n)
    intro ω
    have hprod := Finset.prod_le_prod (s := Finset.range n) (fun k _ => hweight (d n) (X n k ω))
    apply le_of_eq_of_le _ hprod
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    unfold Y
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnd : (n:ℝ)*(d n:ℝ) = T := by rw [hd]; field_simp
    change _ = S n ω - _
    congr 1
    rw [← hnd]
    ring
  calc
    _ = ∫⁻ ω, liminf (fun n => Y n ω) atTop ∂law := lintegral_congr (fun ω => (hlim ω).liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le hY
    _ ≤ _ := liminf_le_of_frequently_le' ((eventually_gt_atTop (0:ℕ)).mono hbound).frequently

/-- Smooth compactly supported nonnegative perturbations of one meet all the
regularity and boundedness assumptions of the continuous-time occupation estimate. -/
theorem smooth_occupation_exponential {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (hs : HasCompactSupport v)
    (hpos : ∀ x, 0 ≤ v x) {C : ℝ} (hC : ∀ x, 1+v x ≤ C) (i : Fin 2) (T : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (∫ s in 0..(T:ℝ),
      -iteratedDeriv 2 v (realPath i ω s) / (2*(1+v (realPath i ω s))))) ∂law) ≤ ENNReal.ofReal C := by
  have h3 : HasCompactSupport (iteratedDeriv 3 v) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hs.deriv.deriv.deriv
  obtain ⟨M,hM⟩ := h3.exists_bound_of_continuous (hv.continuous_iteratedDeriv' 3)
  simpa only [generatorPotential, iteratedDeriv_const_add (by decide : 0 < 2)] using
    continuous_heat_occupation_bound (f := fun x => 1+v x) (contDiff_const.add hv)
      (fun x => le_add_of_nonneg_right (hpos x)) hC
      (M := M) (fun x => by simpa only [Real.norm_eq_abs,iteratedDeriv_const_add (by decide : 0 < 3)] using hM x) i T

end WXZ.BrownianModel
