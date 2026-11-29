import WXZ.BrownianModel

/-! One-step positive heat-semigroup tilt for the actual Brownian path law.
The history may be any nonnegative measurable function of the complete past. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WXZ.BrownianModel

def heatAverage (d : ℝ≥0) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, f (x+y) ∂gaussianReal 0 d

theorem heat_tilt_step (i : Fin 2) (s d : ℝ≥0) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ x, 1 ≤ f x) {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ x, f x ≤ C)
    (G : (Iic s → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, G (fun u => path i u ω) *
      (f (path i (s+d) ω) / heatAverage d f (path i s ω)) ∂law) =
      ∫⁻ ω, G (fun u => path i u ω) ∂law := by
  let past := fun (ω : Sample) (u : Iic s) => path i u ω
  let inc := fun ω => path i (s+d) ω - path i s ω
  let ν := gaussianReal 0 d
  have hvar : nndist ((s+d : ℝ≥0) : ℝ) (s : ℝ) = d := by
    apply NNReal.eq
    simp [coe_nndist]
  have hinc : HasLaw inc ν law := by
    have h := (path_isBrownian i).hasLaw_sub (s+d) s
    change HasLaw inc (gaussianReal 0 (nndist ((s+d : ℝ≥0) : ℝ) (s : ℝ))) law at h
    rw [hvar] at h
    exact h
  have hmp : Measurable past := Measurable.of_eval (fun u =>
    (measurable_path i).comp (measurable_const.prodMk measurable_id))
  have hi : IndepFun past inc law := ((path_isBrownian i).indepFun_shift s).symm.comp
    measurable_id (measurable_pi_apply d)
  have hpair := hi.hasLaw_prod (hasLaw_map hmp.aemeasurable) hinc
  let e := fun (p : Iic s → ℝ) => p ⟨s, mem_Iic.mpr le_rfl⟩
  have he : Measurable e := measurable_pi_apply _
  have hm : Measurable (heatAverage d f) := (hf.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  let F := fun w : (Iic s → ℝ) × ℝ => G w.1 * (f (e w.1 + w.2) / heatAverage d f (e w.1))
  have hF : Measurable F :=
    (hG.comp measurable_fst).mul ((hf.comp ((he.comp measurable_fst).add measurable_snd)).div
      (hm.comp (he.comp measurable_fst)))
  have hinner (p : Iic s → ℝ) : (∫⁻ y, F (p,y) ∂ν) = G p := by
    have hl : 1 ≤ heatAverage d f (e p) := by
      change 1 ≤ ∫⁻ y, f (e p+y) ∂ν
      simpa using lintegral_mono (μ := ν) (fun y => h0 (e p + y))
    have hu : heatAverage d f (e p) ≤ C := by
      change (∫⁻ y, f (e p+y) ∂ν) ≤ C
      simpa using lintegral_mono (μ := ν) (fun y => hb (e p + y))
    have hne : heatAverage d f (e p) ≠ 0 := (lt_of_lt_of_le zero_lt_one hl).ne'
    have hfin := ne_top_of_le_ne_top hC hu
    simp only [F, div_eq_mul_inv]
    have hf' : Measurable (fun y : ℝ => f (e p+y)) := hf.comp (measurable_const.add measurable_id)
    rw [lintegral_const_mul (G p) (f := fun y => f (e p+y) * (heatAverage d f (e p))⁻¹) (hf'.mul_const _),
      lintegral_mul_const _ hf']
    change G p * (heatAverage d f (e p) * (heatAverage d f (e p))⁻¹) = _
    rw [ENNReal.mul_inv_cancel hne hfin, mul_one]
  calc
    _ = ∫⁻ ω, F (past ω,inc ω) ∂law := by
      apply lintegral_congr
      intro ω
      simp [F, e, past, inc]
    _ = ∫⁻ w, F w ∂(law.map past).prod ν := hpair.lintegral_comp hF.aemeasurable
    _ = ∫⁻ p, G p ∂law.map past := by rw [lintegral_prod _ hF.aemeasurable]; simp_rw [hinner]
    _ = _ := (lintegral_map hG hmp).trans rfl

/-- The discrete multiplicative tilt has expectation exactly one on every
regular mesh, for bounded measurable tests bounded below by one. -/
theorem heat_tilt_grid (i : Fin 2) (d : ℝ≥0) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ x, 1 ≤ f x) {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ x, f x ≤ C) (n : ℕ) :
    (∫⁻ ω, ∏ k ∈ Finset.range n, f (path i (((k:ℝ≥0)+1)*d) ω) /
      heatAverage d f (path i ((k:ℝ≥0)*d) ω) ∂law) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s := (n:ℝ≥0)*d
    let τ := fun k : ℕ => (⟨min ((k:ℝ≥0)*d) s, mem_Iic.mpr (min_le_right _ _)⟩ : Iic s)
    let G := fun p : Iic s → ℝ => ∏ k ∈ Finset.range n, f (p (τ (k+1))) / heatAverage d f (p (τ k))
    have hm : Measurable (heatAverage d f) :=
      (hf.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
    have hG : Measurable G := Finset.measurable_prod _ (fun k _ =>
      (hf.comp (measurable_pi_apply _)).div (hm.comp (measurable_pi_apply _)))
    have hτ (k : ℕ) (hk : k ≤ n) : (τ k : ℝ≥0) = (k:ℝ≥0)*d :=
      min_eq_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (show 0 ≤ d from bot_le))
    have he (ω : Sample) : G (fun u => path i u ω) =
        ∏ k ∈ Finset.range n, f (path i (((k:ℝ≥0)+1)*d) ω) /
          heatAverage d f (path i ((k:ℝ≥0)*d) ω) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hkn := Finset.mem_range.mp hk
      simp [hτ k hkn.le, hτ (k+1) hkn]
    have h := heat_tilt_step i s d f hf h0 hC hb G hG
    simp_rw [he] at h
    simp_rw [Finset.prod_range_succ]
    simpa [s, add_mul] using h.trans ih

/-- The exponential weight from the discrete generator is bounded in mean
independently of both the step and the number of observations. -/
theorem heat_occupation_grid_bound (i : Fin 2) (d : ℝ≥0) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ x, 1 ≤ f x) {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ x, f x ≤ C) (n : ℕ) :
    (∫⁻ ω, ∏ k ∈ Finset.range n, f (path i ((k:ℝ≥0)*d) ω) /
      heatAverage d f (path i ((k:ℝ≥0)*d) ω) ∂law) ≤ C := by
  let x := fun (k : ℕ) (ω : Sample) => path i ((k:ℝ≥0)*d) ω
  let z := fun k ω => f (x k ω) / heatAverage d f (x k ω)
  let y := fun k ω => f (x (k+1) ω) / heatAverage d f (x k ω)
  have ht (ω : Sample) (k : ℕ) :
      (∏ j ∈ Finset.range k, z j ω) * f (x k ω) = f (x 0 ω) * ∏ j ∈ Finset.range k, y j ω := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.prod_range_succ]
      change (_ * (f (x k ω) / _)) * f (x (k+1) ω) = _ * (_ * (f (x (k+1) ω) / _))
      simp only [div_eq_mul_inv]
      calc
        _ = ((∏ j ∈ Finset.range k, z j ω) * f (x k ω)) *
            (f (x (k+1) ω) * (heatAverage d f (x k ω))⁻¹) := by ac_rfl
        _ = _ := by rw [ih]; ac_rfl
  have hpoint (ω) : (∏ k ∈ Finset.range n, z k ω) ≤ C * ∏ k ∈ Finset.range n, y k ω := by
    calc
      _ ≤ (∏ k ∈ Finset.range n, z k ω) * f (x n ω) := le_mul_of_one_le_right' (h0 _)
      _ = _ := ht ω n
      _ ≤ _ := mul_le_mul_left (hb _) _
  apply (lintegral_mono hpoint).trans
  rw [lintegral_const_mul' _ _ hC]
  have hy : (∫⁻ ω, ∏ k ∈ Finset.range n, y k ω ∂law) = 1 := by
    simpa only [y,x,Nat.cast_add,Nat.cast_one] using heat_tilt_grid i d f hf h0 hC hb n
  simp [hy]

end WXZ.BrownianModel
