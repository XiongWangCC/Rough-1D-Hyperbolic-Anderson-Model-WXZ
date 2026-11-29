import WXZ.SmoothFrequencyWeight
import WXZ.PermutationFrequencyGroups

/-! Weighted spatial integrals of the first-coordinate groups. Translating the
distinguished coordinate outward by 1/n absorbs the regularization of its power. -/
noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace WXZ.BrownianModel

variable {n : ℕ} [NeZero n]
def frequencyWeight (a : ℝ) (ξ : Fin n → ℝ) := ∏ k, |ξ k|^(2*a)
private def rest (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) :=
  ∏ k ∈ univ.erase j, |ξ k|^(2*a)

omit [NeZero n] in
private theorem weight_eq (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) :
    frequencyWeight a ξ = rest a j ξ * |ξ j|^(2*a) :=
  (prod_erase_mul _ _ (mem_univ j)).symm

omit [NeZero n] in
private theorem rest_shift (a : ℝ) (j : Fin n) (δ : ℝ) (ξ : Fin n → ℝ) :
    rest a j (shiftFrequency j δ ξ) = rest a j ξ := by
  apply prod_congr rfl
  intro k hk
  simp [shiftFrequency,(mem_erase.1 hk).1]

private def base (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) := frequencyWeight a ξ * realGroup j ξ ^ 2
private def smooth (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) :=
  rest a j ξ * (|ξ j| + (n:ℝ)⁻¹)^(2*a) * realGroup j ξ ^ 2

omit [NeZero n] in
private theorem weight_nonneg (a : ℝ) (ξ : Fin n → ℝ) : 0 ≤ frequencyWeight a ξ :=
  prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
omit [NeZero n] in
private theorem rest_nonneg (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) : 0 ≤ rest a j ξ :=
  prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

private theorem base_nonneg (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) : 0 ≤ base a j ξ :=
  mul_nonneg (weight_nonneg ..) (sq_nonneg _)

private theorem smooth_nonneg (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) : 0 ≤ smooth a j ξ :=
  mul_nonneg (mul_nonneg (rest_nonneg ..) (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)

private theorem base_measurable (a : ℝ) (j : Fin n) : Measurable (base a j) := by
  unfold base frequencyWeight realGroup
  apply Measurable.mul (Finset.measurable_prod _ fun k _ => ((continuous_abs.measurable.comp (measurable_pi_apply k)).pow_const _))
  apply Measurable.pow_const
  apply Finset.measurable_sum
  intro σ _
  apply Finset.measurable_prod
  intro k _
  have hm : Measurable (fun ξ : Fin n → ℝ => cumulativeFrequency (ξ ∘ σ) k) :=
    (measurable_pi_apply k).comp ((cumulativeFrequency (n := n)).continuous_of_finiteDimensional.measurable.comp
      (Measurable.of_eval fun l => measurable_pi_apply (σ l)))
  exact (measurable_const.add (hm.pow_const 2)).inv

private theorem smooth_measurable (a : ℝ) (j : Fin n) : Measurable (smooth a j) := by
  unfold smooth realGroup rest
  apply Measurable.mul
  · exact (Finset.measurable_prod _ fun k _ => ((continuous_abs.measurable.comp (measurable_pi_apply k)).pow_const _)).mul
      (by fun_prop)
  · apply Measurable.pow_const
    apply Finset.measurable_sum
    intro σ _
    apply Finset.measurable_prod
    intro k _
    have hm : Measurable (fun ξ : Fin n → ℝ => cumulativeFrequency (ξ ∘ σ) k) :=
      (measurable_pi_apply k).comp ((cumulativeFrequency (n := n)).continuous_of_finiteDimensional.measurable.comp
        (Measurable.of_eval fun l => measurable_pi_apply (σ l)))
    exact (measurable_const.add (hm.pow_const 2)).inv

private theorem smooth_bound (a : ℝ) (j : Fin n) (ξ : Fin n → ℝ) :
    smooth a j ξ ≤ (Real.exp 2)^2 * (base a j (shiftFrequency j (n:ℝ)⁻¹ ξ) +
      base a j (shiftFrequency j (-(n:ℝ)⁻¹) ξ)) := by
  let r := (n:ℝ)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h {δ : ℝ} (hd : |δ| = r) (hx : |ξ j + δ| = |ξ j| + r) :
      smooth a j ξ ≤ (Real.exp 2)^2 * base a j (shiftFrequency j δ ξ) := by
    have hG := pow_le_pow_left₀ (realGroup_nonneg j ξ) (realGroup_unit_shift j ξ hd) 2
    rw [mul_pow] at hG
    rw [smooth,base,weight_eq a j,rest_shift]
    have hξ : shiftFrequency j δ ξ j = ξ j + δ := by simp [shiftFrequency]
    rw [hξ,hx]
    exact (mul_le_mul_of_nonneg_left hG (mul_nonneg (rest_nonneg ..) (Real.rpow_nonneg (by positivity) _))).trans_eq (by ring)
  rcases le_total 0 (ξ j) with hx | hx
  · exact (h (δ := r) (abs_of_nonneg hr) (by rw [abs_of_nonneg hx, abs_of_nonneg (add_nonneg hx hr)])).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (base_nonneg ..)) (sq_nonneg _))
  · exact (h (δ := -r) (by simp [abs_of_nonneg hr]) (by rw [abs_of_nonpos hx, abs_of_nonpos (by linarith)]; ring)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (base_nonneg ..)) (sq_nonneg _))

private theorem smooth_integral (a : ℝ) (j : Fin n) (hi : Integrable (base a j)) :
    Integrable (smooth a j) ∧ (∫ ξ, smooth a j ξ) ≤ (2 * (Real.exp 2)^2) * ∫ ξ, base a j ξ := by
  let r := (n:ℝ)⁻¹
  have ht (δ : ℝ) : Integrable (fun ξ => base a j (shiftFrequency j δ ξ)) :=
    (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (Pi.single j δ : Fin n → ℝ)).integrable_comp_of_integrable (g := base a j) hi
  have hB := ((ht r).add (ht (-r))).const_mul ((Real.exp 2)^2)
  have hI : Integrable (smooth a j) := hB.mono_nonneg (smooth_measurable a j).aestronglyMeasurable
    (.of_forall (smooth_nonneg a j)) (.of_forall (smooth_bound a j))
  refine ⟨hI,(integral_mono hI hB (smooth_bound a j)).trans_eq ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (ht r) (ht (-r))]
  simp only [shiftFrequency,integral_add_right_eq_self]
  ring

/-- Splitting both shifted coordinate weights costs only a power of 1+n|ω|. -/
private theorem split_power {a : ℝ} (ha : 0 ≤ a) (x ω : ℝ) :
    |x|^(2*a) ≤ (1+(n:ℝ)*|ω|)^a * (|x+ω|+(n:ℝ)⁻¹)^a * (|x-ω|+(n:ℝ)⁻¹)^a := by
  let r := (n:ℝ)⁻¹
  have hn : (0:ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hr : 0 ≤ r := inv_nonneg.2 hn.le
  let u := |x+ω|+r
  let v := |x-ω|+r
  have h1 : |x| ≤ max u v := by
    have h := abs_add_le (x+ω) (x-ω)
    rw [show x+ω+(x-ω)=2*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith [le_max_left u v,le_max_right u v]
  have h2 : |x| ≤ min u v + |ω| := by
    have hu := abs_add_le (x+ω) (-ω)
    have hv := abs_add_le (x-ω) ω
    rw [show x+ω+ -ω = x by ring,abs_neg] at hu
    rw [sub_add_cancel] at hv
    rcases le_total u v with hh|hh <;> simp only [min_eq_left hh,min_eq_right hh] <;> dsimp [u,v] at * <;> linarith
  have h3 : |ω| ≤ (n:ℝ)*|ω| *min u v := by
    have hmin : r ≤ min u v := le_min (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have he : (n:ℝ)*|ω| *r = |ω| := by dsimp [r]; field_simp
    exact he.symm.le.trans (mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ (n:ℝ)*|ω|))
  have hh : |x|^2 ≤ (1+(n:ℝ)*|ω|)*u*v := by
    have h := mul_le_mul h1 (show |x| ≤ (1+(n:ℝ)*|ω|)*min u v by nlinarith) (abs_nonneg _) ((abs_nonneg _).trans h1)
    rw [show max u v * ((1+(n:ℝ)*|ω|)*min u v) = (1+(n:ℝ)*|ω|)*(min u v * max u v) by ring, min_mul_max] at h
    linarith
  have hu : 0 ≤ u := add_nonneg (abs_nonneg _) hr
  have hv : 0 ≤ v := add_nonneg (abs_nonneg _) hr
  have he := Real.rpow_le_rpow (sq_nonneg _) hh ha
  rwa [← Real.rpow_natCast_mul (abs_nonneg _),Real.mul_rpow (mul_nonneg (by positivity) hu) hv,
    Real.mul_rpow (by positivity) hu] at he

private def groupEnergy (a : ℝ) (j : Fin n) (ω : ℝ) (ξ : Fin n → ℝ) :=
  frequencyWeight a ξ * ‖complexGroup j ω ξ‖^2

private theorem shift_bound {a : ℝ} (ha : 0 ≤ a) (j : Fin n) (ω : ℝ) (ξ : Fin n → ℝ) :
    groupEnergy a j ω ξ ≤ (1+(n:ℝ)*|ω|)^a / 2 *
      (smooth a j (shiftFrequency j ω ξ) + smooth a j (shiftFrequency j (-ω) ξ)) := by
  let p := shiftFrequency j ω ξ
  let m := shiftFrequency j (-ω) ξ
  let u := |ξ j+ω|+(n:ℝ)⁻¹
  let v := |ξ j-ω|+(n:ℝ)⁻¹
  let K := (1+(n:ℝ)*|ω|)^a
  have hp : smooth a j p = rest a j ξ * (u^a * realGroup j p)^2 := by
    dsimp only [smooth, p, u]
    rw [rest_shift,show shiftFrequency j ω ξ j = ξ j+ω by simp [shiftFrequency],
      mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ |ξ j+ω|+(n:ℝ)⁻¹) a 2]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm (2:ℝ) a]
    ring
  have hm : smooth a j m = rest a j ξ * (v^a * realGroup j m)^2 := by
    dsimp only [smooth, m, v]
    rw [rest_shift,show shiftFrequency j (-ω) ξ j = ξ j-ω by simp [shiftFrequency,sub_eq_add_neg],
      mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ |ξ j-ω|+(n:ℝ)⁻¹) a 2]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm (2:ℝ) a]
    ring
  have h := mul_le_mul (split_power (n := n) ha (ξ j) ω) (complexGroup_sq_le j ω ξ)
    (sq_nonneg _) (by positivity)
  have h' := mul_le_mul_of_nonneg_left h (rest_nonneg a j ξ)
  change rest a j ξ * (|ξ j|^(2*a)*‖complexGroup j ω ξ‖^2) ≤
    rest a j ξ * ((K*u^a*v^a)*(realGroup j p * realGroup j m)) at h'
  change frequencyWeight a ξ * _ ≤ K/2 * (smooth a j p + smooth a j m)
  rw [weight_eq a j, mul_assoc,hp,hm]
  refine h'.trans ?_
  have hAM := sq_nonneg (u^a*realGroup j p - v^a*realGroup j m)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  nlinarith [mul_nonneg (mul_nonneg hK (rest_nonneg a j ξ)) hAM]

theorem measurable_frequencyAmplitude {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (fun z : ℝ × (Fin N → ℝ) => frequencyAmplitude z.1 z.2 σ) := by
  unfold frequencyAmplitude
  apply Finset.measurable_prod
  intro k _
  have h : Measurable (fun ξ : Fin N → ℝ => cumulativeFrequency (ξ ∘ σ) k) :=
    (measurable_pi_apply k).comp ((cumulativeFrequency (n := N)).continuous_of_finiteDimensional.measurable.comp
      (Measurable.of_eval fun l => measurable_pi_apply (σ l)))
  have hm : Measurable (fun z : ℝ × (Fin N → ℝ) => cumulativeFrequency (z.2 ∘ σ) k) := h.comp measurable_snd
  fun_prop

private theorem groupEnergy_measurable (a : ℝ) (j : Fin n) (ω : ℝ) : Measurable (groupEnergy a j ω) := by
  unfold groupEnergy frequencyWeight complexGroup
  apply Measurable.mul (Finset.measurable_prod _ fun k _ => (continuous_abs.measurable.comp (measurable_pi_apply k)).pow_const _)
  exact (Finset.measurable_sum _ (fun σ _ => (measurable_frequencyAmplitude σ).comp
    (f := fun ξ : Fin n → ℝ => (ω,ξ)) (measurable_const.prodMk measurable_id))).norm.pow_const 2

private theorem group_integral {a : ℝ} (ha : 0 ≤ a) (j : Fin n) (ω : ℝ) (hi : Integrable (base a j)) :
    Integrable (groupEnergy a j ω) ∧ (∫ ξ, groupEnergy a j ω ξ) ≤
      (1+(n:ℝ)*|ω|)^a * (2*(Real.exp 2)^2) * ∫ ξ, base a j ξ := by
  obtain ⟨hI,hB⟩ := smooth_integral a j hi
  have ht (δ : ℝ) : Integrable (fun ξ => smooth a j (shiftFrequency j δ ξ)) :=
    (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (Pi.single j δ : Fin n → ℝ)).integrable_comp_of_integrable (g := smooth a j) hI
  let K := (1+(n:ℝ)*|ω|)^a
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdom := ((ht ω).add (ht (-ω))).const_mul (K/2)
  have hE : Integrable (groupEnergy a j ω) := hdom.mono_nonneg (groupEnergy_measurable a j ω).aestronglyMeasurable
    (.of_forall fun ξ => mul_nonneg (weight_nonneg a ξ) (sq_nonneg _)) (.of_forall (shift_bound ha j ω))
  refine ⟨hE,(integral_mono hE hdom (shift_bound ha j ω)).trans ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (ht ω) (ht (-ω))]
  simp only [shiftFrequency,integral_add_right_eq_self]
  change K/2 * _ ≤ K * _ * _
  linarith [mul_le_mul_of_nonneg_left hB hK]

/-- Pointwise in temporal frequency; summing over the n possible first coordinates
introduces one factor n. The constant is independent of the order. -/
theorem spatial_frequency_comparison {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) (n : ℕ) [NeZero n] (ω : ℝ) :
    let f := fun ξ : Fin n → ℝ => (∏ k, |ξ k|^(1-2*H)) * ‖∑ σ, frequencyAmplitude ω ξ σ‖^2
    Integrable f ∧ frequencyIntegral H n ω ≤
      (n:ℝ) * ((1+(n:ℝ)*|ω|)^(1/2-H)*(2*(Real.exp 2)^2)) * frequencyIntegral H n 0 := by
  intro f
  let a := 1/2-H
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hα : 1-2*H = 2*a := by dsimp [a]; ring
  have hsum (ξ : Fin n → ℝ) : (∑ j, base a j ξ) ≤ momentFrequencyIntegrand H ξ := by
    unfold base momentFrequencyIntegrand
    rw [hα, ← sum_realGroup, ← mul_sum]
    apply mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun j _ => realGroup_nonneg j ξ) (weight_nonneg a ξ)
  have hi := (stoppedInteraction_moment_eq hlo hhi n).1
  have hbase (j : Fin n) : Integrable (base a j) := hi.mono_nonneg (base_measurable a j).aestronglyMeasurable
    (.of_forall (base_nonneg a j)) (.of_forall fun ξ => (single_le_sum (fun k _ => base_nonneg a k ξ) (mem_univ j)).trans (hsum ξ))
  have hg (j : Fin n) := group_integral ha j ω (hbase j)
  have hle (ξ : Fin n → ℝ) : f ξ ≤ n * ∑ j, groupEnergy a j ω ξ := by
    dsimp [f,groupEnergy]
    rw [← sum_complexGroup, hα, ← mul_sum]
    have h := (pow_le_pow_left₀ (norm_nonneg (∑ j, complexGroup j ω ξ)) (norm_sum_le univ (fun j => complexGroup j ω ξ)) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => ‖complexGroup j ω ξ‖))
    simp only [card_univ,Fintype.card_fin] at h
    exact (mul_le_mul_of_nonneg_left h (weight_nonneg a ξ)).trans_eq (by ring)
  have hm : Measurable f := (Finset.measurable_prod _ fun k _ => (continuous_abs.measurable.comp (measurable_pi_apply k)).pow_const _).mul
    ((Finset.measurable_sum _ fun σ _ => (measurable_frequencyAmplitude σ).comp (f := fun ξ : Fin n → ℝ => (ω,ξ))
      (measurable_const.prodMk measurable_id)).norm.pow_const 2)
  have hdom := (integrable_finsetSum univ fun j _ => (hg j).1).const_mul (n:ℝ)
  have hf : Integrable f := hdom.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun ξ => by dsimp [f]; positivity) (.of_forall hle)
  refine ⟨hf,(integral_mono hf hdom hle).trans ?_⟩
  let K := (1+(n:ℝ)*|ω|)^a * (2*(Real.exp 2)^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hg j).1), frequencyIntegral_zero]
  change _ ≤ (n:ℝ)*K * momentFrequencyIntegral H n
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  refine (sum_le_sum (fun j _ => (hg j).2)).trans ?_
  change (∑ j, K*(∫ ξ, base a j ξ)) ≤ _
  rw [← mul_sum, ← integral_finsetSum _ (fun j _ => hbase j)]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ (fun j _ => hbase j)) hi hsum) hK

/-- The fixed-frequency integral exists on both sides of the white endpoint.
The translation estimate here is used only for finiteness. -/
theorem spatial_frequency_integrable_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1)
    (n : ℕ) [NeZero n] (ω : ℝ) :
    Integrable (fun ξ : Fin n → ℝ => (∏ k, |ξ k|^(1-2*H)) * ‖∑ σ, frequencyAmplitude ω ξ σ‖^2) := by
  let c := Real.exp ((n:ℝ)*(2*|ω|))
  have hc : 0≤c := (Real.exp_pos _).le
  have hs (j : Fin n) (a : ℝ) (ha : |a| = |ω|) (ξ : Fin n → ℝ) :
      realGroup j (shiftFrequency j a ξ) ≤ c*realGroup j ξ := by
    simpa [c,shiftFrequency,Pi.single_neg,ha] using realGroup_shift j (shiftFrequency j a ξ) (-a)
  have hg (j : Fin n) (ξ : Fin n → ℝ) : ‖complexGroup j ω ξ‖ ≤ c*realGroup j ξ := by
    apply le_of_sq_le_sq _ (mul_nonneg hc (realGroup_nonneg ..))
    exact (complexGroup_sq_le j ω ξ).trans ((mul_le_mul (hs j ω rfl ξ) (hs j (-ω) (abs_neg _) ξ)
      (realGroup_nonneg ..) (mul_nonneg hc (realGroup_nonneg ..))).trans_eq (sq _).symm)
  have hi := (stoppedInteraction_moment_eq hl hu n).1
  apply (hi.const_mul (c^2)).mono_nonneg _ (.of_forall fun ξ => by positivity) (.of_forall fun ξ => ?_)
  · exact ((Finset.measurable_prod _ fun k _ => (continuous_abs.measurable.comp (measurable_pi_apply k)).pow_const _).mul
      ((Finset.measurable_sum _ fun σ _ => (measurable_frequencyAmplitude σ).comp
        (f := fun ξ : Fin n → ℝ => (ω,ξ)) (measurable_const.prodMk measurable_id)).norm.pow_const 2)).aestronglyMeasurable
  have hb := (norm_sum_le univ (fun j => complexGroup j ω ξ)).trans (sum_le_sum fun j _ => hg j ξ)
  rw [sum_complexGroup,←mul_sum,sum_realGroup] at hb
  simpa only [momentFrequencyIntegrand,mul_pow,mul_left_comm] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (show 0 ≤ ∏ k, |ξ k|^(1-2*H) from prod_nonneg fun _ _ => by positivity)

private theorem measurable_groupEnergy_joint (a : ℝ) (j : Fin n) :
    Measurable (Function.uncurry (groupEnergy a j)) := by
  exact (Finset.measurable_prod _ fun k _ => ((continuous_abs.measurable.comp (measurable_pi_apply k)).comp
    measurable_snd).pow_const _).mul ((Finset.measurable_sum _ fun σ _ => measurable_frequencyAmplitude σ).norm.pow_const 2)

/-- Bound the Cauchy-weighted integral of one first-coordinate group by its
centered real group. The same two translations work for all tensor orders. -/
private theorem smooth_group {b C : ℝ} (hC : 0<C)
    (hc : ∀ {x : ℝ}, x ≠ 0 → (∫⁻ ω : ℝ, ENNReal.ofReal (|x-ω|^(-b)/(1+ω^2))) ≤
      ENNReal.ofReal (C*|x|^(-b))) (j : Fin n) :
    let a := -b/2
    (∫⁻ ω : ℝ, ∫⁻ ξ : Fin n → ℝ, ENNReal.ofReal (groupEnergy a j ω ξ / (1+ω^2))) ≤
      ENNReal.ofReal (2*C) * ∫⁻ ξ, ENNReal.ofReal (base a j ξ) := by
  intro a
  have ha : 2*a = -b := by dsimp [a]; ring
  let g (ξ : Fin n → ℝ) := ENNReal.ofReal (rest a j ξ * realGroup j ξ^2)
  have hg : Measurable g := ((Finset.measurable_prod _ fun k _ => (continuous_abs.measurable.comp
    (measurable_pi_apply k)).pow_const _).mul ((measurable_realGroup j).pow_const 2)).ennreal_ofReal
  let B (ω : ℝ) (ξ : Fin n → ℝ) := ENNReal.ofReal (|ξ j|^(-b)/(1+ω^2))*g (shiftFrequency j ω ξ)
  have hm : Measurable (Function.uncurry B) := by
    have ht : Measurable (fun z : ℝ × (Fin n → ℝ) => shiftFrequency j z.1 z.2) := by
      apply Measurable.of_eval; intro k
      by_cases h : k=j <;> simp [shiftFrequency,Pi.single_apply,h] <;> fun_prop
    exact (by fun_prop : Measurable (fun z : ℝ × (Fin n → ℝ) => ENNReal.ofReal (|z.2 j|^(-b)/(1+z.1^2)))).mul (hg.comp ht)
  have hpos := cauchy_riesz_coordinate hC hc j g hg
  have hb (ξ : Fin n → ℝ) : ENNReal.ofReal (|ξ j|^(-b))*g ξ = ENNReal.ofReal (base a j ξ) := by
    dsimp only [g]; rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ |ξ j|^(-b)),base,weight_eq,ha]; congr 1; ring
  simp_rw [hb] at hpos
  have point (ω : ℝ) (ξ : Fin n → ℝ) : ENNReal.ofReal (groupEnergy a j ω ξ / (1+ω^2)) ≤ B ω ξ + B (-ω) ξ := by
    let p := |ξ j|^(-b)/(1+ω^2)
    have hp : 0≤p := by dsimp [p]; positivity
    have hm (δ : ℝ) : 0 ≤ rest a j ξ * realGroup j (shiftFrequency j δ ξ)^2 :=
      mul_nonneg (rest_nonneg ..) (sq_nonneg _)
    simp only [B,g,rest_shift,neg_sq]
    change _ ≤ ENNReal.ofReal p * _ + ENNReal.ofReal p * _
    rw [←ENNReal.ofReal_mul hp,←ENNReal.ofReal_mul hp,←ENNReal.ofReal_add
      (mul_nonneg hp (hm ω)) (mul_nonneg hp (hm (-ω)))]
    dsimp only [p]
    apply ENNReal.ofReal_le_ofReal
    have h := (complexGroup_sq_le j ω ξ).trans (show _ ≤ realGroup j (shiftFrequency j ω ξ)^2 +
        realGroup j (shiftFrequency j (-ω) ξ)^2 by nlinarith [sq_nonneg (realGroup j (shiftFrequency j ω ξ)
        -realGroup j (shiftFrequency j (-ω) ξ)),sq_nonneg (realGroup j (shiftFrequency j ω ξ)),sq_nonneg (realGroup j (shiftFrequency j (-ω) ξ))])
    rw [groupEnergy,weight_eq,ha]
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ rest a j ξ*|ξ j|^(-b)/(1+ω^2) by positivity [rest_nonneg a j ξ]) using 1 <;> ring
  calc
    _ ≤ ∫⁻ ω, ∫⁻ ξ, B ω ξ + B (-ω) ξ := lintegral_mono fun ω => lintegral_mono (point ω)
    _ = (∫⁻ ω, ∫⁻ ξ, B ω ξ) + ∫⁻ ω, ∫⁻ ξ, B ω ξ := by
      simp_rw [lintegral_add_left (hm.of_uncurry_left) _]
      have hi : Measurable (fun ω => ∫⁻ ξ, B ω ξ) := hm.lintegral_prod_right'
      rw [lintegral_add_left hi _,lintegral_neg_eq_self (fun ω => ∫⁻ ξ, B ω ξ)]
    _ ≤ _ := by
      apply (add_le_add hpos hpos).trans_eq
      rw [show 2*C=C+C by ring,ENNReal.ofReal_add hC.le hC.le,add_mul]

/-- Temporal frequency comparison on the smooth branch, with a polynomial
factor n and a constant independent of n. -/
theorem smooth_frequency_comparison {H : ℝ} (hs : 1/2≤H) (hu : H<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) [NeZero n],
      Integrable (fun ω : ℝ => frequencyIntegral H n ω/(1+ω^2)) ∧
      (∫ ω : ℝ, frequencyIntegral H n ω/(1+ω^2)) ≤ C*(n:ℝ)*frequencyIntegral H n 0 := by
  let b := 2*H-1
  let a := -b/2
  obtain ⟨C,hC,hc⟩ := cauchy_riesz_weight (b := b) (by dsimp [b]; linarith) (by dsimp [b]; linarith)
  have hα : 1-2*H = 2*a := by dsimp [a,b]; ring
  refine ⟨2*C,by positivity,fun n _ => ?_⟩
  let f (ω : ℝ) (ξ : Fin n → ℝ) := (∏ k, |ξ k|^(1-2*H)) * ‖∑ σ, frequencyAmplitude ω ξ σ‖^2
  let L (j : Fin n) (ω : ℝ) (ξ : Fin n → ℝ) := ENNReal.ofReal (groupEnergy a j ω ξ/(1+ω^2))
  have hmL (j : Fin n) : Measurable (Function.uncurry (L j)) :=
    ((measurable_groupEnergy_joint a j).div (measurable_const.add (measurable_fst.pow_const 2))).ennreal_ofReal
  have hsum (ξ : Fin n → ℝ) : (∑ j, base a j ξ) ≤ momentFrequencyIntegrand H ξ := by
    unfold base momentFrequencyIntegrand
    rw [hα, ← sum_realGroup, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun j _ => realGroup_nonneg j ξ) (weight_nonneg ..)
  have hle (ω : ℝ) (ξ : Fin n → ℝ) : f ω ξ ≤ n * ∑ j, groupEnergy a j ω ξ := by
    dsimp [f,groupEnergy]
    rw [←sum_complexGroup,hα,←mul_sum]
    have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ (fun j => complexGroup j ω ξ)) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => ‖complexGroup j ω ξ‖))
    simp only [card_univ,Fintype.card_fin] at h
    exact (mul_le_mul_of_nonneg_left h (weight_nonneg a ξ)).trans_eq (by ring)
  have hnF (ω) : 0 ≤ frequencyIntegral H n ω := integral_nonneg fun _ => by positivity
  have hσ (ω) : ENNReal.ofReal (frequencyIntegral H n ω / (1+ω^2)) ≤ n * ∑ j, ∫⁻ ξ, L j ω ξ := by
    have hi := (spatial_frequency_integrable_lt_one (by linarith) hu n ω).div_const (1+ω^2)
    rw [frequencyIntegral,←integral_div,ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)]
    rw [←lintegral_finsetSum univ (fun j _ => (hmL j).of_uncurry_left),←lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    apply lintegral_mono
    intro ξ
    change ENNReal.ofReal (f ω ξ/(1+ω^2)) ≤ _
    have hp (j : Fin n) : 0 ≤ groupEnergy a j ω ξ/(1+ω^2) := div_nonneg (mul_nonneg (weight_nonneg ..) (sq_nonneg _)) (by positivity)
    have h := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hle ω ξ) (by positivity : 0≤1+ω^2))
    simpa only [mul_div_assoc,Finset.sum_div,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j),L] using h
  have htot : (∫⁻ ω, ENNReal.ofReal (frequencyIntegral H n ω/(1+ω^2))) ≤
      ENNReal.ofReal (2*C*(n:ℝ)*frequencyIntegral H n 0) := by
    apply (lintegral_mono hσ).trans
    have hI (j : Fin n) : Measurable (fun ω => ∫⁻ ξ, L j ω ξ) := (hmL j).lintegral_prod_right'
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n),lintegral_finsetSum univ (fun j _ => hI j)]
    apply (mul_le_mul_right (sum_le_sum fun j _ => smooth_group (n := n) hC hc j) _).trans
    rw [← mul_sum,← mul_assoc,← lintegral_finsetSum univ (fun j _ => (base_measurable a j).ennreal_ofReal)]
    have hz := (stoppedInteraction_moment_eq (H := H) (by linarith) hu n).1
    rw [frequencyIntegral_zero,momentFrequencyIntegral,ENNReal.ofReal_mul (by positivity : 0≤2*C*(n:ℝ)),ofReal_integral_eq_lintegral_ofReal hz
      (.of_forall fun ξ => mul_nonneg (prod_nonneg fun _ _ => by positivity) (sq_nonneg _)),
      ENNReal.ofReal_mul (by positivity : 0≤2*C),
      ENNReal.ofReal_natCast,mul_comm (n:ℝ≥0∞)]
    apply mul_le_mul_right
    apply lintegral_mono
    intro ξ
    dsimp only
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => base_nonneg a j ξ)]
    exact ENNReal.ofReal_le_ofReal (hsum ξ)
  have hmF : Measurable (fun ω : ℝ => frequencyIntegral H n ω) := by
    let f' : ℝ × (Fin n → ℝ) → ℝ := Function.uncurry f
    have hmf : Measurable f' := (Finset.measurable_prod _ fun k _ => ((continuous_abs.measurable.comp
      (measurable_pi_apply k)).comp measurable_snd).pow_const _).mul ((Finset.measurable_sum _ fun σ _ => measurable_frequencyAmplitude σ).norm.pow_const 2)
    exact (hmf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hpos := fun ω => div_nonneg (hnF ω) (by positivity : 0≤1+ω^2)
  have hi : Integrable (fun ω : ℝ => frequencyIntegral H n ω/(1+ω^2)) :=
    ⟨(hmF.div (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hpos)).mpr (htot.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hpos)] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [hnF 0])).mp htot

end WXZ.BrownianModel
