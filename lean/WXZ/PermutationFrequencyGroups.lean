import WXZ.FullBrownianMoments

/-! First-coordinate groups of the complex permutation resolvent in Lemma 5.5. -/
noncomputable section
open MeasureTheory Finset
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

def frequencyAmplitude {n : ℕ} (ω : ℝ) (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ∏ k, ((1 - Complex.I * (ω:ℂ))^2 + ((cumulativeFrequency (ξ ∘ σ) k:ℝ):ℂ)^2)⁻¹

def frequencyIntegral (H : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  ∫ ξ : Fin n → ℝ, (∏ j, |ξ j|^(1-2*H)) * ‖∑ σ, frequencyAmplitude ω ξ σ‖^2

private def term {n : ℕ} (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :=
  ∏ k, (1+(cumulativeFrequency (ξ ∘ σ) k)^2)⁻¹

private theorem term_nonneg {n : ℕ} (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ term ξ σ := prod_nonneg fun _ _ => by positivity

def realGroup {n : ℕ} [NeZero n] (j : Fin n) (ξ : Fin n → ℝ) :=
  ∑ σ : Equiv.Perm (Fin n) with σ 0 = j, term ξ σ

def complexGroup {n : ℕ} [NeZero n] (j : Fin n) (ω : ℝ) (ξ : Fin n → ℝ) :=
  ∑ σ : Equiv.Perm (Fin n) with σ 0 = j, frequencyAmplitude ω ξ σ

theorem measurable_realGroup {n : ℕ} [NeZero n] (j : Fin n) : Measurable (realGroup j) := by
  unfold realGroup term
  apply Finset.measurable_sum
  intro σ _
  apply Finset.measurable_prod
  intro k _
  have hm : Measurable (fun ξ : Fin n → ℝ => cumulativeFrequency (ξ ∘ σ) k) := (measurable_pi_apply k).comp ((cumulativeFrequency (n := n)).continuous_of_finiteDimensional.measurable.comp
    (Measurable.of_eval fun l => measurable_pi_apply (σ l)))
  exact (measurable_const.add (hm.pow_const 2)).inv

theorem realGroup_nonneg {n : ℕ} [NeZero n] (j : Fin n) (ξ : Fin n → ℝ) :
    0 ≤ realGroup j ξ := sum_nonneg fun σ _ => term_nonneg ξ σ

theorem sum_realGroup {n : ℕ} [NeZero n] (ξ : Fin n → ℝ) :
    ∑ j, realGroup j ξ = unitPermutationResolvent ξ := by
  exact sum_fiberwise_of_maps_to (fun σ _ => mem_univ (σ 0)) (fun σ => term ξ σ)

theorem sum_complexGroup {n : ℕ} [NeZero n] (ω : ℝ) (ξ : Fin n → ℝ) :
    ∑ j, complexGroup j ω ξ = ∑ σ, frequencyAmplitude ω ξ σ := by
  exact sum_fiberwise_of_maps_to (fun σ _ => mem_univ (σ 0)) _

private theorem amplitude_zero {n : ℕ} (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    frequencyAmplitude 0 ξ σ = (term ξ σ : ℂ) := by
  simp [frequencyAmplitude,term,Complex.ofReal_prod]

theorem frequencyIntegral_zero (H : ℝ) (n : ℕ) :
    frequencyIntegral H n 0 = momentFrequencyIntegral H n := by
  unfold frequencyIntegral momentFrequencyIntegral momentFrequencyIntegrand
  simp_rw [amplitude_zero, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

theorem frequencyIntegral_zero_moment {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (n : ℕ) [NeZero n] :
    frequencyIntegral H n 0 = ((2:ℝ)^H * Real.pi)^n * ∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law := by
  rw [frequencyIntegral_zero, (stoppedInteraction_moment_eq hlo hhi n).2,
    ← mul_assoc, ← mul_pow, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  simp

def shiftFrequency {n : ℕ} (j : Fin n) (δ : ℝ) (ξ : Fin n → ℝ) := ξ + Pi.single j δ

private theorem prefix_shift {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} {j : Fin n}
    (hσ : σ 0 = j) (δ : ℝ) (ξ : Fin n → ℝ) (k : Fin n) :
    cumulativeFrequency (shiftFrequency j δ ξ ∘ σ) k = cumulativeFrequency (ξ ∘ σ) k + δ := by
  subst j
  simp only [cumulativeFrequency_apply, Function.comp_apply, shiftFrequency, Pi.add_apply, Pi.single_apply,
    σ.injective.eq_iff]
  simp_rw [ite_add_zero, sum_add_distrib]
  simp only [add_right_inj]
  rw [sum_eq_single 0]
  · simp
  · intro b _ h; simp [h]
  · simp

private theorem term_shift {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} {j : Fin n}
    (hσ : σ 0 = j) (δ : ℝ) (ξ : Fin n → ℝ) :
    term (shiftFrequency j δ ξ) σ = ∏ k, (1 + (cumulativeFrequency (ξ ∘ σ) k + δ)^2)⁻¹ := by
  simp only [term, prefix_shift hσ]

/-- The two shifted real groups bound the squared complex group with coefficient one. -/
theorem complexGroup_sq_le {n : ℕ} [NeZero n] (j : Fin n) (ω : ℝ) (ξ : Fin n → ℝ) :
    ‖complexGroup j ω ξ‖^2 ≤ realGroup j (shiftFrequency j ω ξ) * realGroup j (shiftFrequency j (-ω) ξ) := by
  unfold complexGroup realGroup
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun σ _ => term_nonneg _ σ) (fun σ _ => term_nonneg _ σ)
  intro σ hσ
  have hs := (mem_filter.1 hσ).2
  rw [frequencyAmplitude, norm_prod, ← prod_pow, term_shift hs, term_shift hs, ← prod_mul_distrib]
  apply le_of_eq
  apply prod_congr rfl
  intro k _
  rw [norm_inv, inv_pow, scalarResolvent_factorization, mul_inv_rev, sub_eq_add_neg]

private theorem resolvent_translate (u δ : ℝ) :
    (1+u^2)⁻¹ ≤ Real.exp (2*|δ|) * (1+(u+δ)^2)⁻¹ := by
  have h0 : 2*(u*δ) ≤ (1+u^2)*|δ| := by
    have hx : 2*|u| ≤ 1+u^2 := by nlinarith [sq_nonneg (|u|-1), sq_abs u]
    nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg δ), (le_abs_self (u*δ)).trans_eq (abs_mul u δ)]
  have hb : 1+(u+δ)^2 ≤ (1+|δ|)^2 * (1+u^2) := by
    nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg u), sq_abs δ, h0,
      mul_nonneg (abs_nonneg δ) (by positivity : 0 ≤ 1+u^2)]
  have hc : (1+|δ|)^2 ≤ Real.exp (2*|δ|) := by
    rw [two_mul,Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |δ|]) _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
    div_le_iff₀ (by positivity)]
  exact hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-- Any translation has a finite cost at fixed temporal frequency. -/
theorem realGroup_shift {n : ℕ} [NeZero n] (j : Fin n) (ξ : Fin n → ℝ) (δ : ℝ) :
    realGroup j ξ ≤ Real.exp ((n:ℝ)*(2*|δ|)) * realGroup j (shiftFrequency j δ ξ) := by
  unfold realGroup
  rw [mul_sum]
  apply sum_le_sum
  intro σ hσ
  rw [term_shift (mem_filter.1 hσ).2]
  unfold term
  have ht := prod_le_prod₀ (s := univ) (fun k _ => by positivity : ∀ k ∈ (univ : Finset (Fin n)),
    0 ≤ (1+(cumulativeFrequency (ξ ∘ σ) k)^2)⁻¹)
    (fun k _ => resolvent_translate (cumulativeFrequency (ξ ∘ σ) k) δ)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at ht
  exact ht

/-- Moving the first coordinate of a group by plus or minus 1/n has uniform cost. -/
theorem realGroup_unit_shift {n : ℕ} [NeZero n] (j : Fin n) (ξ : Fin n → ℝ)
    {δ : ℝ} (hδ : |δ| = (n:ℝ)⁻¹) :
    realGroup j ξ ≤ Real.exp 2 * realGroup j (shiftFrequency j δ ξ) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simpa only [hδ,show (n:ℝ)*(2*(n:ℝ)⁻¹) = 2 by field_simp] using realGroup_shift j ξ δ

end WXZ.BrownianModel
