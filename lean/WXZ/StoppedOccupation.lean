import WXZ.BrownianTimeGaps
import WXZ.ClockMoments
import WXZ.OrderedTimeIntegration

/-! Expectations of the actual Fourier occupation multipliers stopped at the exponential clocks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WXZ.BrownianModel

/-- Independence removes the clock from any measurable observation of one entire path. -/
theorem clock_weighted_observation (i k : Fin 2) {s : ℝ} (hs : 0 ≤ s)
    {f : (ℝ≥0 → ℝ) → ℂ} (hf : Measurable f) :
    (∫ ω, (if s < clock k ω then f (fun t => path i t ω) else 0) ∂law) =
      (Real.exp (-s) : ℂ) * ∫ ω, f (fun t => path i t ω) ∂law := by
  let X := clock k
  let Y := fun (ω : Sample) t => path i t ω
  have hind : IndepFun X Y law := independent.indepFun (show Sum.inr k ≠ Sum.inl i by simp)
  have hmX : Measurable X := measurable_pi_apply _
  have hmY : Measurable Y := Measurable.of_eval fun t =>
    (measurable_brownian t).comp (measurable_pi_apply _)
  let g := (Ioi s).indicator (fun _ => (1:ℂ))
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hw : (∫ ω, g (X ω) ∂law) = (Real.exp (-s) : ℂ) := by
    change (∫ ω, {ω | s < clock k ω}.indicator (fun _ => (1:ℂ)) ω ∂law) = _
    rw [integral_indicator_const _ (measurableSet_lt measurable_const hmX), clock_survival k hs]
    simp
  have h := hind.integral_fun_comp_mul_comp hmX.aemeasurable hmY.aemeasurable
    hg.aestronglyMeasurable hf.aestronglyMeasurable
  rw [hw] at h
  convert h using 1
  apply integral_congr_ae
  exact .of_forall fun ω => by by_cases hω : s < clock k ω <;> simp [X, Y, g, hω]

private def character (ξ x : ℝ) := Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I)

private theorem character_norm (ξ x : ℝ) : ‖character ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Frequency of an increment in a product of position characters at ordered times. -/
def suffixFrequency {n : ℕ} (ξ : Fin n → ℝ) (k : Fin n) :=
  ∑ j, if k ≤ j then ξ j else 0

private theorem summation_by_increments {n : ℕ} (ξ : Fin n → ℝ) (b : Fin (n+1) → ℝ)
    (hb : b 0 = 0) :
    ∑ j, ξ j * b j.succ = ∑ k, suffixFrequency ξ k * (b k.succ - b k.castSucc) := by
  classical
  let d := fun k : Fin n => b k.succ - b k.castSucc
  have hpos (j : Fin n) : b j.succ = ∑ k, if k ≤ j then d k else 0 := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun k => k ≤ j) = Finset.Iic j := by ext; simp
    rw [he, Fin.sum_Iic_sub j b, hb, sub_zero]
  calc
    _ = ∑ j, ∑ k, ξ j * (if k ≤ j then d k else 0) := by simp_rw [hpos, Finset.mul_sum]
    _ = ∑ k, ∑ j, (if k ≤ j then ξ j else 0) * d k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by simp only [suffixFrequency, Finset.sum_mul, d]

/-- The expected product of position characters on one ordered chamber, with no
restriction on repeated times or zero frequencies. -/
theorem ordered_position_characters (i : Fin 2) {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (ξ : Fin n → ℝ) :
    (∫ ω, ∏ j, Complex.exp (((ξ j * path i (t j.succ) ω : ℝ) : ℂ) * Complex.I) ∂law) =
      ∏ k, ↑(Real.exp (-((t k.succ : ℝ) - (t k.castSucc : ℝ)) * (suffixFrequency ξ k)^2 / 2)) := by
  refine Eq.trans (integral_congr_ae ?_) (ordered_increment_characters i t ht (suffixFrequency ξ))
  filter_upwards [(path_isBrownian i).eval_zero_ae_eq_zero] with ω hω
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  have hb : path i (t 0) ω = 0 := ht0 ▸ hω
  exact_mod_cast summation_by_increments ξ (fun j => path i (t j) ω) hb

private def stoppedCharacter (i k : Fin 2) (ξ s : ℝ) (ω : Sample) : ℂ :=
  if s < clock k ω then character ξ (realPath i ω s) else 0

private theorem measurable_stoppedCharacter (i k : Fin 2) (ξ : ℝ) :
    Measurable (Function.uncurry (stoppedCharacter i k ξ)) := by
  have hp := (measurable_realPath i).comp (measurable_snd.prodMk measurable_fst)
  exact Measurable.ite (measurableSet_lt measurable_fst ((measurable_pi_apply _).comp measurable_snd))
    ((show Continuous (character ξ) by unfold character; fun_prop).measurable.comp hp) measurable_const

private theorem norm_stoppedCharacter (i k : Fin 2) (ξ s : ℝ) (ω : Sample) :
    ‖stoppedCharacter i k ξ s ω‖ = (Iio (clock k ω)).indicator (fun _ => (1 : ℝ)) s := by
  by_cases h : s < clock k ω <;> simp [stoppedCharacter, indicator, h, character_norm]

private theorem multiplier_eq_stopped_integral (i k : Fin 2) (ξ : ℝ) {ω : Sample}
    (h : 0 ≤ clock k ω) : Occupation.multiplier (realPath i ω) (clock k ω) ξ =
      ∫ s in Ioi 0, stoppedCharacter i k ξ s ω := by
  rw [Occupation.multiplier, intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
  change _ = ∫ s in Ioi 0, (Iio (clock k ω)).indicator (fun s => character ξ (realPath i ω s)) s
  rw [setIntegral_indicator measurableSet_Iio]
  rfl

private theorem stopped_time_norm (i k : Fin 2) (ξ : ℝ) {ω : Sample} (h : 0 ≤ clock k ω) :
    ∫ s in Ioi 0, ‖stoppedCharacter i k ξ s ω‖ = clock k ω := by
  simp_rw [norm_stoppedCharacter]
  rw [setIntegral_indicator measurableSet_Iio, show Ioi 0 ∩ Iio (clock k ω) = Ioo 0 (clock k ω) from rfl,
    setIntegral_const, Real.volume_real_Ioo_of_le h]
  simp

private def timeKernel (i k : Fin 2) {n : ℕ} (ξ : Fin n → ℝ) (t : Fin n → ℝ) :=
  ∫ ω, ∏ j, stoppedCharacter i k (ξ j) (t j) ω ∂law

/-- Fubini at all orders for one clock. The exact absolute time integral on
each path is the clock to the power n. -/
private theorem stopped_prod_fubini (i k : Fin 2) {n : ℕ} (ξ : Fin n → ℝ) :
    Measurable (timeKernel i k ξ) ∧
    Integrable (timeKernel i k ξ) (Measure.pi fun _ => volume.restrict (Ioi 0)) ∧
    (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) (clock k ω) (ξ j) ∂law) =
      ∫ t : Fin n → ℝ, timeKernel i k ξ t ∂Measure.pi (fun _ => volume.restrict (Ioi 0)) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => volume.restrict (Ioi 0)
  let F := fun (ω : Sample) (t : Fin n → ℝ) => ∏ j, stoppedCharacter i k (ξ j) (t j) ω
  have hm : Measurable (Function.uncurry F) :=
    Finset.measurable_prod _ fun j _ => (measurable_stoppedCharacter i k (ξ j)).comp (f := fun z : Sample × (Fin n → ℝ) => (z.2 j, z.1))
      (((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst)
  have hInt : Integrable (Function.uncurry F) (law.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · refine .of_forall fun ω => Integrable.fintype_prod (f := fun j s => stoppedCharacter i k (ξ j) s ω) (μ := fun _ => volume.restrict (Ioi 0)) (fun j => ?_)
      apply (integrable_norm_iff ((measurable_stoppedCharacter i k (ξ j)).comp (f := fun s : ℝ => (s, ω))
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).1
      change Integrable (fun s => ‖stoppedCharacter i k (ξ j) s ω‖) (volume.restrict (Ioi 0))
      simp_rw [norm_stoppedCharacter]
      rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi]
      exact integrableOn_const (by simp [Real.volume_Ioo])
    · refine (integrable_clock_pow k n).congr ?_
      filter_upwards [clock_pos_ae k] with ω hω
      change _ = ∫ t : Fin n → ℝ, ‖∏ j, stoppedCharacter i k (ξ j) (t j) ω‖ ∂μ
      simp only [norm_prod, μ]
      rw [integral_fintype_prod_eq_prod (fun j s => ‖stoppedCharacter i k (ξ j) s ω‖)]
      simp [stopped_time_norm i k _ hω.le]
  refine ⟨(hm.stronglyMeasurable.integral_prod_left (μ := law)).measurable, hInt.integral_prod_right, ?_⟩
  calc
    _ = ∫ ω, ∫ t, F ω t ∂μ ∂law := by
      apply integral_congr_ae
      filter_upwards [clock_pos_ae k] with ω hω
      dsimp [F, μ]
      rw [integral_fintype_prod_eq_prod (fun j s => stoppedCharacter i k (ξ j) s ω)]
      exact Finset.prod_congr rfl fun j _ => multiplier_eq_stopped_integral i k (ξ j) hω.le
    _ = _ := integral_integral_swap hInt

private theorem timeKernel_eq (i k : Fin 2) {n : ℕ} [NeZero n] (ξ t : Fin n → ℝ)
    (ht : ∀ j, 0 < t j) :
    timeKernel i k ξ t = (Real.exp (-(Finset.univ.sup' Finset.univ_nonempty t)) : ℂ) *
      (∫ ω, ∏ j, character (ξ j) (realPath i ω (t j)) ∂law) := by
  let T := Finset.univ.sup' Finset.univ_nonempty t
  have hT : 0 ≤ T := (ht 0).le.trans (Finset.le_sup' t (Finset.mem_univ 0))
  let g := fun p : ℝ≥0 → ℝ => ∏ j, character (ξ j) (p (t j).toNNReal)
  have hg : Measurable g := Finset.measurable_prod _ fun j _ =>
    (show Continuous (character (ξ j)) by unfold character; fun_prop).measurable.comp (measurable_pi_apply _)
  refine Eq.trans ?_ (clock_weighted_observation i k hT hg)
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  have he : T < clock k ω ↔ ∀ j, t j < clock k ω := by simp [T, Finset.sup'_lt_iff]
  by_cases h : T < clock k ω
  · simp [stoppedCharacter, h, he.mp h, g, realPath]
  · obtain ⟨j,hj⟩ := not_forall.mp (he.not.mp h)
    dsimp only
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [stoppedCharacter, hj])

/-- The moment of any positive number of stopped Fourier occupation multipliers
is a deterministic-time integral. The clock contributes precisely exp(−max t). -/
theorem stopped_multiplier_product (i k : Fin 2) {n : ℕ} [NeZero n] (ξ : Fin n → ℝ) :
    (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) (clock k ω) (ξ j) ∂law) =
      ∫ t : Fin n → ℝ, (Real.exp (-(Finset.univ.sup' Finset.univ_nonempty t)) : ℂ) *
        (∫ ω, ∏ j, Complex.exp (((ξ j * realPath i ω (t j) : ℝ) : ℂ) * Complex.I) ∂law)
        ∂Measure.pi (fun _ => volume.restrict (Ioi 0)) := by
  rw [(stopped_prod_fubini i k ξ).2.2]
  apply integral_congr_ae
  have hpos : ∀ᵐ t ∂(Measure.pi fun _ : Fin n => volume.restrict (Ioi (0:ℝ))), ∀ j, 0 < t j :=
    Filter.eventually_all.2 fun j => Measure.tendsto_eval_ae_ae.eventually
      (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with t ht
  exact timeKernel_eq i k ξ t ht

/-- Absolute integrability of the deterministic time integrand after averaging the clock. -/
theorem integrable_weighted_position_characters (i k : Fin 2) {n : ℕ} [NeZero n] (ξ : Fin n → ℝ) :
    Integrable (fun t : Fin n → ℝ => (Real.exp (-(Finset.univ.sup' Finset.univ_nonempty t)) : ℂ) *
      (∫ ω, ∏ j, Complex.exp (((ξ j * realPath i ω (t j) : ℝ) : ℂ) * Complex.I) ∂law))
      (Measure.pi fun _ => volume.restrict (Ioi 0)) := by
  apply (stopped_prod_fubini i k ξ).2.1.congr
  have hp : ∀ᵐ t ∂(Measure.pi fun _ : Fin n => volume.restrict (Ioi (0:ℝ))), ∀ j, 0 < t j :=
    Filter.eventually_all.2 fun j => Measure.tendsto_eval_ae_ae.eventually
      (ae_restrict_mem measurableSet_Ioi)
  exact hp.mono fun t ht => timeKernel_eq i k ξ t ht

private theorem permuted_gap_kernel (i k : Fin 2) {n : ℕ} [NeZero n]
    (ξ u : Fin n → ℝ) (hu : u ∈ OrderedTime.positive n) (σ : Equiv.Perm (Fin n)) :
    timeKernel i k ξ (cumulativeFrequency u ∘ σ.symm) =
      ↑(∏ j, (Real.exp (-(u j)) * Real.exp (-(u j) * (suffixFrequency (ξ ∘ σ) j)^2 / 2))) := by
  let v := cumulativeFrequency u
  let S : Fin (n+1) → ℝ := Fin.cons 0 v
  have hS : StrictMono S := (OrderedTime.ordered_cumulative_iff u).2 hu
  have hv : ∀ j, 0 < v j := (Fin.strictMono_cons.1 hS).1
  let T := fun j => (S j).toNNReal
  have hT (j) : (T j : ℝ) = S j :=
    Real.coe_toNNReal _ (by simpa [S] using hS.monotone (Fin.zero_le j))
  have hchar := ordered_position_characters i T (Real.toNNReal_monotone.comp hS.monotone)
    (by simp [T,S]) (ξ ∘ σ)
  have hgap (j : Fin n) : (T j.succ : ℝ) - (T j.castSucc : ℝ) = u j := by
    rw [hT, hT]
    simp only [S, Fin.cons_succ, OrderedTime.cons_castSucc_eq_previous]
    exact difference_cumulativeFrequency u j
  simp_rw [hgap] at hchar
  have hpos : ∀ j, 0 < (v ∘ σ.symm) j := fun j => hv (σ.symm j)
  change timeKernel i k ξ (v ∘ σ.symm) = _
  rw [timeKernel_eq i k ξ (v ∘ σ.symm) hpos]
  have hperm (ω : Sample) :
      ∏ j, character (ξ j) (realPath i ω ((v ∘ σ.symm) j)) =
      ∏ j, character ((ξ ∘ σ) j) (path i (T j.succ) ω) := by
    rw [← Equiv.prod_comp σ (fun j => character (ξ j) (realPath i ω ((v ∘ σ.symm) j)))]
    simp [realPath, T, S]
  change _ * (∫ ω, ∏ j, character (ξ j) (realPath i ω ((v ∘ σ.symm) j)) ∂law) = _
  simp_rw [hperm]
  rw [show (∫ ω, ∏ j, character ((ξ ∘ σ) j) (path i (T j.succ) ω) ∂law) = _ from hchar]
  let last : Fin n := ⟨n-1, by have := NeZero.pos n; omega⟩
  have hlast (j : Fin n) : j ≤ last := by change j.val ≤ n-1; omega
  have hmax : Finset.univ.sup' Finset.univ_nonempty (v ∘ σ.symm) = v last := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => (Fin.strictMono_cons.1 hS).2.monotone (hlast _)
    · rw [Finset.le_sup'_iff]
      exact ⟨σ last, Finset.mem_univ _, by simp⟩
  have hsum : v last = ∑ j, u j := by simp [v, cumulativeFrequency_apply, hlast]
  rw [hmax, hsum, ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
  push_cast
  rfl

/-- The exponential-time Fourier occupation identity for every positive order.
The factors use suffix sums in chronological order (prefix sums in reverse order). -/
theorem stopped_multiplier_permutation (i k : Fin 2) {n : ℕ} [NeZero n] (ξ : Fin n → ℝ) :
    (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) (clock k ω) (ξ j) ∂law) =
      ((∑ σ : Equiv.Perm (Fin n), ∏ j, (2:ℝ) / (2 + (suffixFrequency (ξ ∘ σ) j)^2) : ℝ) : ℂ) := by
  have hμ : (Measure.pi fun _ : Fin n => volume.restrict (Ioi (0:ℝ))) =
      volume.restrict (OrderedTime.positive n) :=
    (Measure.restrict_pi_pi (fun _ => volume) (fun _ => Ioi 0)).symm
  obtain ⟨hm,hi,he⟩ := stopped_prod_fubini i k ξ
  rw [hμ] at hi he
  rw [he, OrderedTime.integral_by_permutation hm hi, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro σ _
  calc
    _ = ∫ u : Fin n → ℝ in OrderedTime.positive n,
        Complex.ofReal (∏ j, (Real.exp (-(u j)) * Real.exp (-(u j) * (suffixFrequency (ξ ∘ σ) j)^2 / 2))) :=
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
        fun u hu => permuted_gap_kernel i k ξ u hu σ
    _ = _ := by rw [integral_complex_ofReal, ← hμ, integral_ordered_gaps]

private theorem suffix_reversed {n : ℕ} (ξ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    suffixFrequency (ξ ∘ ((σ * Fin.revPerm) : Equiv.Perm (Fin n))) (Fin.revPerm j) = cumulativeFrequency (ξ ∘ σ) j := by
  unfold suffixFrequency
  rw [cumulativeFrequency_apply]
  let f := fun k : Fin n => if Fin.revPerm j ≤ k then (ξ ∘ ((σ * Fin.revPerm) : Equiv.Perm (Fin n))) k else 0
  exact (Equiv.sum_comp Fin.revPerm f).symm.trans (by simp [f, Function.comp_def])

/-- The same resolvent sum with the prefix frequencies of the manuscript. -/
theorem stopped_multiplier_prefix (i k : Fin 2) {n : ℕ} [NeZero n] (ξ : Fin n → ℝ) :
    (∫ ω, ∏ j, Occupation.multiplier (realPath i ω) (clock k ω) (ξ j) ∂law) =
      ((∑ σ : Equiv.Perm (Fin n), ∏ j, (2:ℝ) / (2 + (cumulativeFrequency (ξ ∘ σ) j)^2) : ℝ) : ℂ) := by
  rw [stopped_multiplier_permutation]
  apply congrArg Complex.ofReal
  let term := fun σ : Equiv.Perm (Fin n) => ∏ j, (2:ℝ) / (2 + (suffixFrequency (ξ ∘ σ) j)^2)
  refine (Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n))) term).symm.trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  let f := fun j => (2:ℝ) / (2 + (suffixFrequency (ξ ∘ ((σ * Fin.revPerm) : Equiv.Perm (Fin n))) j)^2)
  refine (Equiv.prod_comp Fin.revPerm f).symm.trans ?_
  exact Finset.prod_congr rfl fun j _ => congrArg (fun x : ℝ => 2 / (2 + x^2)) (suffix_reversed ξ σ j)

/-- First-order stopped occupation identity, including frequency zero. -/
theorem stopped_multiplier_mean (i k : Fin 2) (ξ : ℝ) :
    (∫ ω, Occupation.multiplier (realPath i ω) (clock k ω) ξ ∂law) =
      ((2 / (2 + ξ^2) : ℝ) : ℂ) := by
  simpa [cumulativeFrequency_apply, Fin.prod_univ_one, Fin.sum_univ_one] using
    stopped_multiplier_prefix i k (n := 1) (fun _ => ξ)

end WXZ.BrownianModel
