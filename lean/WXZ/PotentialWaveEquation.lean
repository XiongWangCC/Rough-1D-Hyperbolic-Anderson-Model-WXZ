import WXZ.PotentialPicard
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The full-space Duhamel equation for the physical Picard expansion of the
wave equation with a deterministic bounded measurable potential. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace WXZ

/-- The Duhamel term on the whole spatial line, with the initial time fixed at zero. -/
def potentialWaveDuhamel (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s in Ioc 0 t, ∫ z, waveKernel (t-s) (x-z) * (V z * u s z)

private theorem integral_snoc_real {n : ℕ} (F : (Fin (n+1) → ℝ) → ℝ) (h : Integrable F) :
    ∫ y, F y = ∫ z : ℝ, ∫ y : Fin n → ℝ, F (Fin.snoc y z) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  rw [← mp.integral_comp' F, Measure.volume_eq_prod, integral_prod]
  · congr 1
    funext z
    congr 1
    funext y
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
  · exact mp.integrable_comp_of_integrable h

/-- Peel off the last ordered time and space coordinate. Absolute
integrability follows from the nonnegative physical kernel times the
uniform bound on the product of the potential values. -/
theorem potentialPicardTerm_succ {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ x, ‖V x‖ ≤ M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    potentialPicardTerm V (n+1) t x = potentialWaveDuhamel V (potentialPicardTerm V n) t x := by
  let K (s : ℝ) (y : Fin (n+1) → ℝ) := waveKernel (t-s) (x-y (Fin.last n)) *
    physicalOrderedKernel n s (y (Fin.last n)) (Fin.init y)
  let Q (y : Fin (n+1) → ℝ) := ∏ j, V (y j)
  let F (s : ℝ) (y : Fin (n+1) → ℝ) := K s y * Q y
  have hQ : Measurable Q := Finset.measurable_prod Finset.univ (fun j _ => hV.comp (measurable_pi_apply j))
  have hB (y : Fin (n+1) → ℝ) : ‖Q y‖ ≤ M^(n+1) := by
    simpa only [Q, norm_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg (V (y j))) (fun j _ => hM (y j))
  have hK : Integrable (Function.uncurry K) ((volume.restrict (Ioc 0 t)).prod volume) :=
    physicalOrderedKernel_step_integrable n ht x
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) :=
    hK.mul_bdd (hQ.comp measurable_snd).aestronglyMeasurable (.of_forall fun z => hB z.2)
  calc
    _ = ∫ y, ∫ s in Ioc 0 t, F s y := by
      apply integral_congr_ae
      exact .of_forall fun y => (integral_mul_const (Q y) (K · y)).symm
    _ = ∫ s in Ioc 0 t, ∫ y, F s y := (integral_integral_swap hF).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF.prod_right_ae] with s hs
      rw [integral_snoc_real (F s) hs]
      apply integral_congr_ae
      filter_upwards with z
      have he (y : Fin n → ℝ) : F s (Fin.snoc y z) =
          (waveKernel (t-s) (x-z) * V z) * (physicalOrderedKernel n s z y * ∏ j, V (y j)) := by
        simp only [F,K,Q,Fin.snoc_last,Fin.init_snoc,Fin.prod_univ_castSucc,Fin.snoc_castSucc]
        ring
      simp_rw [he]
      rw [integral_const_mul, mul_assoc]
      rfl

private theorem wave_shift_mass {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (∫ z : ℝ, waveKernel r (x-z)) = r := by
  rw [integral_sub_left_eq_self (waveKernel r) volume x]
  simp only [waveKernel, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (by linarith : 0 ≤ r - -r), smul_eq_mul]
  ring

private theorem wave_pos (r z : ℝ) : 0 ≤ waveKernel r z :=
  indicator_nonneg (fun _ _ => by positivity) _

private theorem wave_meas (t x : ℝ) : Measurable (fun p : ℝ × ℝ => waveKernel (t-p.1) (x-p.2)) := by
  have h : MeasurableSet {p : ℝ × ℝ | -(t-p.1) < x-p.2 ∧ x-p.2 < t-p.1} := by
    exact (measurableSet_lt (measurable_const.sub measurable_fst).neg (measurable_const.sub measurable_snd)).inter
      (measurableSet_lt (measurable_const.sub measurable_snd) (measurable_const.sub measurable_fst))
  exact measurable_const.indicator h

private theorem wave_joint_integrable {t : ℝ} (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => waveKernel (t-p.1) (x-p.2))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  apply (integrable_prod_iff (wave_meas t x).aestronglyMeasurable).mpr
  refine ⟨.of_forall fun s => (waveKernel_integrable (t-s)).comp_sub_left x, ?_⟩
  have hm : IntegrableOn (fun s : ℝ => t-s) (Ioc 0 t) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply hm.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  simp only [Real.norm_of_nonneg (wave_pos ..), wave_shift_mass (sub_nonneg.mpr hs.2)]

private theorem time_ae {t : ℝ} :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc 0 t)).prod volume, p.1 ∈ Ioc 0 t :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

/-- The physical kernel series, including the initial constant, satisfies the
full-space mild equation for every bounded measurable real potential. -/
theorem potentialPicard_mild {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ x, ‖V x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    potentialPicard V t x = 1 + potentialWaveDuhamel V (potentialPicard V) t x := by
  let μ := (volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ)
  let K (p : ℝ × ℝ) := waveKernel (t-p.1) (x-p.2)
  let c (n : ℕ) := M^n * t^(2*n) / (2*n).factorial
  let F (n : ℕ) (p : ℝ × ℝ) := K p * (V p.2 * potentialPicardTerm V n p.1 p.2)
  let G (p : ℝ × ℝ) := K p * (V p.2 * potentialPicard V p.1 p.2)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hK : Integrable K μ := wave_joint_integrable x
  have hK₀ (p) : 0 ≤ K p := wave_pos ..
  have hsum : Summable c := (hasSum_potentialPicard_majorant hM₀ t).summable
  have hc (n : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 t) (z : ℝ) : ‖potentialPicardTerm V n s z‖ ≤ c n := by
    apply (potentialPicardTerm_norm_le hV hM n hs.1.le z).trans
    dsimp [c]; gcongr
    · exact hs.1.le
    · exact hs.2
  have hF (n : ℕ) : Integrable (F n) μ := hK.mul_bdd
    ((hV.comp measurable_snd).mul (potentialPicardTerm_measurable hV n)).aestronglyMeasurable
    ((time_ae (t := t)).mono fun p hp => by
      rw [norm_mul]; exact mul_le_mul (hM _) (hc n hp _) (norm_nonneg _) hM₀)
  have hG : Integrable G μ := hK.mul_bdd
    ((hV.comp measurable_snd).mul (potentialPicard_measurable hV)).aestronglyMeasurable
    ((time_ae (t := t)).mono fun p hp => by
      rw [norm_mul]
      exact mul_le_mul (hM _) ((norm_tsum_le_tsum_norm
        (potentialPicardTerm_summable_norm hV hM hp.1.le p.2)).trans ((potentialPicardTerm_summable_norm hV hM
        hp.1.le p.2).tsum_le_tsum (fun n => hc n hp _) hsum)) (norm_nonneg _) hM₀)
  have hs : HasSum (fun n => ∫ p, F n p ∂μ) (∫ p, G p ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (fun n p => K p * M * c n)
    · exact fun n => (hF n).aestronglyMeasurable
    · intro n
      filter_upwards [time_ae (t := t)] with p hp
      change ‖K p * (V p.2 * potentialPicardTerm V n p.1 p.2)‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hK₀ p), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hc n hp _) (norm_nonneg _) hM₀) (hK₀ p)
    · exact .of_forall fun p => hsum.mul_left _
    · simp_rw [hsum.tsum_mul_left]
      exact (hK.mul_const M).mul_const _
    · filter_upwards [time_ae (t := t)] with p hp
      exact (((potentialPicardTerm_summable_norm hV hM hp.1.le p.2).of_norm.hasSum.mul_left
        (V p.2)).mul_left (K p))
  have hshift (n : ℕ) : (∫ p, F n p ∂μ) = potentialPicardTerm V (n+1) t x := by
    rw [potentialPicardTerm_succ hV hM n ht x]
    exact integral_prod (F n) (hF n)
  have he : (∫ p, G p ∂μ) = potentialWaveDuhamel V (potentialPicard V) t x :=
    integral_prod G hG
  have hsplit := (potentialPicardTerm_summable_norm hV hM ht x).of_norm.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, potentialPicardTerm_zero, ← funext hshift, hs.tsum_eq, he] at hsplit
  exact hsplit.symm

private theorem bounded_wave_integrable {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ x, ‖V x‖ ≤ M) {u : ℝ → ℝ → ℝ} (hu : Measurable (Function.uncurry u))
    {t A : ℝ} (hA : ∀ s ∈ Ioc 0 t, ∀ z, ‖u s z‖ ≤ A) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => waveKernel (t-p.1) (x-p.2) * (V p.2*u p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod volume) :=
  (wave_joint_integrable x).mul_bdd ((hV.comp measurable_snd).mul hu).aestronglyMeasurable
    (time_ae.mono fun p hp => by
      rw [norm_mul]
      exact mul_le_mul (hM _) (hA p.1 hp p.2) (norm_nonneg _) ((norm_nonneg _).trans (hM 0)))

private theorem potentialWaveDuhamel_sub {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ x, ‖V x‖ ≤ M) {u v : ℝ → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    {t A B : ℝ} (hA : ∀ s ∈ Ioc 0 t, ∀ z, ‖u s z‖ ≤ A)
    (hB : ∀ s ∈ Ioc 0 t, ∀ z, ‖v s z‖ ≤ B) (x : ℝ) :
    potentialWaveDuhamel V u t x - potentialWaveDuhamel V v t x =
      potentialWaveDuhamel V (fun s z => u s z - v s z) t x := by
  let K (p : ℝ × ℝ) := waveKernel (t-p.1) (x-p.2)
  let F (p : ℝ × ℝ) := K p * (V p.2 * u p.1 p.2)
  let G (p : ℝ × ℝ) := K p * (V p.2 * v p.1 p.2)
  have hF := bounded_wave_integrable hV hM hu hA x
  have hG := bounded_wave_integrable hV hM hv hB x
  unfold potentialWaveDuhamel
  rw [← integral_prod F hF, ← integral_prod G hG, ← integral_sub hF hG]
  rw [integral_prod (fun p => F p - G p) (hF.sub hG)]
  apply integral_congr_ae
  exact .of_forall fun s => integral_congr_ae (.of_forall fun z => by dsimp [F,G,K]; ring)

/-- Uniqueness on a finite closed time strip, using factorial decay of
iterated Volterra estimates. Values after T play no role. -/
theorem potentialWave_mild_unique {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {u v : ℝ → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    {T : ℝ} (hT : 0 ≤ T) {A B : ℝ}
    (hA : ∀ s ∈ Icc 0 T, ∀ z, ‖u s z‖ ≤ A) (hB : ∀ s ∈ Icc 0 T, ∀ z, ‖v s z‖ ≤ B)
    (heu : ∀ s ∈ Icc 0 T, ∀ z, u s z = 1 + potentialWaveDuhamel V u s z)
    (hev : ∀ s ∈ Icc 0 T, ∀ z, v s z = 1 + potentialWaveDuhamel V v s z) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  let D (s y : ℝ) := u s y - v s y
  let C := A+B
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hC : 0 ≤ C := add_nonneg ((norm_nonneg _).trans (hA 0 ⟨le_rfl,hT⟩ 0))
    ((norm_nonneg _).trans (hB 0 ⟨le_rfl,hT⟩ 0))
  have he {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : D t x = potentialWaveDuhamel V D t x := by
    change u t x-v t x = _
    rw [heu t ht x, hev t ht x, add_sub_add_left_eq_sub]
    exact potentialWaveDuhamel_sub hV hM hu hv (fun s hs => hA s ⟨hs.1.le,hs.2.trans ht.2⟩)
      (fun s hs => hB s ⟨hs.1.le,hs.2.trans ht.2⟩) x
  let L := T*M
  have hL : 0 ≤ L := mul_nonneg hT hM₀
  have hb (n : ℕ) : ∀ t ∈ Icc 0 T, ∀ x, ‖D t x‖ ≤ (C * L^n / n.factorial) * t^n := by
    induction n with
    | zero =>
      intro t ht x
      simpa [D,C] using (norm_sub_le (u t x) (v t x)).trans (add_le_add (hA _ ht x) (hB _ ht x))
    | succ n ih =>
      intro t ht x
      let b := C * L^n / n.factorial
      have hb₀ : 0 ≤ b := by dsimp [b]; positivity
      have hmono {s : ℝ} (hs : s ∈ Ioc 0 t) :
          ‖∫ z, waveKernel (t-s) (x-z) * (V z * D s z)‖ ≤ L*b*s^n := by
        have hext : ∀ z, ‖waveKernel (t-s) (x-z) * (V z * D s z)‖ ≤
            waveKernel (t-s) (x-z) * (M * (b*s^n)) := by
          intro z
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (wave_pos ..)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (ih s ⟨hs.1.le,hs.2.trans ht.2⟩ z)
            (norm_nonneg _) hM₀) (wave_pos ..)
        apply (norm_integral_le_of_norm_le (((waveKernel_integrable (t-s)).comp_sub_left x).mul_const
          (M * (b*s^n))) (.of_forall hext)).trans
        rw [integral_mul_const, wave_shift_mass (sub_nonneg.mpr hs.2)]
        calc
          _ ≤ T*(M*(b*s^n)) := mul_le_mul_of_nonneg_right (by linarith [hs.1,ht.2]) (mul_nonneg hM₀ (mul_nonneg hb₀ (pow_nonneg hs.1.le _)))
          _ = _ := by dsimp [L]; ring
      rw [he ht x]
      have hi : IntegrableOn (fun s : ℝ => L*b*s^n) (Ioc 0 t) :=
        (show Continuous (fun s : ℝ => L*b*s^n) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      apply (norm_integral_le_of_norm_le hi ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
        (fun _ hs => hmono hs))).trans_eq
      rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const_mul, integral_pow]
      dsimp [b]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ L, div_mul_eq_div_div_swap]
      ring
  intro t ht x
  have heach (n : ℕ) : ‖D t x‖ ≤ C*((L*t)^n / n.factorial) := by
    rw [mul_pow]
    convert hb n t ht x using 1
    ring
  have hzero : Tendsto (fun n : ℕ => C*((L*t)^n / n.factorial)) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (L*t)).tendsto_atTop_zero.const_mul C
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hzero heach) (norm_nonneg _)))

/-- Every bounded jointly measurable mild solution on [0,T] agrees
pointwise with the series of the ordered physical kernels there. -/
theorem potentialPicard_unique_on_strip {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {u : ℝ → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) {T : ℝ} (hT : 0 ≤ T) {A : ℝ}
    (hA : ∀ s ∈ Icc 0 T, ∀ z, ‖u s z‖ ≤ A)
    (heu : ∀ s ∈ Icc 0 T, ∀ z, u s z = 1 + potentialWaveDuhamel V u s z) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = potentialPicard V t x := by
  apply potentialWave_mild_unique (v := potentialPicard V) hV hM hu (potentialPicard_measurable hV) hT hA
    (B := Real.cosh (T * Real.sqrt M)) _ heu
  · exact fun s hs z => potentialPicard_mild hV hM hs.1 z
  · intro s hs z
    apply (potentialPicard_norm_le_cosh hV hM hs.1 z).trans
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hs.1 (Real.sqrt_nonneg _)), abs_of_nonneg (mul_nonneg hT (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _)

end WXZ
