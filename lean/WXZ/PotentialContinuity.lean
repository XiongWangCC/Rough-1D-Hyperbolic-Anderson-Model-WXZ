import WXZ.PotentialWaveEquation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint continuity of the physical Picard wave for a bounded measurable potential. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace WXZ

/-- The spatial wave average is a primitive evaluated at the two endpoints of the cone.
The positive part of the radius also covers the vanishing kernel at negative times. -/
theorem waveKernel_integral_eq_interval (r x : ℝ) (f : ℝ → ℝ) :
    (∫ y, waveKernel r (x-y) * f y) =
      (1/2 : ℝ) * ∫ y in (x-max r 0)..(x+max r 0), f y := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    have h : x-y ∈ Ioo (-r) r ↔ y ∈ Ioo (x-r) (x+r) := by
      simp only [mem_Ioo]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    by_cases hy : y ∈ Ioo (x-r) (x+r)
    · simp [waveKernel,hy,h.mpr hy]
    · simp [waveKernel,hy,mt h.mp hy]
  · simp [waveKernel, Ioo_eq_empty_of_le (show r ≤ -r by linarith), max_eq_right (le_of_not_ge hr)]

private theorem spatialWaveAverage_continuous {f : ℝ → ℝ} (hm : Measurable f)
    {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) (s : ℝ) :
    Continuous fun p : ℝ × ℝ => ∫ y, waveKernel (p.1-s) (p.2-y) * f y := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const (c := C)).mono_fun' hm.aestronglyMeasurable (.of_forall hb)
  have hp := intervalIntegral.continuous_primitive hi 0
  have hr : Continuous (fun p : ℝ × ℝ => max (p.1-s) 0) := by fun_prop
  let P (y : ℝ) := ∫ z in (0:ℝ)..y, f z
  have h : (fun p : ℝ × ℝ => ∫ y, waveKernel (p.1-s) (p.2-y) * f y) =
      fun p => (1/2:ℝ) * (P (p.2+max (p.1-s) 0) - P (p.2-max (p.1-s) 0)) := by
    funext p
    rw [waveKernel_integral_eq_interval]
    exact congrArg ((1/2:ℝ) * ·) (intervalIntegral.integral_interval_sub_left
      (hi 0 _) (hi 0 _)).symm
  rw [h]
  exact continuous_const.mul ((hp.comp (continuous_snd.add hr)).sub (hp.comp (continuous_snd.sub hr)))

theorem potentialPicard_of_nonpos (V : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    potentialPicard V t x = 1 := by
  unfold potentialPicard
  rw [tsum_eq_single 0, potentialPicardTerm_zero]
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [potentialPicardTerm, physicalOrderedKernel, Ioc_eq_empty_of_le ht]

/-- The physical wave, extended by its initial value for negative time, is jointly
continuous on the entire time-space plane even for a merely measurable bounded potential. -/
theorem continuous_potentialPicard {V : ℝ → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : ∀ y, ‖V y‖ ≤ M) : Continuous (fun p : ℝ × ℝ => potentialPicard V p.1 p.2) := by
  let g (s y : ℝ) := V y * potentialPicard V s y
  let F (p : ℝ × ℝ) (s : ℝ) := ∫ y, waveKernel (p.1-s) (p.2-y) * g s y
  have hg : Measurable (Function.uncurry g) := (hV.comp measurable_snd).mul (potentialPicard_measurable hV)
  have hm (p : ℝ × ℝ) : Measurable (F p) := by
    have hs : MeasurableSet {q : ℝ × ℝ | -(p.1-q.1) < p.2-q.2 ∧ p.2-q.2 < p.1-q.1} :=
      (measurableSet_lt (measurable_const.sub measurable_fst).neg (measurable_const.sub measurable_snd)).inter
        (measurableSet_lt (measurable_const.sub measurable_snd) (measurable_const.sub measurable_fst))
    have hk : Measurable (fun q : ℝ × ℝ => waveKernel (p.1-q.1) (p.2-q.2)) :=
      measurable_const.indicator hs
    exact ((hk.mul hg).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hzero (p : ℝ × ℝ) {s : ℝ} (hs : p.1 ≤ s) : F p s = 0 := by
    simp only [F, waveKernel, Ioo_eq_empty_of_le (show p.1-s ≤ -(p.1-s) by linarith), indicator_empty, zero_mul, integral_zero]
  rw [continuous_iff_continuousAt]
  intro p
  let T := max p.1 0 + 1
  have hp : p.1 < T := by dsimp [T]; linarith [le_max_left p.1 0]
  have hT : 0 ≤ T := by dsimp [T]; linarith [le_max_right p.1 0]
  let S := {q : ℝ × ℝ | q.1 < T}
  have hn : S ∈ 𝓝 p := (isOpen_lt continuous_fst continuous_const).mem_nhds hp
  let C := M * Real.cosh (T * Real.sqrt M)
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hC : 0 ≤ C := mul_nonneg hM₀ (Real.cosh_pos _).le
  have hb {s : ℝ} (hs : s ∈ Ioc 0 T) (y : ℝ) : ‖g s y‖ ≤ C := by
    change ‖V y * potentialPicard V s y‖ ≤ M * _
    rw [norm_mul]
    apply mul_le_mul (hM y) _ (norm_nonneg _) hM₀
    apply (potentialPicard_norm_le_cosh hV hM hs.1.le y).trans
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hs.1.le (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg hT (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _)
  have hcont : ContinuousOn (fun q => ∫ s in Ioc 0 T, F q s) S := by
    apply continuousOn_of_dominated (bound := fun _ => T*C)
    · exact fun q _ => (hm q).aestronglyMeasurable
    · intro q hq
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      change ‖∫ y, waveKernel (q.1-s) (q.2-y) * g s y‖ ≤ _
      rw [waveKernel_integral_eq_interval,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      let r := max (q.1-s) 0
      have hr : 0 ≤ r := le_max_right _ _
      have hrT : r ≤ T := max_le (by change q.1 < T at hq; linarith [hs.1]) hT
      have hl := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := q.2-r) (b := q.2+r) (fun y _ => hb hs y)
      rw [show q.2+r-(q.2-r) = 2*r by ring, abs_of_nonneg (by positivity)] at hl
      change 1/2 * ‖∫ y in (q.2-r)..(q.2+r), g s y‖ ≤ _
      nlinarith [mul_le_mul_of_nonneg_right hrT hC]
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      have hgs : Measurable (g s) := hg.comp (measurable_const.prodMk measurable_id)
      exact (spatialWaveAverage_continuous hgs (hb hs) s).continuousOn
  have he : (fun q : ℝ × ℝ => potentialPicard V q.1 q.2) =ᶠ[𝓝 p]
      fun q => 1 + ∫ s in Ioc 0 T, F q s := by
    filter_upwards [hn] with q hq
    have hlt : q.1 ≤ T := le_of_lt hq
    have heq : (∫ s in Ioc 0 T, F q s) = ∫ s in Ioc 0 q.1, F q s := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hlt)
      intro s hs
      apply hzero
      by_contra! h
      exact hs.2 ⟨hs.1.1, h.le⟩
    rw [heq]
    by_cases ht : 0 ≤ q.1
    · exact potentialPicard_mild hV hM ht _
    · simp [potentialPicard_of_nonpos V (le_of_not_ge ht), Ioc_eq_empty_of_le (le_of_not_ge ht)]
  exact (continuousAt_congr he).mpr (continuousAt_const.add (hcont.continuousAt hn))

theorem continuousOn_potentialPicard {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hM : ∀ y, ‖V y‖ ≤ M) : ContinuousOn (fun p : ℝ × ℝ => potentialPicard V p.1 p.2)
      (Ici 0 ×ˢ univ) := (continuous_potentialPicard hV hM).continuousOn

end WXZ
