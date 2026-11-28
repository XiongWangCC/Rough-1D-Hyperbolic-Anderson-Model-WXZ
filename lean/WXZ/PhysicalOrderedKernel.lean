import WXZ.WaveFourier
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The ordered physical wave kernels of equation `ker_w`. The last coordinate
is the latest spatial integration variable. -/

noncomputable section

open MeasureTheory Set Real

namespace WXZ

def physicalOrderedKernel : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 1
  | n+1, t, x, y =>
      ∫ s in Ioc 0 t, waveKernel (t - s) (x - y (Fin.last n)) *
        physicalOrderedKernel n s (y (Fin.last n)) (Fin.init y)

@[simp] theorem physicalOrderedKernel_zero (t x : ℝ) (y : Fin 0 → ℝ) :
    physicalOrderedKernel 0 t x y = 1 := rfl

@[simp] theorem physicalOrderedKernel_succ_snoc (n : ℕ) (t x z : ℝ) (y : Fin n → ℝ) :
    physicalOrderedKernel (n+1) t x (Fin.snoc y z) =
      ∫ s in Ioc 0 t, waveKernel (t-s) (x-z) * physicalOrderedKernel n s z y := by
  simp [physicalOrderedKernel]

@[simp] theorem physicalOrderedKernel_time_zero (n : ℕ) (x : ℝ) (y : Fin (n+1) → ℝ) :
    physicalOrderedKernel (n+1) 0 x y = 0 := by simp [physicalOrderedKernel]

private theorem measurable_wave : Measurable (fun p : ℝ × ℝ => waveKernel p.1 p.2) := by
  have h : MeasurableSet {p : ℝ × ℝ | -p.1 < p.2 ∧ p.2 < p.1} :=
    (measurableSet_lt measurable_fst.neg measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  exact (measurable_const.indicator h : Measurable
    ({p : ℝ × ℝ | -p.1 < p.2 ∧ p.2 < p.1}.indicator (fun _ => (1/2 : ℝ))))

theorem physicalOrderedKernel_nonneg (n : ℕ) (t x : ℝ) (y : Fin n → ℝ) :
    0 ≤ physicalOrderedKernel n t x y := by
  induction n generalizing t x with
  | zero => simp
  | succ n ih =>
    apply integral_nonneg
    intro s
    exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
      (ih s (y (Fin.last n)) (Fin.init y))

theorem physicalOrderedKernel_measurable (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) => physicalOrderedKernel n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let f := fun q : (ℝ × ℝ × (Fin (n+1) → ℝ)) × ℝ =>
      waveKernel (q.1.1-q.2) (q.1.2.1-q.1.2.2 (Fin.last n)) *
        physicalOrderedKernel n q.2 (q.1.2.2 (Fin.last n)) (Fin.init q.1.2.2)
    have hf : Measurable f := by
      apply Measurable.mul
      · exact measurable_wave.comp (f := fun q : (ℝ × ℝ × (Fin (n+1) → ℝ)) × ℝ =>
          (q.1.1-q.2, q.1.2.1-q.1.2.2 (Fin.last n))) (by fun_prop)
      · exact ih.comp (f := fun q : (ℝ × ℝ × (Fin (n+1) → ℝ)) × ℝ =>
          (q.2,q.1.2.2 (Fin.last n),Fin.init q.1.2.2)) (by unfold Fin.init; fun_prop)
    let A := {q : (ℝ × ℝ × (Fin (n+1) → ℝ)) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1}
    have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    convert ((hf.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable using 1
    funext p
    rw [physicalOrderedKernel, ← integral_indicator measurableSet_Ioc]
    rfl

/-- The measure-preserving separation of the last spatial coordinate. -/
theorem volume_preserving_last_init (n : ℕ) :
    MeasurePreserving (fun y : Fin (n+1) → ℝ => (y (Fin.last n), Fin.init y)) volume volume := by
  convert volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n) using 1
  ext y
  · rfl
  · rename_i i
    change y i.castSucc = y ((Fin.last n).succAbove i)
    rw [Fin.succAbove_last]

private theorem wave_mass (r x : ℝ) (hr : 0 ≤ r) :
    (∫ z : ℝ, waveKernel r (x-z)) = r := by
  rw [integral_sub_left_eq_self (waveKernel r) volume x]
  simp only [waveKernel, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (by linarith : 0 ≤ r - -r), smul_eq_mul]
  ring

private theorem time_mass (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioc 0 t, (t-s) * (s^k / k.factorial)) =
        t ^ (k+2) / (k+2).factorial := by
  rw [← intervalIntegral.integral_of_le ht]
  have h (s : ℝ) : (t-s)*(s^k / k.factorial) =
      (t*s^k - s^(k+1)) / k.factorial := by rw [pow_succ]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (f := fun s : ℝ => t*s^k) (g := fun s : ℝ => s^(k+1))
    ((by fun_prop : Continuous (fun s : ℝ => t*s^k)).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun s : ℝ => s^(k+1))).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [pow_succ t (k+1), pow_succ t k]
  field_simp
  ring

private def stepIntegrand (n : ℕ) (t x : ℝ) (p : ℝ × (Fin (n+1) → ℝ)) : ℝ :=
  waveKernel (t-p.1) (x-p.2 (Fin.last n)) *
    physicalOrderedKernel n p.1 (p.2 (Fin.last n)) (Fin.init p.2)

private theorem measurable_step (n : ℕ) (t x : ℝ) : Measurable (stepIntegrand n t x) := by
  apply Measurable.mul
  · exact measurable_wave.comp (f := fun p : ℝ × (Fin (n+1) → ℝ) =>
      (t-p.1,x-p.2 (Fin.last n))) (by fun_prop)
  · exact (physicalOrderedKernel_measurable n).comp (f := fun p : ℝ × (Fin (n+1) → ℝ) =>
      (p.1,p.2 (Fin.last n),Fin.init p.2)) (by unfold Fin.init; fun_prop)

private theorem step_nonneg (n : ℕ) (t x : ℝ) (p : ℝ × (Fin (n+1) → ℝ)) :
    0 ≤ stepIntegrand n t x p := by
  exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
    (physicalOrderedKernel_nonneg n _ _ _)

private theorem step_bound (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ)
    (y : Fin (n+1) → ℝ)
    (h : physicalOrderedKernel n s (y (Fin.last n)) (Fin.init y) ≤ s^n) :
    stepIntegrand n t x (s,y) ≤ t^n := by
  have hw : waveKernel (t-s) (x-y (Fin.last n)) ≤ 1 := by
    unfold waveKernel
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  exact (mul_le_of_le_one_left (physicalOrderedKernel_nonneg n _ _ _) hw).trans
    (h.trans (pow_le_pow_left₀ hs hst n))

private theorem timeSection_integrable (n : ℕ) {t : ℝ} (_ht : 0 ≤ t) (x : ℝ)
    (y : Fin (n+1) → ℝ)
    (h : ∀ s ∈ Ioc 0 t, physicalOrderedKernel n s (y (Fin.last n)) (Fin.init y) ≤ s^n) :
    IntegrableOn (fun s => stepIntegrand n t x (s,y)) (Ioc 0 t) := by
  apply (integrableOn_const (C := t^n) measure_Ioc_lt_top.ne).mono'
    (((measurable_step n t x).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change ‖stepIntegrand n t x (s,y)‖ ≤ t^n
  rw [Real.norm_of_nonneg (step_nonneg _ _ _ _)]
  exact step_bound n hs.1.le hs.2 x y (h s hs)

/-- A uniform pointwise bound on every bounded time strip ensures that the
physical recursion uses an absolutely integrable time section at every y. -/
theorem physicalOrderedKernel_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (y : Fin n → ℝ) :
    physicalOrderedKernel n t x y ≤ t^n := by
  induction n generalizing t x with
  | zero => simp
  | succ n ih =>
    have H (s : ℝ) (hs : s ∈ Ioc 0 t) :=
      ih hs.1.le (y (Fin.last n)) (Fin.init y)
    calc
      _ ≤ ∫ _s in Ioc 0 t, t^n := by
        apply setIntegral_mono_on (timeSection_integrable n ht x y H)
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
        intro s hs
        exact step_bound n hs.1.le hs.2 x y (H s hs)
      _ = t^(n+1) := by
        simp only [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, pow_succ]
        ring

theorem physicalOrderedKernel_time_integrable (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (y : Fin (n+1) → ℝ) :
    IntegrableOn (fun s => waveKernel (t-s) (x-y (Fin.last n)) *
      physicalOrderedKernel n s (y (Fin.last n)) (Fin.init y)) (Ioc 0 t) :=
  timeSection_integrable n ht x y fun _ hs => physicalOrderedKernel_le n hs.1.le _ _

private theorem spatial_step (n : ℕ) {s t : ℝ} (_hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ)
    (ih : ∀ z, Integrable (physicalOrderedKernel n s z) ∧
      (∫ y, physicalOrderedKernel n s z y) = s ^ (2*n) / (2*n).factorial) :
    Integrable (fun y => stepIntegrand n t x (s,y)) ∧
      (∫ y, stepIntegrand n t x (s,y)) = (t-s) * (s ^ (2*n) / (2*n).factorial) := by
  let F := fun p : ℝ × (Fin n → ℝ) => waveKernel (t-s) (x-p.1) * physicalOrderedKernel n s p.1 p.2
  have hm : Measurable F := by
    apply Measurable.mul
    · exact measurable_wave.comp (f := fun p : ℝ × (Fin n → ℝ) => (t-s,x-p.1)) (by fun_prop)
    · exact (physicalOrderedKernel_measurable n).comp
        (f := fun p : ℝ × (Fin n → ℝ) => (s,p.1,p.2)) (by fun_prop)
  have hpos (p : ℝ × (Fin n → ℝ)) : 0 ≤ F p :=
    mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (physicalOrderedKernel_nonneg n _ _ _)
  have hcalc (z : ℝ) : (∫ y, F (z,y)) = waveKernel (t-s) (x-z) * (s ^ (2*n) / (2*n).factorial) := by
    simp only [F, integral_const_mul, (ih z).2]
  have hiW := (waveKernel_integrable (t-s)).comp_sub_left x
  have hiF : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact .of_forall fun z => (ih z).1.const_mul (waveKernel (t-s) (x-z))
    · simp only [Real.norm_of_nonneg (hpos _), hcalc]
      exact hiW.mul_const _
  have hmp := volume_preserving_last_init n
  refine ⟨(hmp.integrable_comp hm.aestronglyMeasurable).mpr hiF, ?_⟩
  calc
    _ = ∫ p : ℝ × (Fin n → ℝ), F p := by
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
      convert he.integral_comp' F using 1
      apply integral_congr_ae
      filter_upwards with y
      change _ = waveKernel (t-s) (x-y (Fin.last n)) *
        physicalOrderedKernel n s (y (Fin.last n)) (fun i => y ((Fin.last n).succAbove i))
      rw [Fin.succAbove_last]
      rfl
    _ = _ := by
      rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
        integral_prod _ hiF]
      simp only [hcalc, integral_mul_const, wave_mass _ _ (sub_nonneg.mpr hst)]

private theorem time_step (n : ℕ) {t : ℝ} (_ht : 0 ≤ t) (x : ℝ)
    (ih : ∀ s : ℝ, 0 ≤ s → ∀ z, Integrable (physicalOrderedKernel n s z) ∧
      (∫ y, physicalOrderedKernel n s z y) = s ^ (2*n) / (2*n).factorial) :
    Integrable (stepIntegrand n t x) ((volume.restrict (Ioc 0 t)).prod volume) := by
  apply (integrable_prod_iff (measurable_step _ _ _).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (spatial_step n hs.1.le hs.2 x (ih s hs.1.le)).1
  · have hc : Continuous (fun s : ℝ => (t-s) * (s ^ (2*n) / (2*n).factorial)) := by fun_prop
    apply (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro s hs
    simp only [Real.norm_of_nonneg (step_nonneg _ _ _ _)]
    exact (spatial_step n hs.1.le hs.2 x (ih s hs.1.le)).2.symm

private theorem physicalOrderedKernel_integrable_mass (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (physicalOrderedKernel n t x) ∧
      (∫ y, physicalOrderedKernel n t x y) = t ^ (2*n) / (2*n).factorial := by
  induction n generalizing t x with
  | zero =>
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) :=
      Measure.volume_pi_eq_dirac _
    simp [physicalOrderedKernel, hvol, Measure.real]
  | succ n ih =>
    have hi := time_step n ht x (fun s hs z => ih hs z)
    refine ⟨hi.integral_prod_right, ?_⟩
    calc
      _ = ∫ s in Ioc 0 t, ∫ y, stepIntegrand n t x (s,y) :=
        (integral_integral_swap (f := fun s y => stepIntegrand n t x (s,y)) hi).symm
      _ = ∫ s in Ioc 0 t, (t-s) * (s ^ (2*n) / (2*n).factorial) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        exact (spatial_step n hs.1.le hs.2 x (ih hs.1.le)).2
      _ = _ := by simpa only [Nat.mul_succ] using time_mass (2*n) ht

theorem physicalOrderedKernel_integrable (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (physicalOrderedKernel n t x) := (physicalOrderedKernel_integrable_mass n ht x).1

theorem physicalOrderedKernel_mass (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∫ y, physicalOrderedKernel n t x y) = t ^ (2*n) / (2*n).factorial :=
  (physicalOrderedKernel_integrable_mass n ht x).2

theorem physicalOrderedKernel_step_integrable (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun p : ℝ × (Fin (n+1) → ℝ) =>
      waveKernel (t-p.1) (x-p.2 (Fin.last n)) *
        physicalOrderedKernel n p.1 (p.2 (Fin.last n)) (Fin.init p.2))
        ((volume.restrict (Ioc 0 t)).prod volume) :=
  time_step n ht x (fun _ hs z => physicalOrderedKernel_integrable_mass n hs z)

end WXZ
