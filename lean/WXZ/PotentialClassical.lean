import WXZ.PotentialContinuity
import WXZ.PotentialClassicalCalculus
import WXZ.PotentialGrowth

/-! Classical regularity and stripwise derivative bounds for the actual Picard field
with a real Schwartz potential. The source is extended constantly in past time
to permit ordinary calculus along each characteristic on the whole line. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
namespace WXZ

private def waveSource (V : ℝ → ℝ) (s x : ℝ) := V x * potentialPicard V (max s 0) x

private def rayMean (Q : ℝ → ℝ → ℝ) (t x : ℝ) := (1/2:ℝ) * (waveRay Q 1 t x + waveRay Q (-1) t x)
private def rayDifference (Q : ℝ → ℝ → ℝ) (t x : ℝ) := (1/2:ℝ) * (waveRay Q 1 t x - waveRay Q (-1) t x)

private def waveSourceX (V : ℝ → ℝ) (s x : ℝ) :=
  deriv V x * potentialPicard V (max s 0) x + V x * rayDifference (waveSource V) (max s 0) x

private theorem continuous_rayMean {Q : ℝ → ℝ → ℝ} (hQ : Continuous Q.uncurry) :
    Continuous (rayMean Q).uncurry :=
  continuous_const.mul ((continuous_waveRay hQ 1).add (continuous_waveRay hQ (-1)))

private theorem continuous_rayDifference {Q : ℝ → ℝ → ℝ} (hQ : Continuous Q.uncurry) :
    Continuous (rayDifference Q).uncurry :=
  continuous_const.mul ((continuous_waveRay hQ 1).sub (continuous_waveRay hQ (-1)))

private theorem continuous_waveSource (V : SchwartzMap ℝ ℝ) : Continuous (waveSource V).uncurry := by
  have hu := continuous_potentialPicard V.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ V)
  exact (V.continuous.comp continuous_snd).mul (hu.comp
    (f := fun p : ℝ × ℝ => (max p.1 0,p.2)) (by fun_prop))

private theorem potentialPicard_cone (V : SchwartzMap ℝ ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    potentialPicard V t x = 1 + waveCone (waveSource V) t x := by
  rw [potentialPicard_mild V.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ V) ht x]
  congr 1
  unfold potentialWaveDuhamel waveCone
  rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [waveKernel_integral_eq_interval (t-s) x (fun z => V z * potentialPicard V s z), max_eq_left (sub_nonneg.mpr hs.2)]
  simp only [waveSource, max_eq_left hs.1.le]

private theorem picard_space (V : SchwartzMap ℝ ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (potentialPicard V t) (rayDifference (waveSource V) t x) x :=
  ((waveCone_hasSpaceDeriv (continuous_waveSource V) t x).const_add 1).congr_of_eventuallyEq
    (.of_forall fun y => potentialPicard_cone V ht y)

private theorem picard_time (V : SchwartzMap ℝ ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivWithinAt (potentialPicard V · x) (rayMean (waveSource V) t x) (Ici 0) t :=
  ((waveCone_hasTimeDeriv (continuous_waveSource V) t x).const_add 1).hasDerivWithinAt.congr_of_mem
    (fun _ hs => potentialPicard_cone V hs x) ht

private theorem source_hasSpaceDeriv (V : SchwartzMap ℝ ℝ) (s x : ℝ) :
    HasDerivAt (waveSource V s) (waveSourceX V s x) x :=
  (V.differentiableAt.hasDerivAt.mul (picard_space V (le_max_right _ _) x))

private theorem continuous_waveSourceX (V : SchwartzMap ℝ ℝ) : Continuous (waveSourceX V).uncurry := by
  have hm : Continuous (fun p : ℝ × ℝ => (max p.1 0, p.2)) := by fun_prop
  have hu := continuous_potentialPicard V.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ V)
  exact (((V.smooth ⊤).continuous_deriv (by simp)).comp continuous_snd |>.mul (hu.comp hm)).add
    ((V.continuous.comp continuous_snd).mul ((continuous_rayDifference (continuous_waveSource V)).comp hm))

private theorem picard_time₂ (V : SchwartzMap ℝ ℝ) (t x : ℝ) :
    HasDerivAt (rayMean (waveSource V) · x)
      (rayDifference (waveSourceX V) t x + waveSource V t x) t := by
  have d (e : ℝ) := waveRay_hasTimeDeriv (continuous_waveSource V) (continuous_waveSourceX V)
    (source_hasSpaceDeriv V) e t x
  convert ((d 1).add (d (-1))).const_mul (1/2:ℝ) using 1 <;> first | rfl | unfold rayDifference; ring

private theorem picard_space₂ (V : SchwartzMap ℝ ℝ) (t x : ℝ) :
    HasDerivAt (rayDifference (waveSource V) t) (rayDifference (waveSourceX V) t x) x := by
  have d (e : ℝ) := waveRay_hasSpaceDeriv (continuous_waveSource V) (continuous_waveSourceX V)
    (source_hasSpaceDeriv V) e t x
  exact ((d 1).sub (d (-1))).const_mul (1/2:ℝ)

private theorem ray_bounds {Q : ℝ → ℝ → ℝ} {T B : ℝ} (hB : ∀ s ∈ Icc 0 T, ∀ x, ‖Q s x‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    ‖rayMean Q t x‖ ≤ B*T ∧ ‖rayDifference Q t x‖ ≤ B*T := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB t ht x)
  have he (e : ℝ) : ‖waveRay Q e t x‖ ≤ B*T := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (fun s hs => hB s ⟨(uIoc_of_le ht.1 ▸ hs).1.le, (uIoc_of_le ht.1 ▸ hs).2.trans ht.2⟩ _)).trans
    rw [sub_zero,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 hb
  have ha := norm_add_le (waveRay Q 1 t x) (waveRay Q (-1) t x)
  have hs := norm_sub_le (waveRay Q 1 t x) (waveRay Q (-1) t x)
  simp only [rayMean,rayDifference,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor <;> linarith [he 1,he (-1)]

private theorem derivative_bounds (V : SchwartzMap ℝ ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ x, ‖rayMean (waveSource V) s x‖ ≤ C ∧
      ‖rayDifference (waveSourceX V) s x + waveSource V s x‖ ≤ C ∧
      ‖rayDifference (waveSource V) s x‖ ≤ C ∧ ‖rayDifference (waveSourceX V) s x‖ ≤ C := by
  let M := SchwartzMap.seminorm ℝ 0 0 V
  let L := SchwartzMap.seminorm ℝ 0 1 V
  let W := Real.cosh (T * Real.sqrt M)
  have hM (x : ℝ) : ‖V x‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ V x
  have hL (x : ℝ) : ‖deriv V x‖ ≤ L := by
    simpa only [pow_zero, one_mul, iteratedDeriv_one] using SchwartzMap.le_seminorm' ℝ 0 1 V x
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hW₀ : 0 ≤ W := (Real.cosh_pos _).le
  have hw (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : ‖potentialPicard V s x‖ ≤ W := by
    apply (potentialPicard_norm_le_cosh V.continuous.measurable hM hs.1 x).trans
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hs.1 (Real.sqrt_nonneg _)),abs_of_nonneg (mul_nonneg hT (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _)
  let B := M*W
  have hb₀ : 0 ≤ B := mul_nonneg hM₀ hW₀
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : ‖waveSource V s x‖ ≤ B := by
    rw [waveSource,max_eq_left hs.1,norm_mul]
    exact mul_le_mul (hM x) (hw s hs x) (norm_nonneg _) hM₀
  let B' := L*W + M*(B*T)
  have hbx (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : ‖waveSourceX V s x‖ ≤ B' := by
    unfold waveSourceX
    rw [max_eq_left hs.1]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hL x) (hw s hs x) (norm_nonneg _) hL₀)
      (mul_le_mul (hM x) (ray_bounds hb hs x).2 (norm_nonneg _) hM₀)
  refine ⟨max (B*T) (B'*T+B), ?_⟩
  intro s hs x
  have hu := ray_bounds hb hs x
  have hu' := (ray_bounds hbx hs x).2
  exact ⟨hu.1.trans (le_max_left ..),
    ((norm_add_le _ _).trans (add_le_add hu' (hb s hs x))).trans (le_max_right ..),
    hu.2.trans (le_max_left ..), hu'.trans ((le_add_of_nonneg_right hb₀).trans (le_max_right ..))⟩

/-- The ordered physical Picard series for every real Schwartz potential has
bounded first and second classical derivatives on finite nonnegative time strips,
and satisfies the wave equation there, including the initial time from the right. -/
theorem hasClassicalPotentialWave (V : SchwartzMap ℝ ℝ) : HasClassicalPotentialWave V := by
  refine ⟨{ timeDeriv := rayMean (waveSource V), timeDeriv₂ := fun t x => rayDifference (waveSourceX V) t x + waveSource V t x,
            spaceDeriv := rayDifference (waveSource V), spaceDeriv₂ := rayDifference (waveSourceX V),
            hasTimeDeriv := fun _ ht x => picard_time V ht x,
            hasTimeDeriv₂ := fun t _ x => (picard_time₂ V t x).hasDerivWithinAt,
            hasSpaceDeriv := fun _ ht x => picard_space V ht x,
            hasSpaceDeriv₂ := fun t _ x => picard_space₂ V t x,
            measurableTimeDeriv := fun t _ => ?_, measurableSpaceDeriv₂ := fun t _ => ?_,
            boundedOnStrips := fun _ hT => derivative_bounds V hT, equation := ?_ }⟩
  · exact ((continuous_rayMean (continuous_waveSource V)).comp
      (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ((continuous_rayDifference (continuous_waveSourceX V)).comp
      (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro t ht x
    simp only [waveSource, max_eq_left ht]

end WXZ
