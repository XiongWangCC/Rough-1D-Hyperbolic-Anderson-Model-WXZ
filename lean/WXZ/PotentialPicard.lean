import WXZ.PhysicalOrderedKernel
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! The physical Picard expansion for a deterministic bounded measurable potential.
At order n the expression uses the ordered wave kernel on ℝⁿ. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace WXZ

/-- The n-th spatial integral on the right-hand side of equation `wave_ser`. -/
def potentialPicardTerm (V : ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, physicalOrderedKernel n t x y * ∏ j, V (y j)

/-- The deterministic field given by the physical Picard series. -/
def potentialPicard (V : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑' n, potentialPicardTerm V n t x

@[simp] theorem potentialPicardTerm_zero (V : ℝ → ℝ) (t x : ℝ) :
    potentialPicardTerm V 0 t x = 1 := by
  have hz : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) :=
    Measure.volume_pi_eq_dirac _
  simp [potentialPicardTerm,hz]

@[simp] theorem potentialPicardTerm_time_zero (V : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    potentialPicardTerm V (n+1) 0 x = 0 := by simp [potentialPicardTerm]

@[simp] theorem potentialPicard_time_zero (V : ℝ → ℝ) (x : ℝ) :
    potentialPicard V 0 x = 1 := by
  unfold potentialPicard
  rw [tsum_eq_single 0, potentialPicardTerm_zero]
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact potentialPicardTerm_time_zero V k x

/-- Joint measurability in time and space of the physical integral at fixed order. -/
theorem potentialPicardTerm_measurable {V : ℝ → ℝ} (hV : Measurable V) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => potentialPicardTerm V n p.1 p.2) := by
  have hk : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => physicalOrderedKernel n p.1.1 p.1.2 p.2) :=
    (physicalOrderedKernel_measurable n).comp (f := fun p : (ℝ × ℝ) × (Fin n → ℝ) => (p.1.1,p.1.2,p.2)) (by fun_prop)
  have hp : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => ∏ j, V (p.2 j)) :=
    Finset.measurable_prod Finset.univ (fun j _ => hV.comp ((measurable_pi_apply j).comp measurable_snd))
  exact (hk.mul hp).stronglyMeasurable.integral_prod_right'.measurable

theorem potentialPicard_measurable {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (fun p : ℝ × ℝ => potentialPicard V p.1 p.2) :=
  Measurable.tsum (fun n => potentialPicardTerm_measurable hV n)

private theorem potential_product_norm {V : ℝ → ℝ} {M : ℝ} (hb : ∀ x, ‖V x‖ ≤ M)
    {n : ℕ} (y : Fin n → ℝ) : ‖∏ j, V (y j)‖ ≤ M^n := by
  simpa only [norm_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg (V (y j))) (fun j _ => hb (y j))

private theorem integrand_norm {V : ℝ → ℝ} {M : ℝ} (hb : ∀ x, ‖V x‖ ≤ M)
    (n : ℕ) (t x : ℝ) (y : Fin n → ℝ) :
    ‖physicalOrderedKernel n t x y * ∏ j, V (y j)‖ ≤ M^n * physicalOrderedKernel n t x y := by
  rw [norm_mul, Real.norm_of_nonneg (physicalOrderedKernel_nonneg ..), mul_comm (M^n)]
  exact mul_le_mul_of_nonneg_left (potential_product_norm hb y) (physicalOrderedKernel_nonneg ..)

/-- The order-n spatial integral exists as a Lebesgue integral, including order zero. -/
theorem potentialPicardTerm_integrable {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun y : Fin n → ℝ => physicalOrderedKernel n t x y * ∏ j, V (y j)) := by
  have hk : Measurable (physicalOrderedKernel n t x) :=
    (physicalOrderedKernel_measurable n).comp (f := fun y => (t,x,y)) (by fun_prop)
  have hp : Measurable (fun y : Fin n → ℝ => ∏ j, V (y j)) :=
    Finset.measurable_prod Finset.univ (fun j _ => hV.comp (measurable_pi_apply j))
  exact ((physicalOrderedKernel_integrable n ht x).const_mul (M^n)).mono'
    (hk.mul hp).aestronglyMeasurable (.of_forall (integrand_norm hb n t x))

/-- The mass of the physical wave kernel gives the factorial bound uniformly in space. -/
theorem potentialPicardTerm_norm_le {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖potentialPicardTerm V n t x‖ ≤ M^n * t^(2*n) / (2*n).factorial := by
  have hi := potentialPicardTerm_integrable hV hb n ht x
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono_ae hi.norm ((physicalOrderedKernel_integrable n ht x).const_mul (M^n))
    (.of_forall (integrand_norm hb n t x))).trans_eq (by
      rw [integral_const_mul,physicalOrderedKernel_mass n ht x,mul_div_assoc])

/-- The positive numerical majorant has exactly the hyperbolic cosine as its sum. -/
theorem hasSum_potentialPicard_majorant {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    HasSum (fun n : ℕ => M^n * t^(2*n) / (2*n).factorial) (Real.cosh (t * Real.sqrt M)) := by
  convert Real.hasSum_cosh (t * Real.sqrt M) using 1
  funext n
  rw [mul_pow, pow_mul (Real.sqrt M), Real.sq_sqrt hM, mul_comm]

/-- The physical Picard series is absolutely summable at every nonnegative time. -/
theorem potentialPicardTerm_summable_norm {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Summable (fun n => ‖potentialPicardTerm V n t x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => potentialPicardTerm_norm_le hV hb n ht x)
    (hasSum_potentialPicard_majorant ((norm_nonneg _).trans (hb 0)) t).summable

/-- Picard sums converge uniformly on each finite time strip and the entire spatial line. -/
theorem potentialPicard_uniform {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) (T : ℝ) :
    TendstoUniformlyOn (fun N (z : ℝ × ℝ) => ∑ n ∈ Finset.range N, potentialPicardTerm V n z.1 z.2)
      (fun z => potentialPicard V z.1 z.2) atTop (Icc 0 T ×ˢ univ) := by
  apply tendstoUniformlyOn_tsum_nat (hasSum_potentialPicard_majorant ((norm_nonneg _).trans (hb 0)) T).summable
  intro n z hz
  apply (potentialPicardTerm_norm_le hV hb n hz.1.1 z.2).trans
  gcongr
  · exact pow_nonneg ((norm_nonneg _).trans (hb 0)) n
  · exact hz.1.1
  · exact hz.1.2

/-- The pointwise hyperbolic cosine bound holds throughout the time half-line. -/
theorem potentialPicard_norm_le_cosh {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖potentialPicard V t x‖ ≤ Real.cosh (t * Real.sqrt M) := by
  have h := hasSum_potentialPicard_majorant ((norm_nonneg _).trans (hb 0)) t
  have hs := potentialPicardTerm_summable_norm hV hb ht x
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (fun n => potentialPicardTerm_norm_le hV hb n ht x) h.summable).trans_eq h.tsum_eq)

theorem potentialPicard_sup_norm_le_cosh {V : ℝ → ℝ} (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ x : ℝ, ‖potentialPicard V t x‖) ≤ Real.cosh (t * Real.sqrt M) :=
  ciSup_le (potentialPicard_norm_le_cosh hV hb ht)

/-- Real Schwartz potentials satisfy the bound with their uniform Schwartz seminorm. -/
theorem potentialPicard_schwartz_bound (V : SchwartzMap ℝ ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖potentialPicard V t x‖ ≤ Real.cosh (t * Real.sqrt (SchwartzMap.seminorm ℝ 0 0 V)) :=
  potentialPicard_norm_le_cosh V.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ V) ht x

end WXZ
