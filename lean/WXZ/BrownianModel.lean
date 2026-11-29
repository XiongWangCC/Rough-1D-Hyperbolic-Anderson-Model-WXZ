import WXZ.OccupationCutoff
import BrownianMotion.Gaussian.BrownianMotion
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Integration

/-! Two standard Brownian paths and two independent unit exponential clocks for the WXZ cutoff. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WXZ.BrownianModel

abbrev Index := Sum (Fin 2) (Fin 2)
def Factor : Index → Type
  | .inl _ => ℝ≥0 → ℝ
  | .inr _ => ℝ

instance factorMeasurable (i : Index) : MeasurableSpace (Factor i) := by
  cases i <;> unfold Factor <;> infer_instance

def marginal : (i : Index) → Measure (Factor i)
  | .inl _ => gaussianLimit
  | .inr _ => expMeasure 1

instance marginalProbability (i : Index) : IsProbabilityMeasure (marginal i) := by
  cases i with
  | inl i => exact inferInstanceAs (IsProbabilityMeasure gaussianLimit)
  | inr i => exact isProbabilityMeasure_expMeasure zero_lt_one

abbrev Sample := (i : Index) → Factor i
def law : Measure Sample := Measure.pi marginal
instance : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure (Measure.pi marginal))

def path (i : Fin 2) (t : ℝ≥0) (ω : Sample) : ℝ := brownian t (ω (.inl i))
def clock (i : Fin 2) (ω : Sample) : ℝ := ω (.inr i)

private theorem coordinateLaw (i : Index) : HasLaw (Function.eval i) (marginal i) law :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval marginal i).map_eq⟩

theorem path_isBrownian (i : Fin 2) : IsBrownianReal (path i) law where
  hasLaw J := (isBrownianReal_brownian.hasLaw J).comp (coordinateLaw (.inl i))
  cont := .of_forall fun ω => continuous_brownian (ω (.inl i))

theorem measurable_path (i : Fin 2) : Measurable (Function.uncurry (path i)) :=
  measurable_brownian_uncurry.comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))

theorem clock_law (i : Fin 2) : HasLaw (clock i) (expMeasure 1) law := coordinateLaw (.inr i)

def observation : (i : Index) → Factor i → Factor i
  | .inl _ => fun ω t => brownian t ω
  | .inr _ => id

/-- Joint independence of the two entire observed processes and the two clocks. -/
theorem independent : iIndepFun (fun i (ω : Sample) => observation i (ω i)) law := by
  apply iIndepFun_pi
  intro i
  cases i with
  | inl _ => exact (Measurable.of_eval measurable_brownian).aemeasurable
  | inr _ => exact measurable_id.aemeasurable

/-- Extend the time coordinate to the real line for the interval-integral API. -/
def realPath (i : Fin 2) (ω : Sample) (t : ℝ) := path i t.toNNReal ω

theorem measurable_realPath (i : Fin 2) : Measurable (Function.uncurry (realPath i)) :=
  (measurable_path i).comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)

def cutoff (H R s t : ℝ) (ω : Sample) : ℝ :=
  (Occupation.interaction H R (realPath 0 ω) (realPath 1 ω) s t).re

theorem ofReal_cutoff (H R s t : ℝ) (ω : Sample) :
    (cutoff H R s t ω : ℂ) = Occupation.interaction H R (realPath 0 ω) (realPath 1 ω) s t :=
  Complex.conj_eq_iff_re.mp (Occupation.interaction_conj ..)

theorem measurable_cutoff {A : Type*} [MeasurableSpace A] {ω : A → Sample} (hω : Measurable ω)
    {H : ℝ} {R s t : A → ℝ} (hR : Measurable R) (hs : Measurable s) (ht : Measurable t) :
    Measurable fun z => cutoff H (R z) (s z) (t z) (ω z) := by
  have hp (i : Fin 2) : Measurable (fun w : A × ℝ => realPath i (ω w.1) w.2) :=
    (measurable_realPath i).comp ((hω.comp measurable_fst).prodMk measurable_snd)
  exact Complex.continuous_re.measurable.comp (Occupation.measurable_interaction (hp 0) (hp 1) hR hs ht)

def killedCutoff (H R : ℝ) (ω : Sample) := cutoff H R (clock 0 ω) (clock 1 ω) ω

theorem measurable_killedCutoff (H R : ℝ) : Measurable (killedCutoff H R) :=
  measurable_cutoff measurable_id measurable_const (measurable_pi_apply _) (measurable_pi_apply _)

theorem clock_pos_ae (i : Fin 2) : ∀ᵐ ω ∂law, 0 < clock i ω := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h := (clock_law i).measure_eq (p := fun x : ℝ => x ≤ 0) measurableSet_Iic
  change law {ω | clock i ω ≤ 0} = expMeasure 1 (Iic 0) at h
  rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one] at h
  simpa [ae_iff, not_lt, Set.preimage, Iic] using h

/-- The nonnegative one-path occupation energy at the finite cutoff. -/
def selfCutoff (H R s : ℝ) (i : Fin 2) (ω : Sample) : ℝ :=
  (Occupation.interaction H R (realPath i ω) (realPath i ω) s s).re

theorem measurable_selfCutoff {A : Type*} [MeasurableSpace A] {ω : A → Sample} (hω : Measurable ω)
    {H : ℝ} {R s : A → ℝ} (hR : Measurable R) (hs : Measurable s) (i : Fin 2) :
    Measurable fun z => selfCutoff H (R z) (s z) i (ω z) := by
  have hp : Measurable (fun w : A × ℝ => realPath i (ω w.1) w.2) :=
    (measurable_realPath i).comp ((hω.comp measurable_fst).prodMk measurable_snd)
  exact Complex.continuous_re.measurable.comp (Occupation.measurable_interaction hp hp hR hs hs)

theorem selfCutoff_nonneg (H : ℝ) {R : ℝ} (hR : 0 ≤ R) (s : ℝ) (i : Fin 2) (ω : Sample) :
    0 ≤ selfCutoff H R s i ω := by
  let m := Occupation.multiplier (realPath i ω) s
  have h (ξ : ℝ) : ((|ξ| ^ (1-2*H) : ℝ) : ℂ) * m ξ * starRingEnd ℂ (m ξ) =
      ((|ξ| ^ (1-2*H) * ‖m ξ‖^2 : ℝ) : ℂ) := by
    rw [mul_assoc, RCLike.mul_conj]
    push_cast
    rfl
  unfold selfCutoff Occupation.interaction
  change 0 ≤ ((1 / (2 * Real.pi) : ℝ) • ∫ ξ in -R..R,
    ((|ξ| ^ (1-2*H) : ℝ) : ℂ) * m ξ * starRingEnd ℂ (m ξ)).re
  simp_rw [h]
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity))

/-- Fourier factors for every ordered list of Brownian increments, including coincident times.
The real Gaussian factors are the starting point for the time-simplex moment integrals. -/
theorem ordered_increment_characters (i : Fin 2) {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : Monotone t) (ξ : Fin n → ℝ) :
    (∫ ω, ∏ j, Complex.exp ((ξ j : ℂ) *
      ↑(path i (t j.succ) ω - path i (t j.castSucc) ω) * Complex.I) ∂law) =
      ∏ j, ↑(Real.exp (-((t j.succ : ℝ) - (t j.castSucc : ℝ)) * (ξ j)^2 / 2)) := by
  let X := fun (j : Fin n) (ω : Sample) => path i (t j.succ) ω - path i (t j.castSucc) ω
  let f := fun (j : Fin n) (x : ℝ) => Complex.exp ((ξ j : ℂ) * x * Complex.I)
  have hX (j : Fin n) : HasLaw (X j) (gaussianReal 0 (nndist (t j.succ : ℝ) (t j.castSucc : ℝ))) law := (path_isBrownian i).hasLaw_sub (t j.succ) (t j.castSucc)
  have hf (j : Fin n) : Continuous (f j) := by unfold f; fun_prop
  change (∫ ω, ∏ j, f j (X j ω) ∂law) = _
  rw [((path_isBrownian i).hasIndepIncrements n t ht).integral_fun_prod_comp
    (f := f) (fun j => (hX j).aemeasurable) (fun j => (hf j).aestronglyMeasurable)]
  apply Finset.prod_congr rfl
  intro j _
  change (∫ ω, (f j ∘ X j) ω ∂law) = _
  rw [(hX j).integral_comp (hf j).aestronglyMeasurable]
  change (∫ x : ℝ, Complex.exp ((ξ j : ℂ) * x * Complex.I) ∂_) = _
  rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
  have hle : (t j.castSucc : ℝ) ≤ t j.succ := ht (Fin.castSucc_le_succ j)
  simp [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  ring_nf

end WXZ.BrownianModel
