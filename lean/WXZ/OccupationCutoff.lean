import WXZ.Occupation
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability in the path sample, both times, and the frequency cutoff. -/
noncomputable section
open MeasureTheory Set Complex
open scoped Interval ComplexConjugate
namespace WXZ.Occupation

variable {A : Type*} [MeasurableSpace A]

private theorem measurable_interval {f : A × ℝ → ℂ} (hf : Measurable f)
    {a b : A → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun z => ∫ y in a z..b z, f (z,y) := by
  have part {u v : A → ℝ} (hu : Measurable u) (hv : Measurable v) :
      Measurable fun z => ∫ y in Ioc (u z) (v z), f (z,y) := by
    let S : Set (A × ℝ) := {p | u p.1 < p.2 ∧ p.2 ≤ v p.1}
    have hS : MeasurableSet S :=
      (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hv.comp measurable_fst))
    have h := ((hf.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    convert h using 1
    funext z
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact (part ha hb).sub (part hb ha)

/-- Jointly measurable evaluation of the occupation multiplier. -/
theorem measurable_multiplier {p : A × ℝ → ℝ} (hp : Measurable p)
    {t ξ : A → ℝ} (ht : Measurable t) (hξ : Measurable ξ) :
    Measurable fun z => multiplier (fun r => p (z,r)) (t z) (ξ z) := by
  unfold multiplier
  apply measurable_interval (f := fun w : A × ℝ => Complex.exp (((ξ w.1 * p w : ℝ) : ℂ) * I)) _ measurable_const ht
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp ((hξ.comp measurable_fst).mul hp)).mul_const I)

/-- The same statement for a variable symmetric cutoff, including random times. -/
theorem measurable_interaction {H : ℝ} {p q : A × ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    {R s t : A → ℝ} (hR : Measurable R) (hs : Measurable s) (ht : Measurable t) :
    Measurable fun z => interaction H (R z) (fun r => p (z,r)) (fun r => q (z,r)) (s z) (t z) := by
  unfold interaction
  let f := fun w : A × ℝ => ((|w.2| ^ (1-2*H) : ℝ) : ℂ) * multiplier (fun r => p (w.1,r)) (s w.1) w.2 * conj (multiplier (fun r => q (w.1,r)) (t w.1) w.2)
  have lift (f : A × ℝ → ℝ) (hf : Measurable f) :
      Measurable (fun w : (A × ℝ) × ℝ => f (w.1.1,w.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable f := ((Complex.continuous_ofReal.measurable.comp
    (show Measurable (fun w : A × ℝ => |w.2| ^ (1-2*H)) by fun_prop)).mul
    (measurable_multiplier (lift p hp) (hs.comp measurable_fst) measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp
      (measurable_multiplier (lift q hq) (ht.comp measurable_fst) measurable_snd))
  exact (measurable_interval hm hR.neg hR).const_smul (1 / (2 * Real.pi : ℝ))

private theorem interval_conj (f : ℝ → ℂ) (a b : ℝ) :
    conj (∫ y in a..b, f y) = ∫ y in a..b, conj (f y) := by
  simp only [intervalIntegral, map_sub, integral_conj]

theorem multiplier_neg_frequency (p : ℝ → ℝ) (s ξ : ℝ) :
    multiplier p s (-ξ) = conj (multiplier p s ξ) := by
  unfold multiplier
  rw [interval_conj]
  congr 1
  ext r
  rw [← Complex.exp_conj]
  simp [Complex.exp_neg]

/-- Integrating over the symmetric band gives a real scalar, even for two distinct paths. -/
theorem interaction_conj (H R : ℝ) (p q : ℝ → ℝ) (s t : ℝ) :
    conj (interaction H R p q s t) = interaction H R p q s t := by
  unfold interaction
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, interval_conj,
    starRingEnd_self_apply]
  congr 1
  let f (ξ : ℝ) := ((|ξ| ^ (1-2*H) : ℝ) : ℂ) * multiplier p s ξ * conj (multiplier q t ξ)
  have he (ξ : ℝ) : f (-ξ) = conj (f ξ) := by
    simp [f, multiplier_neg_frequency]
  calc
    _ = ∫ ξ in -R..R, f (-ξ) := by
      apply intervalIntegral.integral_congr
      intro ξ _
      simpa [f] using (he ξ).symm
    _ = _ := by simpa [f] using (intervalIntegral.integral_comp_neg f (a := -R) (b := R))

end WXZ.Occupation
