import WXZ.ChaosCompleteness
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! A parameterized noise-measurable random variable can be represented jointly:
the exceptional set for equality with the prescribed L² variable is taken separately
at each parameter. No measure on parameter space or separability of Ω is needed. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace WXZ
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {P : Measure Ω} {H : ℝ} (W : SpatialGaussianField H P)

private def noiseRepresentative (v : NoiseL2 W) : Ω → ℝ :=
  (lpMeas.aestronglyMeasurable v).mk v.val

private theorem noiseRepresentative_measurable (v : NoiseL2 W) :
    Measurable[W.noiseSigma] (noiseRepresentative W v) :=
  (lpMeas.aestronglyMeasurable v).stronglyMeasurable_mk.measurable

private theorem noiseRepresentative_ae (v : NoiseL2 W) :
    noiseRepresentative W v =ᵐ[P] v.val :=
  (lpMeas.aestronglyMeasurable v).ae_eq_mk.symm

/-- Select a simple approximation at a measurable, parameter-dependent index,
then evaluate its noise-measurable representative. -/
private theorem measurable_selected {A E B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (s : ℕ → SimpleFunc A E) (j : A → ℕ) (hj : Measurable j) (R : E → B → ℝ)
    (hR : ∀ e, Measurable (R e)) (p : X → A) (hp : Measurable p)
    (q : X → B) (hq : Measurable q) :
    Measurable (fun x => R (s (j (p x)) (p x)) (q x)) := by
  have hm (k : ℕ) : Measurable (fun x : X => R (s k (p x)) (q x)) :=
    ((s k).comp p hp).measurable_bind (fun e x => R e (q x)) (fun e => (hR e).comp hq)
  have hx : Measurable (fun z : ℕ × X => R (s z.1 (p z.2)) (q z.2)) :=
    measurable_from_prod_countable_right hm
  exact hx.comp ((hj.comp hp).prodMk measurable_id)

/-- Joint measurability and noise measurability of every section, with the specified
L² representative recovered almost surely separately for every parameter. -/
theorem exists_joint_noise_representative (F : X → NoiseL2 W) (hF : StronglyMeasurable F) :
    ∃ u : X × Ω → ℝ, Measurable u ∧ (∀ x, Measurable[W.noiseSigma] (fun ω => u (x, ω))) ∧
      ∀ x, (fun ω => u (x, ω)) =ᵐ[P] (F x).val := by
  classical
  let s := hF.approx
  let r (k : ℕ) := (2⁻¹ : ℝ≥0∞) ^ k
  have ht (k : ℕ) (x : X) : ∃ j, edist (s j x) (F x) < r k := by
    obtain ⟨j, hj⟩ := EMetric.tendsto_atTop.mp (hF.tendsto_approx x) (r k)
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    exact ⟨j, hj j le_rfl⟩
  let j (k : ℕ) (x : X) := Nat.find (ht k x)
  have hj (k : ℕ) : Measurable (j k) := by
    apply measurable_find (ht k)
    intro m
    exact measurableSet_lt (((s m).stronglyMeasurable.edist hF).measurable) measurable_const
  let g (k : ℕ) (z : X × Ω) := noiseRepresentative W (s (j k z.1) z.1) z.2
  let u (z : X × Ω) := limsup (fun k => g k z) atTop
  refine ⟨u, Measurable.limsup (fun k => ?_), fun x => Measurable.limsup (fun k => ?_), ?_⟩
  · exact measurable_selected s (j k) (hj k) (noiseRepresentative W)
      (fun v => (noiseRepresentative_measurable W v).mono W.noiseSigma_le le_rfl)
      Prod.fst measurable_fst Prod.snd measurable_snd
  · exact @measurable_selected Ω W.noiseSigma X _ Ω _ W.noiseSigma s (j k) (hj k)
      (noiseRepresentative W) (noiseRepresentative_measurable W) (fun _ => x) measurable_const
      id measurable_id
  · intro x
    let D (k : ℕ) (ω : Ω) := g k (x, ω) - (F x).val ω
    have hD (k : ℕ) : eLpNorm (D k) 2 P ≤ r k := by
      have hdiff : D k =ᵐ[P] (⇑(s (j k x) x).val - ⇑(F x).val) := by
        filter_upwards [noiseRepresentative_ae W (s (j k x) x)] with ω he
        exact congrArg (fun z => z - (F x).val ω) he
      rw [eLpNorm_congr_ae hdiff, ← Lp.edist_def]
      exact (Nat.find_spec (ht k x)).le
    have hfin : ∑' k, eLpNorm (D k) 2 P ≠ ∞ := by
      apply ne_of_lt
      exact (ENNReal.tsum_le_tsum hD).trans_lt (by simp [r])
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hfin]
      with ω hω
    exact (tendsto_iff_norm_sub_tendsto_zero.mpr hω.tendsto_atTop_zero).limsup_eq


/-- The ambient L² formulation accepts a pointwise proof of noise measurability;
strong measurability need only be verified for the original L²-valued family. -/
theorem exists_joint_noise_representative_of_mem (F : X → Lp ℝ 2 P) (hF : StronglyMeasurable F)
    (hnoise : ∀ x, F x ∈ NoiseL2 W) :
    ∃ u : X × Ω → ℝ, Measurable u ∧ (∀ x, Measurable[W.noiseSigma] (fun ω => u (x, ω))) ∧
      ∀ x, (fun ω => u (x, ω)) =ᵐ[P] F x := by
  let G (x : X) : NoiseL2 W := ⟨F x, hnoise x⟩
  have hG : StronglyMeasurable G := (Embedding.comp_stronglyMeasurable_iff
    (g := fun v : NoiseL2 W => v.val) Topology.IsEmbedding.subtypeVal).mp hF
  exact exists_joint_noise_representative W G hG

/-- Extend nonnegative time by its zero-time value, producing the single space-time
representative used in the manuscript's square-integrable field definition. -/
theorem exists_squareIntegrableField_of_noiseL2 (F : ℝ≥0 × ℝ → Lp ℝ 2 P)
    (hF : StronglyMeasurable F) (hnoise : ∀ z, F z ∈ NoiseL2 W) :
    ∃ u : SquareIntegrableField P,
      Measurable (fun z : (ℝ × ℝ) × Ω => u.sample z.1.1 z.1.2 z.2) ∧
      (∀ t x, Measurable[W.noiseSigma] (u.sample t x)) ∧
      ∀ t x, u.value t x = F (t.toNNReal, x) := by
  obtain ⟨g, hm, hn, he⟩ := exists_joint_noise_representative_of_mem W F hF hnoise
  let u : SquareIntegrableField P :=
    { sample := fun t x ω => g ((t.toNNReal, x), ω)
      memLp := fun t x => (memLp_congr_ae (he _)).mpr (Lp.memLp (F (t.toNNReal, x))) }
  refine ⟨u, hm.comp ((measurable_real_toNNReal.comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)
    |>.prodMk measurable_snd), fun t x => hn _, fun t x => ?_⟩
  exact Lp.ext ((u.memLp t x).coeFn_toLp.trans (he _))

end WXZ
