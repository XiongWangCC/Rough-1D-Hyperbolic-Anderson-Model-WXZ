import WXZ.OccupationPairWitness
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Support

/-! Moments of local tests with a center sampled from the occupation measure.
Positive powers are full relative-position coordinates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology ZeroAtInfty
namespace WXZ.Occupation

private theorem product_test_compact {f : ℝ → ℝ} (hs : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (fun x : Fin n → ℝ => ∏ j, f (x j)) := by
  apply (isCompact_univ_pi (fun _ : Fin n => hs.isCompact)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_set_pi fun _ _ => isClosed_closure)
  intro x hx j _
  apply subset_tsupport
  by_contra hj
  exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (Function.notMem_support.mp hj))

def anchoredPowerTest {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ) : RelativeTest :=
  ⟨n, ⟨⟨fun x => ∏ j, f (x j),continuous_finsetProd _ fun j _ => hf.comp (continuous_apply j)⟩,
    (product_test_compact hs (n+1)).is_zero_at_infty⟩⟩

theorem anchoredPowerTest_integral {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    testIntegral (anchoredPowerTest hf hs n) μ =
      ∫ y, (∫ x, f (y-x) ∂(μ : Measure ℝ))^(n+1) ∂(μ : Measure ℝ) := by
  let μ₀ := (μ : Measure ℝ)
  let Q := Measure.pi (fun _ : Fin (n+1) => μ₀)
  let F := fun z : ℝ × (Fin (n+1) → ℝ) => ∏ j, f (z.1-z.2 j)
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  have hF : Integrable F (μ₀.prod Q) := by
    have hcont : Continuous F := continuous_finsetProd _ (fun j _ => hf.comp
      (continuous_fst.sub ((continuous_apply j).comp continuous_snd)))
    apply (integrable_const (M^(n+1))).mono' hcont.aestronglyMeasurable
    apply ae_of_all
    intro z
    dsimp [F]
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hM _)).trans_eq (by simp)
  calc
    _ = ∫ z, F z ∂μ₀.prod Q := by
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ₀) 0).integral_comp' F
    _ = _ := by
      rw [integral_prod F hF]
      apply integral_congr_ae
      filter_upwards with y
      simpa [F,Q] using integral_fintype_prod_eq_pow (ι := Fin (n+1)) (μ := μ₀) (fun x => f (y-x))

def anchorValue (f : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (y : ℝ) : ℝ :=
  ∫ x, f (y-x) ∂(μ : Measure ℝ)

theorem anchorValue_continuous {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (μ : ProbabilityMeasure ℝ) : Continuous (anchorValue f μ) := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  exact continuous_of_dominated (fun y => (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun y => .of_forall fun x => hM (y-x)) (integrable_const M)
    (.of_forall fun x => hf.comp (continuous_id.sub continuous_const))

theorem anchorValue_bound {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (μ : ProbabilityMeasure ℝ) (y : ℝ) : |anchorValue f μ y| ≤ M := by
  simpa only [anchorValue,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure ℝ)) (.of_forall fun x => hM (y-x))

def powerCoordinate {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ℕ → CoordinateClosure → ℝ
  | 0, _ => 1
  | n+1, p => (p.val (anchoredPowerTest hf hs n)).val

theorem continuous_powerCoordinate {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (n : ℕ) :
    Continuous (powerCoordinate hf hs n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)

theorem powerCoordinate_eq {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    powerCoordinate hf hs n (occupationPoint μ) = ∫ y, (anchorValue f μ y)^n ∂(μ : Measure ℝ) := by
  cases n with
  | zero => simp [powerCoordinate]
  | succ n => exact anchoredPowerTest_integral hf hs n μ

def shiftedPowerCoordinate {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (L : ℝ) (n : ℕ) (p : CoordinateClosure) : ℝ :=
  ∑ k ∈ Finset.range (n+1), powerCoordinate hf hs k p * L^(n-k) * (n.choose k : ℝ)

theorem continuous_shiftedPowerCoordinate {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (L : ℝ) (n : ℕ) : Continuous (shiftedPowerCoordinate hf hs L n) :=
  continuous_finsetSum _ fun k _ => ((continuous_powerCoordinate hf hs k).mul continuous_const).mul continuous_const

theorem shiftedPowerCoordinate_eq {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (L : ℝ) (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    shiftedPowerCoordinate hf hs L n (occupationPoint μ) =
      ∫ y, (anchorValue f μ y+L)^n ∂(μ : Measure ℝ) := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  have hm (k : ℕ) : Integrable (fun y => anchorValue f μ y ^ k) (μ : Measure ℝ) := by
    apply (integrable_const (M^k)).mono' ((anchorValue_continuous hf hs μ).pow k).aestronglyMeasurable
    exact .of_forall fun y => by rw [Real.norm_eq_abs,Pi.pow_apply,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (anchorValue_bound hM μ y) k
  simp_rw [add_pow (anchorValue f μ _) L n]
  rw [integral_finsetSum _ (fun k _ => ((hm k).mul_const _).mul_const _)]
  unfold shiftedPowerCoordinate
  simp only [integral_mul_const,powerCoordinate_eq hf hs]

theorem weighted_anchor_bound {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (μ : ProbabilityMeasure ℝ) {m : ℝ≥0} (hm : m ≤ 1) (a : ℝ) :
    |(m:ℝ)*anchorValue f μ a| ≤ M := by
  rw [abs_mul,abs_of_nonneg m.coe_nonneg]
  exact (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 1 from hm) (abs_nonneg _)).trans
    (by simpa using anchorValue_bound hM μ a)

theorem weighted_anchor_integrable {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (μ : ProbabilityMeasure ℝ) {m : ℝ≥0} (hm : m ≤ 1) {M L : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (hL : M ≤ L) (n : ℕ) :
    Integrable (fun a => ((m:ℝ)*anchorValue f μ a + L)^n) (μ : Measure ℝ) := by
  have hc : Continuous (fun a => ((m:ℝ)*anchorValue f μ a + L)^n) :=
    (((anchorValue_continuous hf hs μ).const_mul _).add continuous_const).pow _
  apply (integrable_const ((M+L)^n)).mono' hc.aestronglyMeasurable
  refine .of_forall fun a => ?_
  have hh := abs_le.mp (weighted_anchor_bound hM μ hm a)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ (m:ℝ)*anchorValue f μ a+L) _)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- A component with positive mass supplies a local test when its weighted
moments are dominated by those of the compactified point. -/
theorem anchor_neighborhood_of_moment_bound {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (p : CoordinateClosure) (μ : ProbabilityMeasure ℝ) {m : ℝ≥0} (hj : 0 < m) (hm1 : m ≤ 1)
    (hdom : ∀ {M L : ℝ}, (∀ x, ‖f x‖ ≤ M) → M ≤ L → ∀ n : ℕ,
      (m:ℝ)*∫ a, ((m:ℝ)*anchorValue f μ a+L)^n ∂(μ : Measure ℝ) ≤ shiftedPowerCoordinate hf hs L n p)
    {y z : ℝ} (hy : y ∈ (μ : Measure ℝ).support) (hz : z < (m:ℝ)*anchorValue f μ y) :
    ∃ U : Set CoordinateClosure, IsOpen U ∧ p ∈ U ∧
      ∀ ν : ProbabilityMeasure ℝ, occupationPoint ν ∈ U → ∃ a, z < anchorValue f ν a := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let L := M+|z|+1
  have hL : M ≤ L := by dsimp [L]; linarith [abs_nonneg z]
  have hpos : 0 < z+L := by dsimp [L]; linarith [neg_abs_le z]
  obtain ⟨b,hzb,hby⟩ := exists_between hz
  let S := {a | b < (m:ℝ)*anchorValue f μ a}
  have hopen : IsOpen S := isOpen_lt continuous_const ((anchorValue_continuous hf hs μ).const_mul _)
  have hmass : 0 < (μ : Measure ℝ).real S := ENNReal.toReal_pos
    (ne_of_gt ((Measure.mem_support_iff_forall _).mp hy S (hopen.mem_nhds hby))) (measure_ne_top _ _)
  have hb : 0 < b+L := by linarith
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hpos.le hb.le)
    ((div_lt_one hb).mpr (by linarith : z+L < b+L))
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const (mul_pos (NNReal.coe_pos.mpr hj) hmass)).exists
  rw [div_pow,div_lt_iff₀ (pow_pos hb _),mul_assoc] at hn
  let U := {q | (z+L)^n < shiftedPowerCoordinate hf hs L n q}
  refine ⟨U,isOpen_lt continuous_const (continuous_shiftedPowerCoordinate hf hs L n),?_,?_⟩
  · apply hn.trans_le
    apply le_trans _ (hdom hM hL n)
    apply mul_le_mul_of_nonneg_left _ m.coe_nonneg
    have h := integral_mono ((integrable_const ((b+L)^n)).indicator hopen.measurableSet)
      (weighted_anchor_integrable hf hs μ hm1 hM hL n) (fun a => by
        by_cases ha : a ∈ S
        · rw [indicator_of_mem ha]
          exact pow_le_pow_left₀ hb.le (add_le_add_left (show b ≤ (m:ℝ)*anchorValue f μ a from le_of_lt ha) L) n
        · rw [indicator_of_notMem ha]
          exact pow_nonneg (by linarith [(abs_le.mp (weighted_anchor_bound hM μ hm1 a)).1]) _)
    simpa only [integral_indicator_const _ hopen.measurableSet,smul_eq_mul] using h
  · intro ν hν
    change _ < shiftedPowerCoordinate hf hs L n _ at hν
    rw [shiftedPowerCoordinate_eq] at hν
    by_contra! h
    apply (not_lt_of_ge _ hν)
    have hint : Integrable (fun a => (anchorValue f ν a+L)^n) (ν : Measure ℝ) := by
      simpa using weighted_anchor_integrable hf hs ν (m := 1) le_rfl hM hL n
    have hle := integral_mono hint (integrable_const ((z+L)^n)) (fun a => pow_le_pow_left₀
      (by linarith [(abs_le.mp (anchorValue_bound hM ν a)).1]) (add_le_add_left (h a) L) n)
    simpa using hle

/-- A test detected at an anchor in the support of a probability is detected
somewhere for every probability in an open neighborhood of its full orbit. -/
theorem anchor_neighborhood {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (μ : ProbabilityMeasure ℝ) {y z : ℝ} (hy : y ∈ (μ : Measure ℝ).support)
    (hz : z < anchorValue f μ y) :
    ∃ U : Set CoordinateClosure, IsOpen U ∧ occupationPoint μ ∈ U ∧
      ∀ ν : ProbabilityMeasure ℝ, occupationPoint ν ∈ U → ∃ a, z < anchorValue f ν a := by
  exact anchor_neighborhood_of_moment_bound hf hs (occupationPoint μ) μ (m := 1) zero_lt_one le_rfl
    (fun _ _ n => by simp [shiftedPowerCoordinate_eq]) hy (by simpa using hz)

/-- Turn the neighborhood detection of a positive-mass component into a
generator witness. The support anchor is translated to align the fixed test. -/
theorem localGenerator_of_component_integral {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v)
    (hs : HasCompactSupport v) (hp : ∀ x, 0 ≤ v x) (p : CoordinateClosure)
    (μ : ProbabilityMeasure ℝ) (m : ℝ≥0) {z : ℝ}
    (hlocal : ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f → ∀ y ∈ (μ : Measure ℝ).support,
      z < (m:ℝ)*anchorValue f μ y →
      ∃ U : Set CoordinateClosure, IsOpen U ∧ p ∈ U ∧
        ∀ ν : ProbabilityMeasure ℝ, occupationPoint ν ∈ U → ∃ a, z < anchorValue f ν a)
    (hz : z < (m:ℝ)*∫ x, BrownianModel.generatorPotential (fun t => 1+v t) x ∂(μ : Measure ℝ)) :
    HasLocalGenerator p z := by
  let V := BrownianModel.generatorPotential (fun t => 1+v t)
  have hVc : Continuous V := (generatorPairFunction hv hs hp).continuous
  have hVs : HasCompactSupport V := generator_compact hs
  obtain ⟨y,_,hy⟩ := (μ : Measure ℝ).nonempty_inter_support_of_pos (s := univ) (by simp)
  let e : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft y)
  let f := V ∘ e
  have he (x) : e x = y-x := by change y + -x = y-x; ring
  have heq (ν : ProbabilityMeasure ℝ) (a : ℝ) :
      anchorValue f ν a = ∫ x, V (x-(a-y)) ∂(ν : Measure ℝ) := by
    apply integral_congr_ae
    filter_upwards with x
    change V (e (a-x)) = _
    rw [he]; congr 1; ring
  have ha : z < (m:ℝ)*anchorValue f μ y := by simpa only [heq,sub_self,sub_zero] using hz
  obtain ⟨U,ho,hu,hall⟩ := hlocal f (hVc.comp e.continuous) (hVs.comp_homeomorph e) y hy ha
  refine ⟨U,ho,hu,1,fun _ => v,fun _ => hv,fun _ => hs,fun _ => hp,fun ν hν => ?_⟩
  obtain ⟨a,ha⟩ := hall ν hν
  refine ⟨fun _ => a-y,(ha.le.trans_eq ((heq ν a).trans (integral_congr_ae (.of_forall fun x => ?_))))⟩
  simp only [V,BrownianModel.translatedProfile,Fin.sum_univ_one,BrownianModel.generatorPotential,
    iteratedDeriv_const_add (by decide : 0 < 2),iteratedDeriv_comp_sub_const]

/-- On the orbit of a full probability measure every strict fixed-generator
test is stable on a neighborhood after permitting the center to move. -/
theorem localGenerator_of_strict_integral {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v)
    (hs : HasCompactSupport v) (hp : ∀ x, 0 ≤ v x) (μ : ProbabilityMeasure ℝ) {z : ℝ}
    (hz : z < ∫ x, BrownianModel.generatorPotential (fun t => 1+v t) x ∂(μ : Measure ℝ)) :
    HasLocalGenerator (occupationPoint μ) z := by
  exact localGenerator_of_component_integral hv hs hp (occupationPoint μ) μ 1
    (fun _ hf hc _ hy h => anchor_neighborhood hf hc μ hy (by simpa using h)) (by simpa using hz)

end WXZ.Occupation
