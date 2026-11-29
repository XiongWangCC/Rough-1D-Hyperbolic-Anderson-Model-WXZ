import WXZ.PhysicalTensorMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! A jointly measurable scalar representative defines a strongly measurable family of L²
sections. The underlying finite measure space need not be countably generated. -/
noncomputable section
open MeasureTheory Set MeasurableSpace
open scoped ENNReal
namespace WXZ

private theorem prod_right_mono {A X : Type*} {a : MeasurableSpace A} {b c : MeasurableSpace X}
    (h : b ≤ c) : a.prod b ≤ a.prod c := sup_le_sup_left (comap_mono h) _

private theorem countable_right_sets {A X : Type*} [mA : MeasurableSpace A] [mX : MeasurableSpace X]
    {s : Set (A × X)} (hs : MeasurableSet s) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ c ∈ C, MeasurableSet c) ∧
      MeasurableSet[mA.prod (generateFrom C)] s := by
  induction s, hs using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => exact ⟨∅, countable_empty, by simp, @MeasurableSet.empty _ (mA.prod (generateFrom ∅))⟩
  | basic s hs =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    refine ⟨{b}, countable_singleton _, by simpa using hb, ?_⟩
    exact @MeasurableSet.prod _ _ mA (generateFrom {b}) _ _ ha
      (measurableSet_generateFrom (mem_singleton _))
  | compl s hs ih =>
    obtain ⟨C,hc,hm,hs'⟩ := ih
    exact ⟨C,hc,hm,hs'.compl⟩
  | iUnion f hd hm ih =>
    choose C hc hm' hf using ih
    refine ⟨⋃ i, C i, countable_iUnion hc, ?_, MeasurableSet.iUnion ?_⟩
    · intro c h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hm' i c hi
    · intro i
      exact prod_right_mono (generateFrom_mono (subset_iUnion C i)) _ (hf i)

/-- A product-measurable function into a countably generated measurable space
uses only countably many measurable sets of its second argument. -/
theorem exists_countablyGenerated_right {A X E : Type*} [mA : MeasurableSpace A]
    [mX : MeasurableSpace X] [mE : MeasurableSpace E] [CountablyGenerated E]
    {F : A × X → E} (hF : Measurable F) : ∃ m : MeasurableSpace X,
      m ≤ mX ∧ @CountablyGenerated X m ∧ @Measurable _ _ (mA.prod m) mE F := by
  choose C hc hm hs using fun n => countable_right_sets (hF (measurableSet_natGeneratingSequence (α := E) n))
  let D := ⋃ n, C n
  refine ⟨generateFrom D, generateFrom_le ?_, @CountablyGenerated.mk X (generateFrom D) ⟨D, countable_iUnion hc, rfl⟩, ?_⟩
  · intro c h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hm i c hi
  · rw [← generateFrom_natGeneratingSequence E]
    apply @measurable_generateFrom _ _ (mA.prod (generateFrom D))
    rintro _ ⟨n,rfl⟩
    exact prod_right_mono (generateFrom_mono (subset_iUnion C n)) _ (hs n)

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Strong measurability of a family of complex L² classes with a jointly measurable representative. -/
theorem stronglyMeasurable_joint_complex_l2_sections {A X : Type*} [mA : MeasurableSpace A]
    [mX : MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : A → Lp ℂ 2 μ) (F : A × X → ℂ) (hF : Measurable F)
    (hK : ∀ a, ⇑(K a) =ᵐ[μ] fun x => F (a,x)) : StronglyMeasurable K := by
  obtain ⟨m,hm,hcg,hf⟩ := exists_countablyGenerated_right hF
  let V := @lpMeas X ℂ ℝ _ _ _ m mX 2 μ
  let G (a : A) : V := ⟨K a, mem_lpMeas_iff_aestronglyMeasurable.mpr
    (((@Measurable.comp _ _ _ m (mA.prod m) _ _ _ hf
      (@measurable_prodMk_left _ _ mA m _)).stronglyMeasurable.aestronglyMeasurable).congr (hK a).symm)⟩
  let e := lpMeasToLpTrimLie ℂ ℝ 2 μ hm
  have hL : @StronglyMeasurable _ _ _ mA (fun a => e (G a)) := by
    apply @stronglyMeasurable_l2_of_joint_rep A X mA m (μ.trim hm) _ _ _ F hf
    intro a
    exact (Lp.stronglyMeasurable (e (G a))).ae_eq_trim_of_stronglyMeasurable hm
      ((@Measurable.comp _ _ _ m (mA.prod m) _ _ _ hf
        (@measurable_prodMk_left _ _ mA m _)).stronglyMeasurable)
      ((lpMeasToLpTrim_ae_eq hm (G a)).trans (hK a))
  have hg : StronglyMeasurable G := by
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      e.symm.continuous.comp_stronglyMeasurable hL
  exact V.subtypeL.continuous.comp_stronglyMeasurable hg

/-- Strong measurability of a family of real L² classes with a jointly measurable representative. -/
theorem stronglyMeasurable_joint_real_l2_sections {A X : Type*} [MeasurableSpace A]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : A → Lp ℝ 2 μ) (F : A × X → ℝ) (hF : Measurable F)
    (hK : ∀ a, ⇑(K a) =ᵐ[μ] fun x => F (a,x)) : StronglyMeasurable K := by
  let G (a : A) := Complex.ofRealCLM.compLp (K a)
  have hG : StronglyMeasurable G := by
    apply stronglyMeasurable_joint_complex_l2_sections μ G (fun p => (F p : ℂ))
      (Complex.measurable_ofReal.comp hF)
    intro a
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (K a), hK a] with x hg hx
    simp [G, hg, hx]
  have he (a : A) : (Complex.reCLM.compLpL 2 μ) (G a) = K a := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp (G a), Complex.ofRealCLM.coeFn_compLp (K a)] with x hr he
    change (Complex.reCLM.compLp (G a)) x = K a x
    rw [hr, show G a x = _ from he]
    rfl
  simpa only [Function.comp_def, he] using (Complex.reCLM.compLpL 2 μ).continuous.comp_stronglyMeasurable hG

end WXZ
