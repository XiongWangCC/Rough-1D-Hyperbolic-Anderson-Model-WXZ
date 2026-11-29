import WXZ.PhysicalOrderedKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Strictly ordered integration times for the physical WXZ chaos kernels. -/

noncomputable section
open MeasureTheory Set

namespace WXZ

local notation "snoc" => Fin.snoc (α := fun _ => ℝ)

/-- The domain `0 < s₁ < ⋯ < sₙ < t` of (ker_w). At degree zero this is the full singleton. -/
def strictTimeSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {s | (∀ i, s i ∈ Ioo 0 t) ∧ StrictMono s}

theorem strictTimeSimplex_measurable (n : ℕ) (t : ℝ) :
    MeasurableSet (strictTimeSimplex n t) := by
  apply MeasurableSet.inter
  · change MeasurableSet {s : Fin n → ℝ | ∀ i, s i ∈ Ioo 0 t}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)
  · change MeasurableSet {s : Fin n → ℝ | ∀ ⦃i j⦄, i < j → s i < s j}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases h : i < j
    · simpa [h] using (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {s : Fin n → ℝ | s i < s j})
    · simp [h]

/-- Isolating the last integration time keeps every earlier time strictly below it. -/
theorem snoc_mem_strictTimeSimplex {n : ℕ} {t r : ℝ} {s : Fin n → ℝ} :
    snoc s r ∈ strictTimeSimplex (n+1) t ↔
      r ∈ Ioo 0 t ∧ s ∈ strictTimeSimplex n r := by
  constructor
  · rintro ⟨hb, hm⟩
    refine ⟨by simpa using hb (Fin.last n), ?_, ?_⟩
    · intro i
      exact ⟨by simpa using (hb i.castSucc).1, by simpa using hm (Fin.castSucc_lt_last i)⟩
    · intro i j hij
      simpa using hm (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · rintro ⟨hr, hb, hm⟩
    constructor
    · intro i
      rcases i.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
      · simpa using (show s j ∈ Ioo 0 t from ⟨(hb j).1, (hb j).2.trans hr.2⟩)
      · simpa using hr
    · intro i j hij
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hij)
      rcases j.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
      · simpa using hm (Fin.castSucc_lt_castSucc_iff.mp hij)
      · simpa using (hb i).2

/-- Fubini on the strict simplex, with the last coordinate as outer variable. -/
theorem strictTimeSimplex_integral_succ {n : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin (n+1) → ℝ) → E) (hf : IntegrableOn f (strictTimeSimplex (n+1) t)) :
    (∫ s in strictTimeSimplex (n+1) t, f s) =
    ∫ r in Ioo 0 t, ∫ s in strictTimeSimplex n r, f (snoc s r) := by
  let A := strictTimeSimplex (n+1) t
  have hA := strictTimeSimplex_measurable (n+1) t
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove _ _).symm _
  have hes (p : ℝ × (Fin n → ℝ)) : e p = snoc p.2 p.1 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snocEquiv]
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => A.indicator f (e p)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr ((integrable_indicator_iff hA).mpr hf)
  rw [← integral_indicator hA, ← he.integral_comp', Measure.volume_eq_prod, integral_prod _ hi]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  by_cases hr : r ∈ Ioo 0 t
  · rw [indicator_of_mem hr, ← integral_indicator (strictTimeSimplex_measurable n r)]
    apply integral_congr_ae
    refine .of_forall fun s => ?_
    simp only [hes]
    by_cases hs : s ∈ strictTimeSimplex n r
    · exact (indicator_of_mem (snoc_mem_strictTimeSimplex.mpr ⟨hr,hs⟩) _).trans
        (indicator_of_mem hs (fun q => f (Fin.snoc q r))).symm
    · exact (indicator_of_notMem (fun h => hs (snoc_mem_strictTimeSimplex.mp h).2) _).trans
        (indicator_of_notMem hs _).symm
  · rw [indicator_of_notMem hr]
    simp [hes, A, snoc_mem_strictTimeSimplex, hr]

/-- The integrand of (ker_w), using sₙ₊₁=t and yₙ₊₁=x in the last factor. -/
def physicalWaveProduct {n : ℕ} (t x : ℝ) (y s : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, waveKernel (snoc s t i.succ - s i) (snoc y x i.succ - y i)

theorem physicalWaveProduct_snoc {n : ℕ} (t x r z : ℝ) (y s : Fin n → ℝ) :
    physicalWaveProduct t x (snoc y z) (snoc s r) =
      waveKernel (t-r) (x-z) * physicalWaveProduct r z y s := by
  simp only [physicalWaveProduct, Fin.prod_univ_castSucc, Fin.snoc_last]
  have h1 (i : Fin n) :
      snoc (snoc s r) t i.castSucc.succ = snoc s r i.succ := by
    rw [show i.castSucc.succ = i.succ.castSucc by rfl, Fin.snoc_castSucc]
  have h2 (i : Fin n) :
      snoc (snoc y z) x i.castSucc.succ = snoc y z i.succ := by
    rw [show i.castSucc.succ = i.succ.castSucc by rfl, Fin.snoc_castSucc]
  simp only [h1, h2, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, mul_comm]

private theorem measurable_snoc_coord {n : ℕ} (r : ℝ) (i : Fin (n+1)) :
    Measurable (fun s : Fin n → ℝ => snoc s r i) := by
  rcases i.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
  · simpa using (measurable_pi_apply j : Measurable (fun s : Fin n → ℝ => s j))
  · simp

theorem integrableOn_physicalWaveProduct {n : ℕ} (t x : ℝ) (y : Fin n → ℝ) :
    IntegrableOn (physicalWaveProduct t x y) (strictTimeSimplex n t) := by
  have hfinite : volume (strictTimeSimplex n t) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ((isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => t)).measure_ne_top (μ := volume))
    apply measure_mono
    intro s hs
    exact ⟨fun i => (hs.1 i).1.le, fun i => (hs.1 i).2.le⟩
  apply Measure.integrableOn_of_bounded hfinite _ (M := 1)
  · refine .of_forall fun s => ?_
    rw [physicalWaveProduct, Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    unfold waveKernel
    by_cases hi : snoc y x i.succ - y i ∈ Ioo (-(snoc s t i.succ - s i)) (snoc s t i.succ - s i)
    · rw [indicator_of_mem hi]
      norm_num
    · rw [indicator_of_notMem hi]; norm_num
  · apply Measurable.aestronglyMeasurable
    unfold physicalWaveProduct
    apply Finset.measurable_prod
    intro i _
    let c := snoc y x i.succ - y i
    let h : (Fin n → ℝ) → ℝ := fun s => snoc s t i.succ - s i
    have mh : Measurable h := (measurable_snoc_coord t i.succ).sub (measurable_pi_apply i)
    have m : MeasurableSet {s | -h s < c ∧ c < h s} :=
      (measurableSet_lt mh.neg measurable_const).inter (measurableSet_lt measurable_const mh)
    exact measurable_const.indicator m

/-- The flat n-fold Lebesgue integral used to define the manuscript kernel. -/
def physicalSimplexIntegral (n : ℕ) (t x : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ s in strictTimeSimplex n t, physicalWaveProduct t x y s

theorem physicalSimplexIntegral_zero (t x : ℝ) (y : Fin 0 → ℝ) :
    physicalSimplexIntegral 0 t x y = 1 := by
  have h : strictTimeSimplex 0 t = univ := eq_univ_of_forall fun s =>
    ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  rw [physicalSimplexIntegral, h, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
  simp [physicalWaveProduct]

theorem physicalSimplexIntegral_succ_snoc (n : ℕ) (t x z : ℝ) (y : Fin n → ℝ) :
    physicalSimplexIntegral (n+1) t x (Fin.snoc y z) =
    ∫ r in Ioc 0 t, waveKernel (t-r) (x-z) * physicalSimplexIntegral n r z y := by
  rw [physicalSimplexIntegral, strictTimeSimplex_integral_succ _
    (integrableOn_physicalWaveProduct ..), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  simp only [physicalWaveProduct_snoc, integral_const_mul, physicalSimplexIntegral]

/-- The recursively constructed ordered physical kernel is the strict-simplex
product integral (ker_w), for every degree, spatial point and terminal time. -/
theorem physicalOrderedKernel_eq_simplexIntegral (n : ℕ) (t x : ℝ) (y : Fin n → ℝ) :
    physicalOrderedKernel n t x y =
      ∫ s in strictTimeSimplex n t, physicalWaveProduct t x y s := by
  change physicalOrderedKernel n t x y = physicalSimplexIntegral n t x y
  induction n generalizing t x with
  | zero => rw [physicalOrderedKernel_zero, physicalSimplexIntegral_zero]
  | succ n ih =>
    obtain ⟨z, w, rfl⟩ : ∃ (z : ℝ) (w : Fin n → ℝ), y = Fin.snoc w z :=
      ⟨y (Fin.last n), Fin.init y, (Fin.snoc_init_self y).symm⟩
    rw [physicalOrderedKernel_succ_snoc, physicalSimplexIntegral_succ_snoc]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ => by rw [ih]

end WXZ
