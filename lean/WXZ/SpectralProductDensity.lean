import WXZ.SpectralTensorPower
import WXZ.HermitianSpectralSpace
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Finite-measure rectangles determine a complex L² function on the product
spectral measure. Their indicators expand as finite complex linear combinations
of real elementary tensors. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace WXZ

private theorem measure_rectangle_ne_top {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {s : Fin n → Set ℝ} (hfin : ∀ i, μ (s i) < ∞) :
    (Measure.pi (fun _ : Fin n => μ)) (univ.pi s) ≠ ∞ := by
  rw [Measure.pi_pi]
  exact (ENNReal.prod_lt_top (fun i _ => hfin i)).ne

/-- Vanishing on every rectangle whose coordinate sets have finite measure
forces an L² function to vanish. Localizing first makes its vector measure
well-defined even when the ambient product measure is infinite. -/
theorem eq_zero_of_rectangle_integrals {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : KernelL2 (Fin n) μ)
    (hf : ∀ (s : Fin n → Set ℝ), (∀ i, MeasurableSet (s i)) → (∀ i, μ (s i) < ∞) →
      ∫ ξ in univ.pi s, f ξ ∂Measure.pi (fun _ : Fin n => μ) = 0) : f = 0 := by
  classical
  let M := Measure.pi fun _ : Fin n => μ
  have localZero (k : Fin n → ℕ) :
      ∀ᵐ ξ ∂M, ξ ∈ univ.pi (fun i => spanningSets μ (k i)) → f ξ = 0 := by
    let b := fun i : Fin n => spanningSets μ (k i)
    let B := univ.pi b
    have hm : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_spanningSets ..)
    have hb : M B < ∞ := by
      rw [show M B = ∏ i, μ (b i) from Measure.pi_pi _ _]
      exact ENNReal.prod_lt_top (fun i _ => measure_spanningSets_lt_top μ _)
    have hi : Integrable (fun ξ => f ξ) (M.restrict B) :=
      integrableOn_Lp_of_measure_ne_top f (by norm_num) hb.ne
    have rect (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
        ∫ ξ in univ.pi s, f ξ ∂M.restrict B = 0 := by
      rw [Measure.restrict_restrict (MeasurableSet.univ_pi hs)]
      change ∫ ξ in univ.pi s ∩ univ.pi b, f ξ ∂M = 0
      rw [← pi_inter_distrib]
      exact hf _ (fun i => (hs i).inter (measurableSet_spanningSets μ _))
        (fun i => (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ _))
    have hz : (M.restrict B).withDensityᵥ (fun ξ => f ξ) = 0 := by
      apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_pi.symm isPiSystem_pi
      · have h := rect (fun _ => univ) (fun _ => MeasurableSet.univ)
        simpa [withDensityᵥ_apply hi] using h
      · rintro _ ⟨s, hs, rfl⟩
        have hms : ∀ i, MeasurableSet (s i) := mem_univ_pi.mp hs
        simpa [withDensityᵥ_apply hi (MeasurableSet.univ_pi hms)] using rect s hms
    apply (ae_restrict_iff' hm).1
    exact hi.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _) (by rw [← withDensityᵥ_zero] at hz; exact hz)
  apply Lp.ext
  filter_upwards [ae_all_iff.2 localZero, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := M)] with ξ hξ hzero
  have existsK (i : Fin n) : ∃ k : ℕ, ξ i ∈ spanningSets μ k := by
    apply mem_iUnion.mp
    simp
  choose k hk using existsK
  exact (hξ k (fun i _ => hk i)).trans hzero.symm

private theorem box_indicator_mem {H : ℝ} {n : ℕ}
    (dec : ∀ f : Lp ℂ 2 (spectralMeasure H), ∃ u v : spectralSpace H,
      f = u.val + Complex.I • v.val)
    (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (hfin : ∀ i, spectralMeasure H (s i) < ∞) :
    indicatorConstLp (μ := Measure.pi (fun _ : Fin n => spectralMeasure H)) 2
      (MeasurableSet.univ_pi hs) (measure_rectangle_ne_top hfin) (1 : ℂ)
      ∈ Submodule.span ℂ (Set.range (spectralPureTensor (H := H) (n := n))) := by
  classical
  let μ := spectralMeasure H
  let M := Measure.pi fun _ : Fin n => μ
  let f := fun i : Fin n => indicatorConstLp (μ := μ) 2 (hs i) (hfin i).ne (1:ℂ)
  choose u v huv using fun i => dec (f i)
  let w (b : Bool) (i : Fin n) := if b then v i else u i
  let c (b : Bool) : ℂ := if b then Complex.I else 1
  let W (b : Fin n → Bool) := spectralPureTensor (fun i => w (b i) i)
  let C (b : Fin n → Bool) := ∏ i, c (b i)
  have hcoord (i : Fin n) : ∀ᵐ ξ ∂M,
      (s i).indicator (fun _ => (1:ℂ)) (ξ i) = ∑ b : Bool, c b * (w b i).val (ξ i) := by
    suffices h : ∀ᵐ x ∂μ, (s i).indicator (fun _ => (1:ℂ)) x = ∑ b : Bool, c b * (w b i).val x from
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i)).eventually h
    have hfi : ⇑(f i) =ᵐ[μ] (s i).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    filter_upwards [hfi, Lp.coeFn_add (u i).val (Complex.I • (v i).val),
      Lp.coeFn_smul Complex.I (v i).val] with x hx ha hm
    rw [← hx, huv i, ha]
    simp [w, c, hm, add_comm]
  have hWp (b : Fin n → Bool) : ⇑(W b) =ᵐ[M] (fun ξ => ∏ i, (w (b i) i).val (ξ i)) :=
    spectralPureTensor_ae _
  have hEq : indicatorConstLp (μ := M) 2 (MeasurableSet.univ_pi hs)
      (measure_rectangle_ne_top hfin) (1:ℂ) =
      ∑ b, C b • W b := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (μ := M) (p := 2) (hs := MeasurableSet.univ_pi hs)
      (hμs := measure_rectangle_ne_top hfin) (c := (1:ℂ)),
      ae_all_iff.2 hcoord, ae_all_iff.2 hWp,
      Lp.coeFn_finsetSum Finset.univ (fun b => C b • W b),
      ae_all_iff.2 (fun b => Lp.coeFn_smul (C b) (W b))] with ξ hI hξ hW hsum hsmul
    rw [hI, hsum, Finset.sum_apply]
    simp_rw [hsmul]
    change (univ.pi s).indicator (fun _ => (1:ℂ)) ξ = ∑ b, C b * W b ξ
    simp_rw [hW, C, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => c b * (w b i).val (ξ i))]
    simp_rw [← hξ]
    simpa only [Finset.coe_univ, Pi.one_def] using (Set.indicator_pi_one_apply (M₀ := ℂ) Finset.univ s ξ)
  rw [hEq]
  exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- Complexifying the real coordinate factors yields a total family in the
ambient product L². This formulation also includes the empty product. -/
theorem spectralPureTensor_complex_dense_of_decomposition {H : ℝ}
    (dec : ∀ f : Lp ℂ 2 (spectralMeasure H), ∃ u v : spectralSpace H,
      f = u.val + Complex.I • v.val) (n : ℕ) :
    (Submodule.span ℂ (Set.range (spectralPureTensor (H := H) (n := n)))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  apply eq_zero_of_rectangle_integrals (spectralMeasure H) f
  intro s hs hfin
  rw [← L2.inner_indicatorConstLp_one (MeasurableSet.univ_pi hs) (measure_rectangle_ne_top hfin)]
  exact hf _ (Submodule.le_topologicalClosure _ (box_indicator_mem dec s hs hfin))

/-- Complex density of all ordered real elementary spectral tensors. -/
theorem spectralPureTensor_complex_dense {H : ℝ} (hH : H < 1/2) (n : ℕ) :
    (Submodule.span ℂ (Set.range (spectralPureTensor (H := H) (n := n)))).topologicalClosure = ⊤ :=
  spectralPureTensor_complex_dense_of_decomposition (exists_spectralSpace_decomposition hH) n

end WXZ
