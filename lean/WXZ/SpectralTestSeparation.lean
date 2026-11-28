import WXZ.LocalSpectralTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Uniqueness of a localized real density from separated smooth tests on the two axes. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace WXZ
variable {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] [SigmaFinite ν] in
private theorem integrable_left_test {f : ℝ × ℝ → ℝ} (hf : Integrable f (μ.prod ν))
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) :
    Integrable (fun p => a p.1 * f p) (μ.prod ν) :=
  hf.bdd_mul (ha.continuous.comp continuous_fst).aestronglyMeasurable
    (.of_forall fun p => SchwartzMap.norm_le_seminorm ℝ (ca.toSchwartzMap ha) p.1)

private theorem restrict_of_left_tests {f : ℝ × ℝ → ℝ} (hf : Integrable f (μ.prod ν))
    (hw : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∫ p, a p.1 * f p ∂μ.prod ν) = 0) (s : Set ℝ) :
    ∫ p, f p ∂(μ.restrict s).prod ν = 0 := by
  have hz : ∀ᵐ x ∂μ, (∫ y, f (x,y) ∂ν) = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.integral_prod_left.locallyIntegrable
    intro a ha ca
    simpa only [integral_prod _ (integrable_left_test hf ha ca), integral_const_mul, smul_eq_mul]
      using hw a ha ca
  rw [integral_prod]
  · exact (integral_congr_ae (ae_restrict_of_ae hz)).trans (integral_zero _ _)
  · exact hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

/-- No integrability beyond L¹ is required after localization. The two applications of the
one-dimensional fundamental lemma avoid choosing pointwise exceptional sets for all tests. -/
theorem ae_zero_of_separated_tests {f : ℝ × ℝ → ℝ} (hf : Integrable f (μ.prod ν))
    (hw : ∀ a b : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b →
      (∫ p, a p.1 * (b p.2 * f p) ∂μ.prod ν) = 0) : f =ᵐ[μ.prod ν] 0 := by
  have rect (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫ p in s ×ˢ t, f p ∂μ.prod ν = 0 := by
    have hf' : Integrable (fun p : ℝ × ℝ => f p.swap) (ν.prod (μ.restrict s)) :=
      (hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).swap
    rw [← Measure.prod_restrict, ← integral_prod_swap]
    apply restrict_of_left_tests hf'
    intro b hb cb
    rw [← integral_prod_swap]
    have hb' : Integrable (fun p => b p.2 * f p) (μ.prod ν) :=
      hf.bdd_mul (hb.continuous.comp continuous_snd).aestronglyMeasurable
        (.of_forall fun p => SchwartzMap.norm_le_seminorm ℝ (cb.toSchwartzMap hb) p.2)
    exact restrict_of_left_tests hb' (fun a ha ca => hw a b ha ca hb cb) s
  apply hf.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
  rw [withDensityᵥ_zero]
  have hrect (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      (μ.prod ν).withDensityᵥ f (s ×ˢ t) = 0 := (withDensityᵥ_apply hf (hs.prod ht)).trans (rect s t hs ht)
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · simpa using hrect univ univ .univ .univ
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hrect s t hs ht

theorem compactSupport_product_test {𝕜 : Type*} [NormedField 𝕜] {a b : ℝ → 𝕜}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (fun p : ℝ × ℝ => a p.1 * b p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (ha.prod hb)
  intro p hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.1 hp)),
    subset_tsupport _ (right_ne_zero_of_mul (Function.mem_support.1 hp))⟩

/-- Smooth cutoffs equal to one on expanding squares allow the density to be merely
locally integrable, including kernels with infinite global energy. -/
theorem ae_zero_of_local_product_tests {f : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f (μ.prod ν))
    (hw : ∀ a b : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b →
      (∫ p, a p.1 * b p.2 * f p ∂μ.prod ν) = 0) : f =ᵐ[μ.prod ν] 0 := by
  let χ (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨n+1, n+2, by positivity, by linarith⟩
  have hz (n : ℕ) : ∀ᵐ p ∂μ.prod ν, χ n p.1 * χ n p.2 * f p = 0 := by
    apply ae_zero_of_separated_tests (f := fun p => χ n p.1 * χ n p.2 * f p)
    · exact hf.integrable_smul_left_of_hasCompactSupport
        (((χ n).continuous.comp continuous_fst).mul ((χ n).continuous.comp continuous_snd))
        (compactSupport_product_test (χ n).hasCompactSupport (χ n).hasCompactSupport)
    · intro a b ha ca hb cb
      convert hw (a * χ n) (b * χ n) (ha.mul (χ n).contDiff) ca.mul_right
        (hb.mul (χ n).contDiff) cb.mul_right using 1
      congr 1
      ext p
      simp only [Pi.mul_apply]
      ring
  filter_upwards [ae_all_iff.2 hz] with p hp
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖p.1‖ ‖p.2‖)
  have inside (x : ℝ) (hx : ‖x‖ ≤ n) : χ n x = 1 := by
    apply (χ n).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ (n : ℝ) + 1
    linarith
  simpa [inside p.1 ((le_max_left _ _).trans hn), inside p.2 ((le_max_right _ _).trans hn)]
    using hp n

end WXZ
