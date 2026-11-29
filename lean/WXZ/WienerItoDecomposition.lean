import WXZ.ChaosCompleteness
import WXZ.SpectralTensorPower

/-! The spectral multiple Wiener–Itô integrals realize the homogeneous chaoses
on the given noise space, including the zeroth chaos. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace WXZ
variable {cap : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

private def chaosInL2 (n : ℕ) : homogeneousChaos W n →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (NoiseL2 W).subtypeₗᵢ.comp (homogeneousChaos W n).subtypeₗᵢ

private theorem closed_chaosInL2 (n : ℕ) :
    IsClosed (LinearMap.range (chaosInL2 W n).toLinearMap : Set (Lp ℝ 2 P)) :=
  (chaosInL2 W n).isometry.isUniformInducing.isComplete_range.isClosed

private theorem wickPowerLp_mem_range (n : ℕ) (h : spectralSpace H) :
    wickPowerLp W h n ∈ LinearMap.range (chaosInL2 W n).toLinearMap :=
  ⟨⟨observableWickPower W n h,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, rfl⟩)⟩, rfl⟩

/-- The order-n spectral Wiener–Itô integral takes every symmetric kernel to the
closed n-th homogeneous chaos. -/
theorem wienerItoIntegral_mem_homogeneousChaos (n : ℕ)
    (f : symmetricSpectralPower H n) :
    ∃ y : homogeneousChaos W n, (y.val.val : Lp ℝ 2 P) = wienerItoIntegral W n f := by
  let I := wienerItoIntegral W n
  let R := LinearMap.range (chaosInL2 W n).toLinearMap
  have hle : (Submodule.span ℝ (Set.range (spectralDiagonalTensor (H := H) n))).topologicalClosure ≤
      R.comap I.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨h, rfl⟩
      change wienerItoIntegral W n (spectralDiagonalTensor n h) ∈ R
      rw [wienerItoIntegral_diagonal]
      exact wickPowerLp_mem_range W n h
    · exact (closed_chaosInL2 W n).preimage I.continuous
  rw [symmetricSpectralPower_dense] at hle
  exact hle (Submodule.mem_top (x := f))

theorem spectralWienerIto_mem_homogeneousChaos (hH : H < cap) (n : ℕ)
    (f : symmetricSpectralPower H n) :
    ∃ y : homogeneousChaos W n, (y.val.val : Lp ℝ 2 P) = spectralWienerIto W hH n f :=
  wienerItoIntegral_mem_homogeneousChaos W n f

/-- Distinct spectral orders are orthogonal for arbitrary completed kernels. -/
theorem wienerItoIntegral_cross_inner {m n : ℕ} (hmn : m ≠ n)
    (f : symmetricSpectralPower H m) (g : symmetricSpectralPower H n) :
    inner ℝ (wienerItoIntegral W m f) (wienerItoIntegral W n g) = 0 := by
  obtain ⟨u, hu⟩ := wienerItoIntegral_mem_homogeneousChaos W m f
  obtain ⟨v, hv⟩ := wienerItoIntegral_mem_homogeneousChaos W n g
  rw [← hu, ← hv]
  exact (homogeneousChaos_orthogonal W hmn u v)

theorem spectralWienerIto_cross_inner (hH : H < cap) {m n : ℕ} (hmn : m ≠ n)
    (f : symmetricSpectralPower H m) (g : symmetricSpectralPower H n) :
    inner ℝ (spectralWienerIto W hH m f) (spectralWienerIto W hH n g) = 0 :=
  wienerItoIntegral_cross_inner W hmn f g

private theorem spectralWienerIto_antilipschitz (hH : H < cap) (n : ℕ) :
    AntilipschitzWith 1 (spectralWienerIto W hH n) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := spectralWienerIto_norm_sq W hH n (f-g)
  nlinarith [mul_nonneg (sub_nonneg.mpr hfac) (sq_nonneg ‖f-g‖),
    norm_nonneg (spectralWienerIto W hH n (f-g)), norm_nonneg (f-g)]

/-- Every element of the homogeneous chaos is the integral of a unique symmetric kernel. -/
theorem homogeneousChaos_existsUnique_kernel (hH : H < cap) (n : ℕ) (y : homogeneousChaos W n) :
    ∃! f : symmetricSpectralPower H n, spectralWienerIto W hH n f = (y.val.val : Lp ℝ 2 P) := by
  let I := spectralWienerIto W hH n
  have hA := spectralWienerIto_antilipschitz W hH n
  have hR : IsClosed (LinearMap.range I.toLinearMap : Set (Lp ℝ 2 P)) :=
    hA.isClosed_range I.uniformContinuous
  have hle : homogeneousChaos W n ≤ (LinearMap.range I.toLinearMap).comap (NoiseL2 W).subtype := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨h, rfl⟩
      exact ⟨spectralDiagonalTensor n h, spectralWienerIto_diagonal W hH n h⟩
    · exact hR.preimage (NoiseL2 W).subtypeL.continuous
  obtain ⟨f, hf⟩ := hle y.property
  exact ⟨f, hf, fun g hg => hA.injective (hg.trans hf.symm)⟩

/-- Each noise-observable scalar L² random variable is the sum of its spectral
multiple integrals. The squared kernel norms satisfy the factorial Parseval identity. -/
theorem exists_spectralWienerIto_expansion (hH : H < cap) (X : NoiseL2 W) :
    ∃ f : (n : ℕ) → symmetricSpectralPower H n,
      HasSum (fun n => spectralWienerIto W hH n (f n)) (X.val : Lp ℝ 2 P) ∧
      HasSum (fun n => (n.factorial : ℝ) * ‖f n‖ ^ 2) (‖X‖ ^ 2) := by
  let e := (homogeneousChaos_isHilbertSum W).linearIsometryEquiv
  let z := e X
  choose f hf using fun n => (homogeneousChaos_existsUnique_kernel W hH n (z n)).exists
  refine ⟨f, ?_, ?_⟩
  · have hs := (homogeneousChaos_isHilbertSum W).hasSum_linearIsometryEquiv_symm z
    change HasSum _ (e.symm (e X)) at hs
    rw [e.symm_apply_apply] at hs
    simpa only [hf, Submodule.subtypeL_apply, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] using (NoiseL2 W).subtypeL.hasSum hs
  · have hs := lp.hasSum_inner (𝕜 := ℝ) z z
    simp only [real_inner_self_eq_norm_sq] at hs
    rw [show ‖z‖ = ‖X‖ from e.norm_map X] at hs
    convert hs using 2 with n
    rw [← spectralWienerIto_norm_sq W hH n, hf]
    rfl

/-- Pairing an expansion against an arbitrary order-m integral recovers the
corresponding kernel through the factorial isometry. -/
theorem spectralWienerIto_expansion_pairing (hH : H < cap) {X : Lp ℝ 2 P}
    {f : (n : ℕ) → symmetricSpectralPower H n}
    (hf : HasSum (fun n => spectralWienerIto W hH n (f n)) X)
    (m : ℕ) (u : symmetricSpectralPower H m) :
    inner ℝ (spectralWienerIto W hH m u) X = (m.factorial : ℝ) * inner ℝ u (f m) := by
  have hs := (innerSL ℝ (spectralWienerIto W hH m u)).hasSum hf
  simp only [innerSL_apply_apply] at hs
  apply hs.unique
  convert hasSum_ite_eq m ((m.factorial : ℝ) * inner ℝ u (f m)) using 1
  ext n
  split_ifs with h
  · subst n
    exact spectralWienerIto_inner W hH m u (f m)
  · exact spectralWienerIto_cross_inner W hH (Ne.symm h) u (f n)

/-- Uniqueness holds for any two convergent series of spectral multiple integrals. -/
theorem spectralWienerIto_expansion_unique (hH : H < cap) {X : Lp ℝ 2 P}
    {f g : (n : ℕ) → symmetricSpectralPower H n}
    (hf : HasSum (fun n => spectralWienerIto W hH n (f n)) X)
    (hg : HasSum (fun n => spectralWienerIto W hH n (g n)) X) : f = g := by
  funext m
  let u := f m - g m
  have hp : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have heq := (spectralWienerIto_expansion_pairing W hH hf m u).symm.trans
    (spectralWienerIto_expansion_pairing W hH hg m u)
  have hz : inner ℝ u u = 0 := by
    rw [show u = f m - g m from rfl, inner_sub_right, sub_eq_zero]
    exact mul_left_cancel₀ hp heq
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end WXZ
