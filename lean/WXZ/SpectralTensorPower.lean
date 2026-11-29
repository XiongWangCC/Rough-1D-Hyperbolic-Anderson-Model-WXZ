import WXZ.FiniteChaos
import WXZ.SpectralTensorProduct
import WXZ.Symmetrization
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Normed.Operator.Extend

/-! Real tensor powers in the product spectral measure, including the diagonal
generators for the symmetric powers. The empty product gives order zero. -/
noncomputable section

open MeasureTheory
namespace WXZ
variable {cap : ℝ}
variable {H : ℝ} {n : ℕ}

private theorem spectralPureTensor_memLp (v : Fin n → spectralSpace H) :
    MemLp (fun ξ : Fin n → ℝ => ∏ i, (v i).val (ξ i)) 2
      (Measure.pi fun _ : Fin n => spectralMeasure H) := by
  apply (memLp_two_iff_integrable_sq_norm _).mpr
  · simpa only [norm_prod, ← Finset.prod_pow] using
      (Integrable.fintype_prod (μ := fun _ : Fin n => spectralMeasure H)
        (f := fun i x => ‖(v i).val x‖ ^ 2) (fun i => (Lp.memLp (v i).val).norm.integrable_sq))
  · apply Measurable.aestronglyMeasurable
    exact Finset.measurable_fun_prod _ (fun i _ =>
      (Lp.stronglyMeasurable (v i).val).measurable.comp (measurable_pi_apply i))

/-- Product representative of an elementary ordered real tensor. -/
def spectralPureTensor (v : Fin n → spectralSpace H) : KernelL2 (Fin n) (spectralMeasure H) :=
  (spectralPureTensor_memLp v).toLp _

theorem spectralPureTensor_ae (v : Fin n → spectralSpace H) :
    ⇑(spectralPureTensor v) =ᵐ[Measure.pi fun _ : Fin n => spectralMeasure H]
      fun ξ => ∏ i, (v i).val (ξ i) := (spectralPureTensor_memLp v).coeFn_toLp

theorem spectralPureTensor_complex_inner (v w : Fin n → spectralSpace H) :
    inner ℂ (spectralPureTensor v) (spectralPureTensor w) =
      ∏ i, inner ℂ (v i).val (w i).val := by
  simp only [L2.inner_def]
  rw [← integral_fintype_prod_eq_prod (fun i (x : ℝ) => inner ℂ ((v i).val x) ((w i).val x))]
  apply integral_congr_ae
  filter_upwards [spectralPureTensor_ae v, spectralPureTensor_ae w] with ξ hv hw
  simp only [hv, hw, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]

/-- Factorization of the real Hilbert inner product of arbitrary ordered generators. -/
theorem spectralPureTensor_real_inner (v w : Fin n → spectralSpace H) :
    inner ℝ (spectralPureTensor v) (spectralPureTensor w) =
      ∏ i, inner ℝ (v i) (w i) := by
  calc
    _ = (inner ℂ (spectralPureTensor v) (spectralPureTensor w)).re := by
      rw [L2.inner_def, L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)
    _ = _ := by simp only [spectralPureTensor_complex_inner, spectralSpace_complex_inner,
                           ← Complex.ofReal_prod, Complex.ofReal_re]

theorem spectralPureTensor_inner (hH : H < cap) (v w : Fin n → spectralSpace H) :
    inner ℝ (spectralPureTensor v) (spectralPureTensor w) =
      ∏ i, inner ℝ (v i) (w i) :=
  spectralPureTensor_real_inner v w

/-- Squared norm of any finite real linear combination, directly in product spectral L². -/
theorem spectralPureTensor_sum_norm_sq (hH : H < cap) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (v : ι → Fin n → spectralSpace H) :
    ‖∑ i ∈ s, c i • spectralPureTensor (v i)‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, c i * (c j * ∏ k, inner ℝ (v i k) (v j k)) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, spectralPureTensor_inner hH]
  simp_rw [mul_left_comm]

/-- The complete real tensor power, realized as the closed span of product generators. -/
def spectralTensorPower (H : ℝ) (n : ℕ) : Submodule ℝ (KernelL2 (Fin n) (spectralMeasure H)) :=
  (Submodule.span ℝ (Set.range (spectralPureTensor (H := H) (n := n)))).topologicalClosure

instance (H : ℝ) (n : ℕ) : CompleteSpace (spectralTensorPower H n) := by
  unfold spectralTensorPower
  infer_instance

def spectralTensorEmbedding (H : ℝ) (n : ℕ) :
    spectralTensorPower H n →ₗᵢ[ℝ] KernelL2 (Fin n) (spectralMeasure H) :=
  (spectralTensorPower H n).subtypeₗᵢ

theorem spectralPureTensor_mem (v : Fin n → spectralSpace H) :
    spectralPureTensor v ∈ spectralTensorPower H n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, rfl⟩)

/-- The complete symmetric real tensor power in the diagonal-power realization. -/
def symmetricSpectralPower (H : ℝ) (n : ℕ) : Submodule ℝ (KernelL2 (Fin n) (spectralMeasure H)) :=
  (Submodule.span ℝ (Set.range (fun h : spectralSpace H =>
    spectralPureTensor (fun _ : Fin n => h)))).topologicalClosure

instance (H : ℝ) (n : ℕ) : CompleteSpace (symmetricSpectralPower H n) := by
  unfold symmetricSpectralPower
  infer_instance

theorem symmetricSpectralPower_le : symmetricSpectralPower H n ≤ spectralTensorPower H n := by
  apply Submodule.topologicalClosure_mono
  exact Submodule.span_mono (by rintro _ ⟨h, rfl⟩; exact ⟨fun _ => h, rfl⟩)

/-- The pure power in the symmetric space, ready to pair with the Hermite polynomial. -/
def spectralDiagonalTensor (n : ℕ) (h : spectralSpace H) : symmetricSpectralPower H n :=
  ⟨spectralPureTensor (fun _ => h),
   Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, rfl⟩)⟩

theorem spectralDiagonalTensor_real_inner (n : ℕ) (f g : spectralSpace H) :
    inner ℝ (spectralDiagonalTensor n f) (spectralDiagonalTensor n g) = (inner ℝ f g) ^ n := by
  change inner ℝ (spectralPureTensor _) (spectralPureTensor _) = _
  simp [spectralPureTensor_real_inner]

theorem spectralDiagonalTensor_inner (hH : H < cap) (n : ℕ) (f g : spectralSpace H) :
    inner ℝ (spectralDiagonalTensor n f) (spectralDiagonalTensor n g) = (inner ℝ f g) ^ n :=
  spectralDiagonalTensor_real_inner n f g


/-- Finite linear combinations of diagonal generators are dense in the symmetric space. -/
theorem symmetricSpectralPower_dense :
    (Submodule.span ℝ (Set.range (spectralDiagonalTensor (H := H) n))).topologicalClosure = ⊤ := by
  apply top_unique
  intro x _
  apply closure_subtype.mpr
  change x.val ∈ closure (((Submodule.span ℝ (Set.range (spectralDiagonalTensor (H := H) n))).map
    (symmetricSpectralPower H n).subtype : Submodule ℝ _) : Set _)
  rw [Submodule.map_span, ← Set.range_comp]
  exact x.property

/-- Any normalized family in a real Hilbert space with the pure-power Gram matrix
extends isometrically over the entire symmetric tensor power. -/
theorem symmetricSpectralPower_gram_extension {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (n : ℕ)
    (B : spectralSpace H → F) (hB : ∀ f g, inner ℝ (B f) (B g) = (inner ℝ f g) ^ n) :
    ∃ U : symmetricSpectralPower H n →ₗᵢ[ℝ] F, ∀ f, U (spectralDiagonalTensor n f) = B f := by
  let e := Finsupp.linearCombination ℝ (spectralDiagonalTensor (H := H) n)
  let b := Finsupp.linearCombination ℝ B
  have he : DenseRange e := by
    change Dense (LinearMap.range e : Set (symmetricSpectralPower H n))
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    simpa only [e, Finsupp.range_linearCombination] using
      (symmetricSpectralPower_dense (H := H) (n := n))
  have hn (x : spectralSpace H →₀ ℝ) : ‖b x‖ = ‖e x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← real_inner_self_eq_norm_sq, b, e, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, spectralDiagonalTensor_real_inner,
      hB]
  refine ⟨b.extendOfIsometry he hn, fun f => ?_⟩
  simpa [e, b] using (LinearMap.extendOfIsometry_eq (f := b) he hn (Finsupp.single f 1))

theorem exists_symmetricSpectralPower_isometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (hH : H < cap) (n : ℕ)
    (B : spectralSpace H → F) (hB : ∀ f g, inner ℝ (B f) (B g) = (inner ℝ f g) ^ n) :
    ∃ U : symmetricSpectralPower H n →ₗᵢ[ℝ] F, ∀ f, U (spectralDiagonalTensor n f) = B f :=
  symmetricSpectralPower_gram_extension n B hB


section WienerIto

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P)

private theorem wickNormalization_gram (n : ℕ) (f g : spectralSpace H) :
    inner ℝ ((Real.sqrt (n.factorial : ℝ))⁻¹ • wickPowerLp W f n)
      ((Real.sqrt (n.factorial : ℝ))⁻¹ • wickPowerLp W g n) = (inner ℝ f g) ^ n := by
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [real_inner_smul_left, real_inner_smul_right, inner_wickPowerLp, ite_eq_left rfl]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]
  rw [Real.sq_sqrt hp.le]

private def normalizedWienerIto (n : ℕ) :
    symmetricSpectralPower H n →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (symmetricSpectralPower_gram_extension n _ (wickNormalization_gram W n)).choose

/-- The order-`n` Wiener–Itô integral on the given field's probability space,
with the factorial normalization of the manuscript. -/
def wienerItoIntegral (n : ℕ) :
    symmetricSpectralPower H n →L[ℝ] Lp ℝ 2 P :=
  Real.sqrt (n.factorial : ℝ) • (normalizedWienerIto W n).toContinuousLinearMap

def spectralWienerIto (hH : H < cap) (n : ℕ) :
    symmetricSpectralPower H n →L[ℝ] Lp ℝ 2 P :=
  wienerItoIntegral W n

theorem wienerItoIntegral_diagonal (n : ℕ) (f : spectralSpace H) :
    wienerItoIntegral W n (spectralDiagonalTensor n f) = wickPowerLp W f n := by
  have h := (symmetricSpectralPower_gram_extension n _ (wickNormalization_gram W n)).choose_spec f
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  change Real.sqrt (n.factorial : ℝ) • normalizedWienerIto W n (spectralDiagonalTensor n f) = _
  rw [show normalizedWienerIto W n (spectralDiagonalTensor n f) = _ from h, smul_smul,
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hp)), one_smul]

theorem spectralWienerIto_diagonal (hH : H < cap) (n : ℕ) (f : spectralSpace H) :
    spectralWienerIto W hH n (spectralDiagonalTensor n f) = wickPowerLp W f n :=
  wienerItoIntegral_diagonal W n f

theorem wienerItoIntegral_inner (n : ℕ) (f g : symmetricSpectralPower H n) :
    inner ℝ (wienerItoIntegral W n f) (wienerItoIntegral W n g) =
      n.factorial * inner ℝ f g := by
  change inner ℝ (Real.sqrt _ • normalizedWienerIto W n f)
    (Real.sqrt _ • normalizedWienerIto W n g) = _
  rw [real_inner_smul_left, real_inner_smul_right, LinearIsometry.inner_map_map,
    ← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

theorem spectralWienerIto_inner (hH : H < cap) (n : ℕ) (f g : symmetricSpectralPower H n) :
    inner ℝ (spectralWienerIto W hH n f) (spectralWienerIto W hH n g) =
      n.factorial * inner ℝ f g :=
  wienerItoIntegral_inner W n f g

theorem wienerItoIntegral_norm_sq (n : ℕ) (f : symmetricSpectralPower H n) :
    ‖wienerItoIntegral W n f‖ ^ 2 = n.factorial * ‖f‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using wienerItoIntegral_inner W n f f

theorem spectralWienerIto_norm_sq (hH : H < cap) (n : ℕ) (f : symmetricSpectralPower H n) :
    ‖spectralWienerIto W hH n f‖ ^ 2 = n.factorial * ‖f‖ ^ 2 :=
  wienerItoIntegral_norm_sq W n f

end WienerIto

end WXZ
