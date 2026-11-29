import WXZ.SymmetricTensorAverage

/-! Pure diagonal tests of full tensor symmetrization. -/
noncomputable section
open MeasureTheory
namespace WXZ
variable {H : ℝ} {n : ℕ}

private theorem permute_diagonal (σ : Equiv.Perm (Fin n)) (h : spectralSpace H) :
    permuteKernel (spectralMeasure H) σ (spectralDiagonalTensor n h).val =
      (spectralDiagonalTensor n h).val := by
  let v := fun _ : Fin n => h
  apply Lp.ext
  filter_upwards [permuteKernel_ae_of_rep σ (spectralPureTensor_ae v), spectralPureTensor_ae v]
    with ξ h₁ h₂
  exact h₁.trans (((σ.symm.prod_comp (fun i => h.val (ξ i)))).trans h₂.symm)

/-- Pure diagonal tensors pair identically before and after the permutation average. -/
theorem diagonal_inner_symmetrizeKernel (h : spectralSpace H) (f : KernelL2 (Fin n) (spectralMeasure H)) :
    inner ℝ (spectralDiagonalTensor n h).val (symmetrizeKernel (spectralMeasure H) f) =
      inner ℝ (spectralDiagonalTensor n h).val f := by
  classical
  let D := (spectralDiagonalTensor n h).val
  have hp (σ : Equiv.Perm (Fin n)) :
      inner ℝ D (permuteKernel (spectralMeasure H) σ f) = inner ℝ D f := by
    let I := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℝ _
      (measurePreserving_piCongrLeft (fun _ : Fin n => spectralMeasure H) σ)
    have hfix : I D = D := permute_diagonal σ h
    change inner ℝ D (I f) = _
    simpa only [hfix] using (I.inner_map_map D f)
  rw [← symmetrizationCLM_apply]
  simp only [symmetrizationCLM, smul_apply, sum_apply]
  change inner ℝ D ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ, permuteKernel (spectralMeasure H) σ f) = _
  rw [real_inner_smul_right, inner_sum]
  simp [hp, nsmul_eq_mul, Fintype.card_ne_zero]
  rfl

/-- Equality of a pair of symmetric tensors can be tested on every pure power. -/
theorem symmetricTensor_eq_of_diagonal_inner {f g : symmetricSpectralPower H n}
    (hf : ∀ h, inner ℝ (spectralDiagonalTensor n h) f = inner ℝ (spectralDiagonalTensor n h) g) :
    f = g := by
  let L := innerSL ℝ f
  let M := innerSL ℝ g
  have hd : Set.range (spectralDiagonalTensor (H := H) n) ⊆ L.toLinearMap.eqLocus M.toLinearMap := by
    rintro _ ⟨h, rfl⟩
    change inner ℝ f (spectralDiagonalTensor n h) = inner ℝ g (spectralDiagonalTensor n h)
    simpa only [real_inner_comm f (spectralDiagonalTensor n h), real_inner_comm g (spectralDiagonalTensor n h)] using hf h
  have hz : (⊤ : Submodule ℝ (symmetricSpectralPower H n)) ≤ L.toLinearMap.eqLocus M.toLinearMap := by
    rw [← symmetricSpectralPower_dense]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hd)
      (isClosed_eq L.continuous M.continuous)
  have he := hz (Submodule.mem_top (x := f-g))
  change inner ℝ f (f-g) = inner ℝ g (f-g) at he
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [inner_sub_left, he, sub_self] : inner ℝ (f-g) (f-g) = 0))

end WXZ
