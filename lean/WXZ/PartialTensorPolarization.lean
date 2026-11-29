import WXZ.PhysicalPartialTensor
import WXZ.PartialSpectralPower

/-! Polarization with a reserved final factor and its use in the physical convolution tensor. -/
noncomputable section
open MeasureTheory
namespace WXZ
variable {cap : ℝ}
variable {H : ℝ} {n : ℕ}

private abbrev M (H : ℝ) (n : ℕ) := Measure.pi fun _ : Fin n => spectralMeasure H

/-- Symmetrizing after one coordinate permutation leaves the full average invariant. -/
theorem symmetrizeKernel_permuteKernel (σ : Equiv.Perm (Fin n))
    (f : KernelL2 (Fin n) (spectralMeasure H)) :
    symmetrizeKernel (spectralMeasure H) (permuteKernel (spectralMeasure H) σ f) =
      symmetrizeKernel (spectralMeasure H) f := by
  apply Lp.ext
  have hf : ⇑f =ᵐ[M H n] ⇑f := Filter.EventuallyEq.rfl
  filter_upwards [symmetrizeKernel_ae_of_rep (permuteKernel_ae_of_rep σ hf),
    symmetrizeKernel_ae_of_rep hf] with ξ hl hr
  rw [hl, hr]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ : Equiv.Perm (Fin n) => f (fun i => ξ (τ.symm i)))

theorem symmetrizeKernel_partialSymmetrizeFin (f : KernelL2 (Fin (n+1)) (spectralMeasure H)) :
    symmetrizeKernel (spectralMeasure H) (partialSymmetrizeFin f) =
      symmetrizeKernel (spectralMeasure H) f := by
  classical
  simp only [partialSymmetrizeFin, ← symmetrizationCLM_apply, map_smul, map_sum]
  simp only [symmetrizationCLM_apply, symmetrizeKernel_permuteKernel, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp [Nat.factorial_ne_zero]

private theorem partial_generator_sum_ae (v : Fin (n+1) → spectralSpace H) (s : Finset (Fin n)) :
    ⇑(partialSpectralPure n (∑ j ∈ s, v j.castSucc, v (Fin.last n))) =ᵐ[M H (n+1)]
      fun ξ => (∏ i : Fin n, ∑ j ∈ s, (v j.castSucc).val (ξ i.castSucc)) *
        (v (Fin.last n)).val (ξ (Fin.last n)) := by
  have he (i : Fin n) : ∀ᵐ ξ ∂(M H (n+1)),
      (∑ j ∈ s, v j.castSucc).val (ξ i.castSucc) = ∑ j ∈ s, (v j.castSucc).val (ξ i.castSucc) := by
    simp only [Submodule.coe_sum]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => spectralMeasure H) i.castSucc).ae_eq_comp
      (Lp.coeFn_fun_finsetSum s (fun j => (v j.castSucc).val))
  filter_upwards [spectralPureTensor_ae (Fin.snoc (fun _ : Fin n => ∑ j ∈ s, v j.castSucc) (v (Fin.last n))),
      ae_all_iff.mpr he] with ξ hξ hi
  rw [partialSpectralPure, hξ, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hi]

/-- A partial average of elementary real tensors is a signed combination of
tensors diagonal in exactly the first n factors. -/
theorem partialSymmetrizeFin_spectralPureTensor (v : Fin (n+1) → spectralSpace H) :
    partialSymmetrizeFin (spectralPureTensor v) =
      (n.factorial : ℝ)⁻¹ • ∑ s : Finset (Fin n), ((-1 : ℝ)^s.card) •
        partialSpectralPure n (∑ j ∈ sᶜ, v j.castSucc, v (Fin.last n)) := by
  classical
  let T := fun s : Finset (Fin n) => partialSpectralPure n (∑ j ∈ sᶜ, v j.castSucc, v (Fin.last n))
  let V := fun s : Finset (Fin n) => ((-1 : ℝ)^s.card) • T s
  have hv (s : Finset (Fin n)) : ⇑(V s) =ᵐ[M H (n+1)] fun ξ =>
      ((-1 : ℝ)^s.card) • ((∏ i : Fin n, ∑ j ∈ sᶜ, (v j.castSucc).val (ξ i.castSucc)) *
        (v (Fin.last n)).val (ξ (Fin.last n))) := by
    filter_upwards [Lp.coeFn_smul ((-1 : ℝ)^s.card) (T s), partial_generator_sum_ae v sᶜ] with ξ hc hd
    change _ = ((-1 : ℝ)^s.card) • T s ξ at hc
    exact hc.trans (congrArg _ hd)
  apply Lp.ext
  filter_upwards [partialSymmetrizeFin_ae (spectralPureTensor_ae v),
    Lp.coeFn_smul (n.factorial : ℝ)⁻¹ (∑ s, V s), Lp.coeFn_fun_finsetSum Finset.univ V,
    ae_all_iff.mpr hv] with ξ hl hc hs hvξ
  rw [hl]
  change _ = (((n.factorial : ℝ)⁻¹ • ∑ s, V s) ξ)
  rw [hc]
  change _ = (n.factorial : ℝ)⁻¹ • (∑ s, V s) ξ
  rw [hs]
  congr 1
  simp_rw [Fin.prod_univ_castSucc (fun i : Fin (n+1) => _)]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, ← Finset.sum_mul]
  let a := fun i j : Fin n => (v j.castSucc).val (ξ i.castSucc)
  have hσ (σ : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, (v i.castSucc).val (ξ ((σ.symm i).castSucc))) = ∏ i, a i (σ i) := by
    simpa only [a, Equiv.symm_apply_apply] using
      (Equiv.prod_comp σ (fun i => (v i.castSucc).val (ξ ((σ.symm i).castSucc)))).symm
  simp_rw [hσ]
  rw [perm_sum_prod_polarization a, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [hvξ]
  simp [a, zsmul_eq_mul, Complex.real_smul, mul_assoc]

/-- Partial-coordinate symmetrization realizes the closed span of tensors with
identical first n factors and a separate output direction. -/
theorem partialSymmetrizeFin_mem_partialSpectralPower {f : KernelL2 (Fin (n+1)) (spectralMeasure H)}
    (hf : f ∈ spectralTensorPower H (n+1)) : partialSymmetrizeFin f ∈ partialSpectralPower H n := by
  classical
  let A : KernelL2 (Fin (n+1)) (spectralMeasure H) →L[ℝ] KernelL2 (Fin (n+1)) (spectralMeasure H) :=
    (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℂ) (p := 2) _
      (measurePreserving_piCongrLeft (fun _ : Fin (n+1) => spectralMeasure H) (permuteFixingLast σ))).toContinuousLinearMap
  have hA (g) : A g = partialSymmetrizeFin g := by
    simp only [A, smul_apply, sum_apply]
    rfl
  let D := partialSpectralPower H n
  have hclosed : IsClosed (D : Set (KernelL2 (Fin (n+1)) (spectralMeasure H))) := by
    unfold D partialSpectralPower
    exact Submodule.isClosed_topologicalClosure _
  have hl : spectralTensorPower H (n+1) ≤ D.comap A.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (hclosed.preimage A.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change A (spectralPureTensor v) ∈ D
    rw [hA, partialSymmetrizeFin_spectralPureTensor]
    apply D.smul_mem
    apply D.sum_mem
    intro s _
    exact D.smul_mem _ (partialSpectralGenerator n (∑ j ∈ sᶜ, v j.castSucc, v (Fin.last n))).property
  rw [← hA]
  exact hl hf

variable [Fact (cap ≤ 1)] {t : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) (ht : 0 ≤ t)

/-- The actual time-integrated physical tensor in the coefficient domain of
the spectral-space-valued Wiener–Itô expansion. -/
def physicalPartialCoefficient (n : ℕ) (x : ℝ) : partialSpectralPower H n :=
  ⟨(physicalPartialTensor hlo hhi ht n x).val,
   partialSymmetrizeFin_mem_partialSpectralPower (physicalOrderedTensor hlo hhi ht (n+1) x).property⟩

/-- Full symmetrization promotes the physical partial coefficient exactly to
the next-order symmetric coefficient of the scalar solution series. -/
theorem symmetrize_physicalPartialCoefficient (n : ℕ) (x : ℝ) :
    symmetrizePartialSpectralPower (physicalPartialCoefficient hlo hhi ht n x) =
      physicalSymmetricTensor hlo hhi ht (n+1) x := by
  apply Subtype.ext
  change symmetrizeKernel _ (partialSymmetrizeFin _) = physicalSymmetricFourierLp hlo hhi ht (n+1) x
  rw [symmetrizeKernel_partialSymmetrizeFin, physicalSymmetricFourierLp_eq_symmetrizeKernel]
  rfl

end WXZ
