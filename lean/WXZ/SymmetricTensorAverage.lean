import WXZ.SpectralTensorPower
import WXZ.PhysicalSymmetricFourier
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! Polarization by inclusion-exclusion and the real symmetric tensor power. -/
noncomputable section
open MeasureTheory
namespace WXZ

/-- The permutation sum of a product is an alternating sum of products of
coordinate sums. A subset indexes the factors omitted from the diagonal power. -/
theorem perm_sum_prod_polarization {n : ℕ} (a : Fin n → Fin n → ℂ) :
    ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i) =
      ∑ s : Finset (Fin n), (-1 : ℤ)^s.card • ∏ i, ∑ j ∈ sᶜ, a i j := by
  classical
  let miss := fun j : Fin n => Finset.univ.filter (fun f : Fin n → Fin n => ∀ i, f i ≠ j)
  have hinf (s : Finset (Fin n)) (F : Fin n → Finset (Fin n → Fin n)) (f : Fin n → Fin n) :
      f ∈ s.inf F ↔ ∀ j ∈ s, f ∈ F j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [ih]
  have hs (f : Fin n → Fin n) :
      f ∈ Finset.univ.inf (fun i => (miss i)ᶜ) ↔ Function.Surjective f := by
    simp [hinf, miss, Function.Surjective]
  have hm (s : Finset (Fin n)) : s.inf miss = Fintype.piFinset (fun _ : Fin n => sᶜ) := by
    ext f
    simp only [hinf, miss, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_compl]
    grind
  calc
    _ = ∑ f ∈ Finset.univ.inf (fun i => (miss i)ᶜ), ∏ i, a i (f i) := by
      apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      · exact fun σ _ => (hs σ).2 σ.surjective
      · intro σ _ τ _ h
        exact Equiv.ext (congrFun h)
      · intro f hf
        let e := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr ((hs f).1 hf), (hs f).1 hf⟩
        exact ⟨e, Finset.mem_univ _, rfl⟩
      · intros
        rfl
    _ = _ := by
      rw [Finset.inclusion_exclusion_sum_inf_compl]
      simp only [Finset.powerset_univ, hm, Finset.prod_univ_sum]

private theorem symmetrizeKernel_explicit {ι X : Type*} [Fintype ι] [d : DecidableEq ι]
    [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : KernelL2 ι μ) :
    symmetrizeKernel μ f = (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ •
      ∑ σ : Equiv.Perm ι, permuteKernel μ σ f := by
  have hd : d = fun i j => Classical.propDecidable (i = j) := Subsingleton.elim _ _
  subst d
  rfl

variable {H : ℝ} {n : ℕ}

private abbrev Kμ (H : ℝ) (n : ℕ) := Measure.pi fun _ : Fin n => spectralMeasure H

/-- The coordinate average as a real continuous linear map on the ambient L² space. -/
def symmetrizationCLM (H : ℝ) (n : ℕ) : KernelL2 (Fin n) (spectralMeasure H) →L[ℝ]
    KernelL2 (Fin n) (spectralMeasure H) := by
  classical
  exact (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℂ) (p := 2) _
      (measurePreserving_piCongrLeft (fun _ : Fin n => spectralMeasure H) σ)).toContinuousLinearMap

theorem symmetrizationCLM_apply (f : KernelL2 (Fin n) (spectralMeasure H)) :
    symmetrizationCLM H n f = symmetrizeKernel (spectralMeasure H) f := by
  classical
  rw [symmetrizeKernel_explicit]
  simp only [symmetrizationCLM, smul_apply, sum_apply]
  rfl

theorem permuteKernel_ae_of_rep (σ : Equiv.Perm (Fin n))
    {f : KernelL2 (Fin n) (spectralMeasure H)} {F : (Fin n → ℝ) → ℂ}
    (hf : ⇑f =ᵐ[Kμ H n] F) :
    ⇑(permuteKernel (spectralMeasure H) σ f) =ᵐ[Kμ H n] fun ξ => F (fun i => ξ (σ.symm i)) := by
  let m := measurePreserving_piCongrLeft (fun _ : Fin n => spectralMeasure H) σ
  refine ((Lp.coeFn_compMeasurePreserving f m).trans (m.quasiMeasurePreserving.ae_eq_comp hf)).trans ?_
  filter_upwards with ξ
  change F ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ) ξ) = _
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  simp only [Equiv.symm_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]

/-- A pointwise representative of the L² average. The inverse arises from
the pushforward convention for a coordinate permutation. -/
theorem symmetrizeKernel_ae_of_rep {f : KernelL2 (Fin n) (spectralMeasure H)}
    {F : (Fin n → ℝ) → ℂ} (hf : ⇑f =ᵐ[Kμ H n] F) :
    ⇑(symmetrizeKernel (spectralMeasure H) f) =ᵐ[Kμ H n]
      fun ξ => (n.factorial : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), F (fun i => ξ (σ.symm i)) := by
  classical
  let P := fun σ : Equiv.Perm (Fin n) => permuteKernel (spectralMeasure H) σ f
  have hp (σ : Equiv.Perm (Fin n)) :
      ⇑(P σ) =ᵐ[Kμ H n] fun ξ => F (fun i => ξ (σ.symm i)) := permuteKernel_ae_of_rep σ hf
  rw [symmetrizeKernel_explicit, Fintype.card_perm, Fintype.card_fin]
  change ⇑((n.factorial : ℝ)⁻¹ • ∑ σ, P σ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (n.factorial : ℝ)⁻¹ (∑ σ, P σ),
    Lp.coeFn_fun_finsetSum Finset.univ P, ae_all_iff.mpr hp] with ξ hc hs hσ
  simpa only [Pi.smul_apply, hs, hσ] using hc

private theorem diagonal_sum_ae (v : Fin n → spectralSpace H) (s : Finset (Fin n)) :
    ⇑(spectralPureTensor (fun _ : Fin n => ∑ j ∈ s, v j)) =ᵐ[Kμ H n]
      fun ξ => ∏ i, ∑ j ∈ s, (v j).val (ξ i) := by
  have he (i : Fin n) : ∀ᵐ ξ ∂(Kμ H n),
      (∑ j ∈ s, v j).val (ξ i) = ∑ j ∈ s, (v j).val (ξ i) := by
    simp only [Submodule.coe_sum]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => spectralMeasure H) i).ae_eq_comp
      (Lp.coeFn_fun_finsetSum s (fun j => (v j).val))
  filter_upwards [spectralPureTensor_ae (fun _ : Fin n => ∑ j ∈ s, v j),
      ae_all_iff.mpr he] with ξ ht heξ
  simp only [ht, heξ]

/-- Alternating diagonal powers recover the full unnormalized sum of
permutations; the factorial gives the normalized symmetric tensor. -/
theorem symmetrizeKernel_spectralPureTensor (v : Fin n → spectralSpace H) :
    symmetrizeKernel (spectralMeasure H) (spectralPureTensor v) =
      (n.factorial : ℝ)⁻¹ • ∑ s : Finset (Fin n), ((-1 : ℝ)^s.card) •
        spectralPureTensor (fun _ : Fin n => ∑ j ∈ sᶜ, v j) := by
  classical
  let T := fun s : Finset (Fin n) => spectralPureTensor (fun _ : Fin n => ∑ j ∈ sᶜ, v j)
  let V := fun s : Finset (Fin n) => ((-1 : ℝ)^s.card) • T s
  apply Lp.ext
  have hv (s : Finset (Fin n)) : ⇑(V s) =ᵐ[Kμ H n] fun ξ =>
      ((-1 : ℝ)^s.card) • ∏ i, ∑ j ∈ sᶜ, (v j).val (ξ i) := by
    filter_upwards [Lp.coeFn_smul ((-1 : ℝ)^s.card) (T s), diagonal_sum_ae v sᶜ] with ξ hc hd
    change _ = ((-1 : ℝ)^s.card) • T s ξ at hc
    exact hc.trans (congrArg _ hd)
  filter_upwards [symmetrizeKernel_ae_of_rep (spectralPureTensor_ae v),
    Lp.coeFn_smul (n.factorial : ℝ)⁻¹ (∑ s, V s), Lp.coeFn_fun_finsetSum Finset.univ V,
    ae_all_iff.mpr hv] with ξ hleft hconst hsum hvξ
  rw [hleft]
  change _ = (((n.factorial : ℝ)⁻¹ • ∑ s, V s) ξ)
  rw [hconst]
  change _ = (n.factorial : ℝ)⁻¹ • (∑ s, V s) ξ
  rw [hsum]
  congr 1
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, (v (σ i)).val (ξ i) := by
      apply Finset.sum_congr rfl
      intro σ _
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.prod_comp σ (fun i => (v i).val (ξ (σ.symm i)))).symm
    _ = _ := by
      rw [perm_sum_prod_polarization (fun i j => (v j).val (ξ i))]
      apply Finset.sum_congr rfl
      intro s _
      rw [hvξ s]
      simp [zsmul_eq_mul, Complex.real_smul]

/-- Symmetrization sends the completed ordered real spectral tensor power
into the closed span of pure diagonal powers. -/
theorem symmetrizeKernel_mem_symmetricSpectralPower
    {f : KernelL2 (Fin n) (spectralMeasure H)} (hf : f ∈ spectralTensorPower H n) :
    symmetrizeKernel (spectralMeasure H) f ∈ symmetricSpectralPower H n := by
  classical
  let A := symmetrizationCLM H n
  let D := symmetricSpectralPower H n
  have hclosed : IsClosed (D : Set (KernelL2 (Fin n) (spectralMeasure H))) := by
    unfold D symmetricSpectralPower
    exact Submodule.isClosed_topologicalClosure _
  have hl : spectralTensorPower H n ≤ D.comap A.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (hclosed.preimage A.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change symmetrizationCLM H n (spectralPureTensor v) ∈ D
    rw [symmetrizationCLM_apply, symmetrizeKernel_spectralPureTensor]
    apply D.smul_mem
    apply D.sum_mem
    intro s _
    exact D.smul_mem _ (spectralDiagonalTensor n (∑ j ∈ sᶜ, v j)).property
  rw [← symmetrizationCLM_apply]
  exact hl hf

/-- The L² symmetrization of any ordered representative agrees almost
everywhere with the Fourier transform of the pointwise physical average. -/
theorem symmetrizeKernel_physicalFourier_ae {f : KernelL2 (Fin n) (spectralMeasure H)}
    {t x : ℝ} (hf : ⇑f =ᵐ[Kμ H n] spatialFourier (physicalOrderedKernel n t x)) :
    ⇑(symmetrizeKernel (spectralMeasure H) f) =ᵐ[Kμ H n]
      spatialFourier (physicalSymmetricKernel n t x) := by
  classical
  filter_upwards [symmetrizeKernel_ae_of_rep hf] with ξ hξ
  rw [hξ, spatialFourier_physicalSymmetricKernel, symmetrizedSpectralKernel]
  simp only [spatialFourier_physicalOrderedKernel, Equiv.sum_comp, ← Finset.mul_sum,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hinv := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ : Equiv.Perm (Fin n) => orderedSpectralKernel n t (fun i => ξ (σ i)))
  change (∑ σ : Equiv.Perm (Fin n), orderedSpectralKernel n t (fun i => ξ (σ.symm i))) = _ at hinv
  rw [hinv]
  ring

private theorem permuteKernel_spectralPureTensor (σ : Equiv.Perm (Fin n)) (v : Fin n → spectralSpace H) :
    permuteKernel (spectralMeasure H) σ (spectralPureTensor v) =
      spectralPureTensor (fun i => v (σ i)) := by
  apply Lp.ext
  filter_upwards [permuteKernel_ae_of_rep σ (spectralPureTensor_ae v),
    spectralPureTensor_ae (fun i => v (σ i))] with ξ hl hr
  rw [hl, hr]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp σ (fun i => (v i).val (ξ (σ.symm i)))).symm

private theorem permuteKernel_mem_spectralTensorPower (σ : Equiv.Perm (Fin n))
    {f : KernelL2 (Fin n) (spectralMeasure H)} (hf : f ∈ spectralTensorPower H n) :
    permuteKernel (spectralMeasure H) σ f ∈ spectralTensorPower H n := by
  let A := (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℂ) (p := 2) _
    (measurePreserving_piCongrLeft (fun _ : Fin n => spectralMeasure H) σ)).toContinuousLinearMap
  let D := spectralTensorPower H n
  have hc : IsClosed (D : Set (KernelL2 (Fin n) (spectralMeasure H))) := by
    unfold D spectralTensorPower
    exact Submodule.isClosed_topologicalClosure _
  have h : D ≤ D.comap A.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (hc.preimage A.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change permuteKernel (spectralMeasure H) σ (spectralPureTensor v) ∈ spectralTensorPower H n
    rw [permuteKernel_spectralPureTensor]
    exact spectralPureTensor_mem _
  exact h hf

/-- Extend a permutation by fixing the final spatial coordinate of the ordered wave kernel. -/
def permuteFixingLast (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' (Fin.last n)).symm.permCongr σ.optionCongr

@[simp] theorem permuteFixingLast_last (σ : Equiv.Perm (Fin n)) :
    permuteFixingLast σ (Fin.last n) = Fin.last n := by simp [permuteFixingLast]

@[simp] theorem permuteFixingLast_castSucc (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permuteFixingLast σ i.castSucc = (σ i).castSucc := by
  simp [permuteFixingLast, finSuccEquiv'_below (Fin.castSucc_lt_last i)]

/-- Partial symmetrization preserves the last coordinate for the divergence integrand. -/
def partialSymmetrizeFin (f : KernelL2 (Fin (n+1)) (spectralMeasure H)) :
    KernelL2 (Fin (n+1)) (spectralMeasure H) :=
  (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), permuteKernel (spectralMeasure H) (permuteFixingLast σ) f

/-- Contraction estimate for the partial average with the physical coordinate convention. -/
theorem partialSymmetrizeFin_norm_le (f : KernelL2 (Fin (n+1)) (spectralMeasure H)) :
    ‖partialSymmetrizeFin f‖ ≤ ‖f‖ := by
  classical
  have hc : (0 : ℝ) < n.factorial := by positivity
  rw [partialSymmetrizeFin, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hc).le]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
          ‖permuteKernel (spectralMeasure H) (permuteFixingLast σ) f‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr hc).le
    _ = _ := by simp [permuteKernel_norm, Fintype.card_perm, nsmul_eq_mul, hc.ne']

theorem partialSymmetrizeFin_mem_spectralTensorPower {f : KernelL2 (Fin (n+1)) (spectralMeasure H)}
    (hf : f ∈ spectralTensorPower H (n+1)) :
    partialSymmetrizeFin f ∈ spectralTensorPower H (n+1) := by
  apply (spectralTensorPower H (n+1)).smul_mem
  apply (spectralTensorPower H (n+1)).sum_mem
  exact fun σ _ => permuteKernel_mem_spectralTensorPower (permuteFixingLast σ) hf

/-- The first n entries are permuted and the original last entry is retained. -/
theorem partialSymmetrizeFin_ae {f : KernelL2 (Fin (n+1)) (spectralMeasure H)}
    {F : (Fin (n+1) → ℝ) → ℂ} (hf : ⇑f =ᵐ[Kμ H (n+1)] F) :
    ⇑(partialSymmetrizeFin f) =ᵐ[Kμ H (n+1)] fun ξ =>
      (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
        F (Fin.snoc (fun i => ξ ((σ.symm i).castSucc)) (ξ (Fin.last n))) := by
  classical
  let P := fun σ : Equiv.Perm (Fin n) => permuteKernel (spectralMeasure H) (permuteFixingLast σ) f
  have hp (σ : Equiv.Perm (Fin n)) : ⇑(P σ) =ᵐ[Kμ H (n+1)] fun ξ =>
      F (Fin.snoc (fun i => ξ ((σ.symm i).castSucc)) (ξ (Fin.last n))) := by
    refine (permuteKernel_ae_of_rep (permuteFixingLast σ) hf).trans ?_
    filter_upwards with ξ
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rw [show (permuteFixingLast σ).symm (Fin.last n) = Fin.last n from
        (permuteFixingLast σ).symm_apply_eq.mpr (permuteFixingLast_last σ).symm]
    · simp only [Fin.snoc_castSucc]
      rw [show (permuteFixingLast σ).symm j.castSucc = (σ.symm j).castSucc from
        (permuteFixingLast σ).symm_apply_eq.mpr (by simp)]
  change ⇑((n.factorial : ℝ)⁻¹ • ∑ σ, P σ) =ᵐ[Kμ H (n+1)] _
  filter_upwards [Lp.coeFn_smul (n.factorial : ℝ)⁻¹ (∑ σ, P σ),
    Lp.coeFn_fun_finsetSum Finset.univ P, ae_all_iff.mpr hp] with ξ hc hs hσ
  simpa only [Pi.smul_apply, hs, hσ] using hc

end WXZ
