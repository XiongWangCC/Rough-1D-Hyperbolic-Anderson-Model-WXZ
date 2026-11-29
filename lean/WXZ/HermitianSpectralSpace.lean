import WXZ.SpectralSymmetries

/-! The real noise space in angular frequencies is precisely the Hermitian
part of complex weighted L². Conjugating after frequency reversal gives its
real-linear projection and the associated complexification. -/

noncomputable section
open MeasureTheory
namespace WXZ

/-- Conjugation after reflection in the frequency variable. -/
def spectralConjugateReflection (H : ℝ) :
    Lp ℂ 2 (spectralMeasure H) →L[ℝ] Lp ℂ 2 (spectralMeasure H) :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (spectralMeasure H)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => -x) (spectral_neg_preserving H)).toContinuousLinearMap

theorem spectralConjugateReflection_ae {H : ℝ} (f : Lp ℂ 2 (spectralMeasure H)) :
    ⇑(spectralConjugateReflection H f) =ᵐ[spectralMeasure H]
      fun x => starRingEnd ℂ (f (-x)) := by
  let hf := spectral_neg_preserving H
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (Lp.compMeasurePreserving _ hf f),
    Lp.coeFn_compMeasurePreserving f hf] with x hx he
  exact hx.trans (congrArg (starRingEnd ℂ) he)

private def hermitianPart (H : ℝ) :
    Lp ℂ 2 (spectralMeasure H) →L[ℝ] Lp ℂ 2 (spectralMeasure H) :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + spectralConjugateReflection H)

private theorem hermitianPart_ae {H : ℝ} (f : Lp ℂ 2 (spectralMeasure H)) :
    ⇑(hermitianPart H f) =ᵐ[spectralMeasure H] fun x => (f x + starRingEnd ℂ (f (-x)))/2 := by
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (f + spectralConjugateReflection H f),
    Lp.coeFn_add f (spectralConjugateReflection H f), spectralConjugateReflection_ae f]
    with x h₁ h₂ h₃
  change ((1/2 : ℝ) • (f + spectralConjugateReflection H f) : Lp ℂ 2 (spectralMeasure H)) x = _
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, Complex.real_smul]
  push_cast
  ring

private theorem testVector_angular_ae {H : ℝ} (hH : H < 1/2) (φ : SchwartzMap ℝ ℝ) :
    ⇑(testVector hH φ).val =ᵐ[spectralMeasure H] angularSchwartz φ := by
  filter_upwards [testVector_ae hH φ] with x hx using hx.trans (angularSchwartz_apply φ x).symm

private theorem hermitianPart_mem_of_temperate {H : ℝ} [(spectralMeasure H).HasTemperateGrowth]
    [IsFiniteMeasureOnCompacts (spectralMeasure H)] (f : Lp ℂ 2 (spectralMeasure H)) :
    hermitianPart H f ∈ spectralSpace H := by
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := spectralMeasure H)
    (by norm_num : (2 : ENNReal) ≠ ⊤)).induction_on
    (p := fun a => hermitianPart H a ∈ spectralSpace H) f ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage (hermitianPart H).continuous
  intro g
  let g' := (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ) g).postcompCLM
    Complex.conjCLE.toContinuousLinearMap
  let k : SchwartzMap ℝ ℂ := (1/2 : ℝ) • (g + g')
  have hk (x : ℝ) : k x = (g x + starRingEnd ℂ (g (-x)))/2 := by
    change (1/2 : ℝ) • (g x + starRingEnd ℂ (g (-x))) = _
    rw [Complex.real_smul]; push_cast; ring
  have hks (x : ℝ) : k (-x) = starRingEnd ℂ (k x) := by
    simp [hk, add_comm, map_ofNat]
  obtain ⟨φ, hφ⟩ := exists_angularSchwartz_of_hermitian k hks
  apply Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  refine ⟨φ, ?_⟩
  have hg := g.coeFn_toLp 2 (spectralMeasure H)
  filter_upwards [hermitianPart_ae (g.toLp 2 (spectralMeasure H)), hg,
    hg.comp_tendsto (spectral_neg_preserving H).quasiMeasurePreserving.tendsto_ae] with x hx h₁ h₂
  change hermitianPart H (g.toLp 2 (spectralMeasure H)) x = _
  rw [hx,h₁,show (g.toLp 2 (spectralMeasure H)) (-x) = g (-x) from h₂,
    ← angularSchwartz_apply, hφ, hk]

private theorem hermitianPart_mem {H : ℝ} (hH : H < 1/2) (f : Lp ℂ 2 (spectralMeasure H)) :
    hermitianPart H f ∈ spectralSpace H := by
  let := spectralMeasure_temperate hH
  let := spectralMeasure_locallyFinite hH
  exact hermitianPart_mem_of_temperate f

theorem mem_spectralSpace_of_hermitian {H : ℝ} [(spectralMeasure H).HasTemperateGrowth]
    [IsFiniteMeasureOnCompacts (spectralMeasure H)] (f : Lp ℂ 2 (spectralMeasure H))
    (hf : ∀ᵐ x ∂spectralMeasure H, f (-x) = starRingEnd ℂ (f x)) : f ∈ spectralSpace H := by
  have he : hermitianPart H f = f := by
    apply Lp.ext
    filter_upwards [hermitianPart_ae f, hf] with x hx h
    simpa [h, add_div] using hx
  exact he ▸ hermitianPart_mem_of_temperate f

/-- Membership in the completed real test space is equivalent to the
almost-everywhere Hermitian symmetry of the L² representative. -/
theorem mem_spectralSpace_iff_hermitian {H : ℝ} (hH : H < 1/2) (f : Lp ℂ 2 (spectralMeasure H)) :
    f ∈ spectralSpace H ↔ ∀ᵐ x ∂spectralMeasure H, f (-x) = starRingEnd ℂ (f x) := by
  constructor
  · intro hf
    let K := (spectralConjugateReflection H).toLinearMap.eqLocus (LinearMap.id : _ →ₗ[ℝ] _)
    have hclosed : IsClosed (K : Set (Lp ℂ 2 (spectralMeasure H))) :=
      isClosed_eq (spectralConjugateReflection H).continuous continuous_id
    have hle : spectralSpace H ≤ K := by
      rw [spectralSpace_eq_schwartz_test_closure hH]
      apply Submodule.topologicalClosure_minimal _ _ hclosed
      apply Submodule.span_le.mpr
      rintro _ ⟨φ, rfl⟩
      apply Lp.ext
      have hφ := testVector_angular_ae hH φ
      filter_upwards [spectralConjugateReflection_ae (testVector hH φ).val, hφ,
        hφ.comp_tendsto (spectral_neg_preserving H).quasiMeasurePreserving.tendsto_ae]
        with x hx h₁ h₂
      exact hx.trans ((congrArg (starRingEnd ℂ) h₂).trans (by simpa [angularSchwartz_neg] using h₁.symm))
    have he : spectralConjugateReflection H f = f := hle hf
    filter_upwards [spectralConjugateReflection_ae f] with x hx
    rw [he] at hx
    simpa using (congrArg (starRingEnd ℂ) hx).symm
  · let := spectralMeasure_temperate hH
    let := spectralMeasure_locallyFinite hH
    exact mem_spectralSpace_of_hermitian f

/-- Every complex weighted L² function splits into two real noise directions. -/
theorem exists_spectralSpace_decomposition {H : ℝ} (hH : H < 1/2) (f : Lp ℂ 2 (spectralMeasure H)) :
    ∃ u v : spectralSpace H, f = u.val + Complex.I • v.val := by
  let g := (-Complex.I) • f
  refine ⟨⟨_, hermitianPart_mem hH f⟩, ⟨_, hermitianPart_mem hH g⟩, ?_⟩
  apply Lp.ext
  have hg := Lp.coeFn_smul (-Complex.I) f
  filter_upwards [Lp.coeFn_add (hermitianPart H f) (Complex.I • hermitianPart H g),
    Lp.coeFn_smul Complex.I (hermitianPart H g), hermitianPart_ae f, hermitianPart_ae g,
    hg, hg.comp_tendsto (spectral_neg_preserving H).quasiMeasurePreserving.tendsto_ae]
    with x ha hs hu hv h₁ h₂
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hu, hv,
    show g x = -Complex.I * f x from h₁, show g (-x) = -Complex.I * f (-x) from h₂]
  simp only [smul_eq_mul, map_mul, map_neg, Complex.conj_I, neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

end WXZ
