import WXZ.PhysicalVectorChaos

/-! Wick tests of the vector chaos candidate and contraction of its first
spectral coordinates, with the output frequency left free. -/
noncomputable section
open MeasureTheory
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {H : ℝ} {n : ℕ}

private abbrev kernelMeasure (H : ℝ) (n : ℕ) := Measure.pi fun _ : Fin n => spectralMeasure H

private theorem snoc_meas (n : ℕ) : Measurable
    (fun p : ℝ × (Fin n → ℝ) => (Fin.snoc p.2 p.1 : Fin (n+1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × (Fin n → ℝ) → (Fin n → ℝ)))

private theorem snoc_integrable {E : Type*} [NormedAddCommGroup E] {F : (Fin (n+1) → ℝ) → E}
    (hF : Integrable F (kernelMeasure H (n+1))) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => F (Fin.snoc p.2 p.1)) ((spectralMeasure H).prod (kernelMeasure H n)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spectralMeasure H) (Fin.last n)).symm.integrable_comp_of_integrable hF
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last'] using h

private theorem integral_snoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Fin (n+1) → ℝ) → E) :
    ∫ ξ, F ξ ∂kernelMeasure H (n+1) =
    ∫ p : ℝ × (Fin n → ℝ), F (Fin.snoc p.2 p.1) ∂(spectralMeasure H).prod (kernelMeasure H n) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spectralMeasure H) (Fin.last n)).symm.integral_comp' F
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last'] using h.symm

/-- Contract the input frequencies in the usual complex Hilbert-space convention. -/
def inputContraction (D : KernelL2 (Fin n) (spectralMeasure H))
    (F : KernelL2 (Fin (n+1)) (spectralMeasure H)) (η : ℝ) : ℂ :=
  ∫ q, starRingEnd ℂ (D q) * F (Fin.snoc q η) ∂kernelMeasure H n

private theorem inputContraction_memLp (D : KernelL2 (Fin n) (spectralMeasure H))
    (F : KernelL2 (Fin (n+1)) (spectralMeasure H)) :
    MemLp (inputContraction D F) 2 (spectralMeasure H) := by
  let K := fun p : ℝ × (Fin n → ℝ) => F (Fin.snoc p.2 p.1)
  have hK : Measurable K := (Lp.stronglyMeasurable F).measurable.comp (snoc_meas n)
  have hi : Integrable (fun p => ‖K p‖^2) ((spectralMeasure H).prod (kernelMeasure H n)) :=
    snoc_integrable (Lp.memLp F).norm.integrable_sq
  have hm : StronglyMeasurable (inputContraction D F) := by
    have hm' : StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => starRingEnd ℂ (D p.2) * K p) :=
      (Complex.continuous_conj.comp_stronglyMeasurable
        ((Lp.stronglyMeasurable D).comp_measurable measurable_snd)).mul hK.stronglyMeasurable
    exact hm'.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (hi.integral_prod_left.const_mul (‖D‖^2)).mono' (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards [hi.prod_right_ae] with η hη
  have hv : MemLp (fun q => K (η,q)) 2 (kernelMeasure H n) :=
    (memLp_two_iff_integrable_sq_norm (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hη
  let v := hv.toLp _
  have he : inputContraction D F η = inner ℂ D v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with q hq
    change v q = _ at hq
    simp [hq, RCLike.inner_apply, K, mul_comm]
  have hn : ‖v‖^2 = ∫ q, ‖K (η,q)‖^2 ∂kernelMeasure H n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae (hv.coeFn_toLp.mono fun q hq => congrArg (fun z : ℂ => ‖z‖^2) hq)
  change ‖‖inputContraction D F η‖^2‖ ≤ ‖D‖^2 * _
  rw [Real.norm_of_nonneg (sq_nonneg _), he, ← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private def contractionLp (D : KernelL2 (Fin n) (spectralMeasure H))
    (F : KernelL2 (Fin (n+1)) (spectralMeasure H)) : Lp ℂ 2 (spectralMeasure H) :=
  (inputContraction_memLp D F).toLp _

private theorem generator_snoc_ae (h u : spectralSpace H) (n : ℕ) :
    ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(spectralMeasure H).prod (kernelMeasure H n),
      (partialSpectralGenerator n (h,u)).val (Fin.snoc p.2 p.1) =
        (spectralDiagonalTensor n h).val p.2 * u.val p.1 := by
  let e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spectralMeasure H) (Fin.last n)).symm
  have hg := e.quasiMeasurePreserving.ae_eq_comp
    (spectralPureTensor_ae (Fin.snoc (fun _ : Fin n => h) u))
  have hd := (Measure.quasiMeasurePreserving_snd (μ := spectralMeasure H) (ν := kernelMeasure H n)).ae_eq_comp
    (spectralPureTensor_ae (fun _ : Fin n => h))
  filter_upwards [hg, hd] with p hp hq
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_last', Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc] at hp
  change spectralPureTensor (fun _ : Fin n => h) p.2 = _ at hq
  change spectralPureTensor (Fin.snoc (fun _ : Fin n => h) u) _ = spectralPureTensor _ p.2 * _
  rw [hq]
  exact hp

private theorem contractionLp_inner (h u : spectralSpace H) (F : partialSpectralPower H n) :
    inner ℂ u.val (contractionLp (spectralDiagonalTensor n h).val F.val) =
      inner ℂ (partialSpectralGenerator n (h,u)).val F.val := by
  let D := (spectralDiagonalTensor n h).val
  let G := (partialSpectralGenerator n (h,u)).val
  let I := fun q => inner ℂ (G q) (F.val q)
  have hi := snoc_integrable (L2.integrable_inner (𝕜 := ℂ) G F.val)
  change _ = ∫ q, I q ∂kernelMeasure H (n+1)
  rw [integral_snoc, integral_prod _ hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(inputContraction_memLp D F.val).coeFn_toLp,
    Measure.ae_ae_of_ae_prod (generator_snoc_ae h u n)] with η hc hη
  change (contractionLp D F.val) η = _ at hc
  change inner ℂ (u.val η) ((contractionLp D F.val) η) = _
  rw [hc, RCLike.inner_apply, inputContraction, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hη] with q hq
  change G (Fin.snoc q η) = D q * u.val η at hq
  simp only [hq, RCLike.inner_apply, map_mul]
  ring

private theorem partialGenerator_complex_inner (hH : H < cap) (h u : spectralSpace H) (F : partialSpectralPower H n) :
    inner ℂ (partialSpectralGenerator n (h,u)).val F.val =
      (inner ℝ (partialSpectralGenerator n (h,u)) F : ℂ) := by
  let G := partialSpectralGenerator n (h,u)
  let A := (((innerSL ℂ G.val).restrictScalars ℝ).comp (partialSpectralPower H n).subtypeL)
  let B := Complex.ofRealCLM.comp (innerSL ℝ G)
  let S := A.toLinearMap.eqLocus B.toLinearMap
  have hc : IsClosed (S : Set (partialSpectralPower H n)) := isClosed_eq A.continuous B.continuous
  have hd : (Submodule.span ℝ (Set.range (partialSpectralGenerator (H := H) n))).topologicalClosure ≤ S := by
    apply Submodule.topologicalClosure_minimal _ _ hc
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,w⟩,rfl⟩
    change inner ℂ (spectralPureTensor (Fin.snoc (fun _ : Fin n => h) u))
        (spectralPureTensor (Fin.snoc (fun _ : Fin n => k) w)) =
      (inner ℝ (partialSpectralGenerator n (h,u)) (partialSpectralGenerator n (k,w)) : ℂ)
    rw [spectralPureTensor_complex_inner, Fin.prod_univ_castSucc, partialSpectralGenerator_inner hH]
    simp [spectral_complex_inner hH]
  rw [partialSpectralGenerator_dense] at hd
  exact hd (Submodule.mem_top : F ∈ ⊤)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P) (hlo : -(1/4:ℝ) < H) (hhi : H < cap)

theorem physicalVectorChaosCandidate_wick_pair (n : ℕ) (t : ℝ≥0) (x : ℝ) (h u : spectralSpace H) :
    inner ℝ (vectorWickPower W n (h,u)) (physicalVectorChaosCandidate W hlo hhi t x) =
      (n.factorial : ℝ) * inner ℝ (partialSpectralGenerator n (h,u))
        (physicalPartialCoefficient hlo hhi t.2 n x) := by
  rw [← vectorSpectralIntegral_generator W hhi]
  exact vectorSpectral_expansion_pairing W hhi (physicalVectorChaosTerm_hasSum W hlo hhi t x) _ _

/-- The deterministic noise-space moment of the physical convolution candidate. -/
def physicalVectorWickMoment (n : ℕ) (t : ℝ≥0) (x : ℝ) (h : spectralSpace H) : spectralSpace H :=
  ∫ ω, wickPowerLp W h n ω • (physicalVectorChaosCandidate W hlo hhi t x).val ω ∂P

theorem physicalVectorWickMoment_pair (n : ℕ) (t : ℝ≥0) (x : ℝ) (h u : spectralSpace H) :
    inner ℝ u (physicalVectorWickMoment W hlo hhi n t x h) =
      (n.factorial : ℝ) * inner ℝ (partialSpectralGenerator n (h,u))
        (physicalPartialCoefficient hlo hhi t.2 n x) := by
  let V := physicalVectorChaosCandidate W hlo hhi t x
  have hi : Integrable (fun ω => wickPowerLp W h n ω • V.val ω) P := memLp_one_iff_integrable.mp ((Lp.memLp (wickPowerLp W h n)).smul (Lp.memLp V.val))
  rw [← physicalVectorChaosCandidate_wick_pair W hlo hhi]
  change inner ℝ u (∫ ω, wickPowerLp W h n ω • V.val ω ∂P) = inner ℝ (vectorWickPower W n (h,u)).val V.val
  rw [← integral_inner (𝕜 := ℝ) hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorWickPower_ae W n h u, wickPowerLp_ae W h n] with ω hv hw
  rw [hv, hw]
  exact (real_inner_smul_right u (V.val ω) (wickPower W h n ω)).trans
    (real_inner_smul_left u (V.val ω) (wickPower W h n ω)).symm

/-- The Bochner Wick moment at output frequency η is the n! multiple of the
partial tensor contracted against the conjugate of the diagonal input. -/
theorem physicalVectorWickMoment_ae (n : ℕ) (t : ℝ≥0) (x : ℝ) (h : spectralSpace H) :
    ⇑(physicalVectorWickMoment W hlo hhi n t x h).val =ᵐ[spectralMeasure H] fun η =>
      (n.factorial : ℂ) * ∫ q, starRingEnd ℂ ((spectralDiagonalTensor n h).val q) *
        (physicalPartialCoefficient hlo hhi t.2 n x).val (Fin.snoc q η) ∂kernelMeasure H n := by
  let Y := (physicalVectorWickMoment W hlo hhi n t x h)
  let D := (spectralDiagonalTensor n h).val
  let F := physicalPartialCoefficient hlo hhi t.2 n x
  let Z := (n.factorial : ℂ) • contractionLp D F.val
  have hw (u : spectralSpace H) : inner ℂ u.val Y.val = inner ℂ u.val Z := by
    rw [spectral_complex_inner hhi, physicalVectorWickMoment_pair W hlo hhi, Complex.ofReal_mul]
    change _ = inner ℂ u.val ((n.factorial : ℂ) • contractionLp (spectralDiagonalTensor n h).val F.val)
    rw [inner_smul_right, contractionLp_inner, partialGenerator_complex_inner hhi]
    simp [F]
  have he (w : Lp ℂ 2 (spectralMeasure H)) : inner ℂ w Y.val = inner ℂ w Z := by
    let := spectralMeasure_temperate_lt_one (hhi.trans_le Fact.out)
    let := spectralMeasure_finiteOnCompacts_lt_one (hhi.trans_le Fact.out)
    obtain ⟨a,b,rfl⟩ := spectralSpace_complexification w
    simp only [inner_add_left, inner_smul_left, hw]
  have hzero : inner ℂ (Y.val-Z) (Y.val-Z) = 0 := by rw [inner_sub_right, he, sub_self]
  have heq : Y.val = Z := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  change ⇑Y.val =ᵐ[_] _
  rw [heq]
  filter_upwards [Lp.coeFn_smul (n.factorial : ℂ) (contractionLp D F.val),
    (inputContraction_memLp D F.val).coeFn_toLp] with η hs hc
  change (contractionLp D F.val) η = _ at hc
  change Z η = (n.factorial : ℂ) * (contractionLp D F.val) η at hs
  exact hs.trans (congrArg ((n.factorial : ℂ) * ·) hc)

end WXZ
