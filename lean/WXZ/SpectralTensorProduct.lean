import WXZ.WaveSpectralTests
import WXZ.CandidateSecondTensor

/-! Product spectral tests and the real form of the complex spectral inner product. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace WXZ
variable {H : ℝ}

private theorem spectral_induction (hH : H < 1/2) (Q : Lp ℂ 2 (spectralMeasure H) → Prop)
    (hclosed : IsClosed {f | Q f}) (h0 : Q 0)
    (ha : ∀ f g, Q f → Q g → Q (f+g)) (hs : ∀ c : ℝ, ∀ f, Q f → Q (c • f))
    (ht : ∀ φ : SchwartzMap ℝ ℝ, Q (testVector hH φ).val) (f : spectralSpace H) : Q f.val := by
  have hf := (le_of_eq (spectralSpace_eq_schwartz_test_closure hH)) f.property
  apply closure_minimal (t := {f | Q f}) (s := (Submodule.span ℝ (Set.range (fun φ : SchwartzMap ℝ ℝ => (testVector hH φ).val)) : Set _)) _ hclosed hf
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g h => obtain ⟨φ,rfl⟩ := h; exact ht φ
  | zero => exact h0
  | add f g _ _ hf hg => exact ha f g hf hg
  | smul c f _ hf => exact hs c f hf

private theorem test_complex_inner_real (hH : H < 1/2) (φ ψ : SchwartzMap ℝ ℝ) :
    (inner ℂ (testVector hH φ).val (testVector hH ψ).val).im = 0 := by
  rw [L2.inner_def]
  let A := fun a => angularSchwartz ψ a * starRingEnd ℂ (angularSchwartz φ a)
  have he : (fun a => inner ℂ ((testVector hH φ).val a) ((testVector hH ψ).val a)) =ᵐ[spectralMeasure H] A := by
    filter_upwards [testVector_ae hH φ, testVector_ae hH ψ] with a hf hg
    rw [hf, hg, ← angularSchwartz_apply, ← angularSchwartz_apply, RCLike.inner_apply]
  rw [integral_congr_ae he]
  have hh (a : ℝ) : A (-a) = starRingEnd ℂ (A a) := by simp [A, angularSchwartz_neg]
  have h := hermitian_superposition_real hH hh 0
  simpa [angularPhase] using (congrArg Complex.im h).symm

theorem spectral_complex_inner (hH : H < 1/2) (f g : spectralSpace H) :
    inner ℂ f.val g.val = (inner ℝ f g : ℂ) := by
  have hz (φ : SchwartzMap ℝ ℝ) : (inner ℂ (testVector hH φ).val g.val).im = 0 := by
    apply spectral_induction hH (fun v => (inner ℂ (testVector hH φ).val v).im = 0)
      (isClosed_eq (by fun_prop) continuous_const) (by simp) _ _ (test_complex_inner_real hH φ) g
    · intro u v hu hv; simp [inner_add_right, hu, hv]
    · intro c u hu
      have e : (c : ℂ) • u = c • u := Lp.ext (by
        filter_upwards [Lp.coeFn_smul (c : ℂ) u, Lp.coeFn_smul c u] with x hc hr
        rw [hc, hr]; exact Complex.coe_smul _ _)
      rw [← e, inner_smul_right]; simp [hu]
  have him : (inner ℂ f.val g.val).im = 0 := by
    apply spectral_induction hH (fun v => (inner ℂ v g.val).im = 0)
      (isClosed_eq (by fun_prop) continuous_const) (by simp) _ _ hz f
    · intro u v hu hv; simp [inner_add_left, hu, hv]
    · intro c u hu
      have e : (c : ℂ) • u = c • u := Lp.ext (by
        filter_upwards [Lp.coeFn_smul (c : ℂ) u, Lp.coeFn_smul c u] with x hc hr
        rw [hc, hr]; exact Complex.coe_smul _ _)
      rw [← e, inner_smul_left]; simp [hu]
  apply Complex.ext
  · change (inner ℂ f.val g.val).re = (↑(inner ℝ f.val g.val) : ℂ).re
    rw [Complex.ofReal_re, L2.inner_def, L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) f.val g.val)).symm
  · simpa using him

section
variable {μ : Measure ℝ}


private theorem outer_memLp (f g : Lp ℂ 2 μ) :
    MemLp (fun p : ℝ × ℝ => f p.1 * g p.2) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm _).mpr
  · simpa only [norm_mul, mul_pow] using ((Lp.memLp f).norm.integrable_sq.mul_prod
      (Lp.memLp g).norm.integrable_sq)
  · exact (Lp.stronglyMeasurable f).comp_measurable measurable_fst |>.mul
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd) |>.aestronglyMeasurable

/-- The elementary tensor on the product spectral measure. -/
def spectralOuter (f g : Lp ℂ 2 μ) : Lp ℂ 2 (μ.prod μ) := (outer_memLp f g).toLp _

theorem spectralOuter_ae (f g : Lp ℂ 2 μ) :
    ⇑(spectralOuter f g) =ᵐ[μ.prod μ] fun p => f p.1 * g p.2 := (outer_memLp f g).coeFn_toLp

private theorem outer_inner [SigmaFinite μ] (f g h k : Lp ℂ 2 μ) :
    inner ℂ (spectralOuter f g) (spectralOuter h k) = inner ℂ f h * inner ℂ g k := by
  simp only [L2.inner_def]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [spectralOuter_ae f g, spectralOuter_ae h k] with p ha hb
  simp only [ha, hb, RCLike.inner_apply, map_mul]
  ring

end

private theorem real_inner_eq_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : inner ℝ f g = (inner ℂ f g).re := by
  rw [L2.inner_def, L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) f g)

/-- Average the two frequency orderings, with the same convention as the manuscript. -/
def symmetricSpectralPair (f g : spectralSpace H) :
    Lp ℂ 2 ((spectralMeasure H).prod (spectralMeasure H)) :=
  (1/2 : ℝ) • (spectralOuter f.val g.val + spectralOuter g.val f.val)

private theorem symmetricSpectralPair_gram (hH : H < 1/2) (f g h k : spectralSpace H) :
    2 * inner ℝ (symmetricSpectralPair f g) (symmetricSpectralPair h k) =
      inner ℝ f h * inner ℝ g k + inner ℝ f k * inner ℝ g h := by
  have gram (a b c d : spectralSpace H) :
      inner ℝ (spectralOuter a.val b.val) (spectralOuter c.val d.val) =
      inner ℝ a c * inner ℝ b d := by
    rw [real_inner_eq_re, outer_inner, spectral_complex_inner hH, spectral_complex_inner hH]
    simp
  simp only [symmetricSpectralPair, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, gram]
  ring

private theorem inner_of_norm_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F)
    (h : ∀ x, ‖A x‖ = ‖x‖) (x y : E) : inner ℝ (A x) (A y) = inner ℝ x y :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) A).mp h x y

private theorem exists_pair_representative {K L : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (R : K → K → L)
    (hR : ∀ h k a b, 2 * inner ℝ (R h k) (R a b) =
      inner ℝ h a * inner ℝ k b + inner ℝ h b * inner ℝ k a) (f : SymmetricHilbertSquare K) :
    ∃ F : L, ‖F‖ = ‖f‖ ∧ ∀ h k, inner ℝ F (R h k) =
      inner ℝ f (symmetricHilbertPair K h k) := by
  obtain ⟨A, hp, hn⟩ := exists_symmetric_realization (K := K) (L := L) R hR
  refine ⟨A f, hn f, fun h k => ?_⟩
  rw [← hp h k]
  exact inner_of_norm_map (E := SymmetricHilbertSquare K) (F := L) A hn f _

/-- A single product-space representative controls all the Schwartz contractions. -/
theorem IsSkorokhodSolutionOn.exists_second_spectral_rep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
    {T : ENNReal} {u : SquareIntegrableField P}
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H < 1/2) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    ∃ F : Lp ℂ 2 ((spectralMeasure H).prod (spectralMeasure H)),
      2 * ‖F‖^2 ≤ ‖u.value t 0 - unitField P‖^2 ∧
      ∀ φ ψ : SchwartzMap ℝ ℝ,
        inner ℝ F (symmetricSpectralPair (testVector hH ψ) (testVector hH φ)) =
          ∫ p : ℝ × ℝ, (angularSchwartz φ p.1 * angularSchwartz ψ p.2).re *
            SecondChaos.symmetricCoefficient t p.1 p.2 ∂(spectralMeasure H).prod (spectralMeasure H) := by
  let Z := u.value t 0 - unitField P
  obtain ⟨F, hn, hi⟩ := exists_pair_representative (K := spectralSpace H)
    (L := Lp ℂ 2 ((spectralMeasure H).prod (spectralMeasure H)))
    symmetricSpectralPair (symmetricSpectralPair_gram hH) (secondTensorOf W Z)
  refine ⟨F, hn.symm ▸ secondTensorOf_energy W Z, fun φ ψ => ?_⟩
  exact (hi (testVector hH ψ) (testVector hH φ)).trans (hu.secondTensorOf_schwartz hH ht hT φ ψ)

end WXZ
