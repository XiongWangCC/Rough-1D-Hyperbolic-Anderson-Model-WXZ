import WXZ.SpectralSymmetries
import WXZ.SecondEnergyObstruction

/-! Identification of the finite-energy coefficient from localized frequency tests. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace WXZ

private def liftTest (s : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℂ :=
  (((a x + a (-x))/2 : ℝ) : ℂ) + ((s * (a x - a (-x))/2 : ℝ) : ℂ) * Complex.I

private theorem lift_smooth (s : ℝ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (liftTest s a) := by
  have h₁ : ContDiff ℝ ∞ (fun x => (a x + a (-x)) / 2) := by
    simp only [div_eq_mul_inv]
    exact (ha.add (ha.comp contDiff_neg)).mul contDiff_const
  have h₂ : ContDiff ℝ ∞ (fun x => s * (a x - a (-x)) / 2) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul (ha.sub (ha.comp contDiff_neg))).mul contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp h₁).add ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)

private theorem lift_compact (s : ℝ) {a : ℝ → ℝ} (ha : HasCompactSupport a) :
    HasCompactSupport (liftTest s a) := by
  have hc : HasCompactSupport (fun x => a (-x)) := ha.comp_homeomorph (Homeomorph.neg ℝ)
  apply HasCompactSupport.of_support_subset_isCompact (ha.union hc)
  intro x hx
  by_contra! h
  have h1 : a x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => h (Or.inl hx))
  have h2 : a (-x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => a (-x)) (fun hx => h (Or.inr hx))
  exact hx (by simp [liftTest, h1, h2])

private theorem lift_hermitian (s : ℝ) (a : ℝ → ℝ) (x : ℝ) :
    liftTest s a (-x) = starRingEnd ℂ (liftTest s a x) := by
  apply Complex.ext
  · rw [Complex.conj_re]
    simp only [liftTest, neg_neg, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring
  · rw [Complex.conj_im]
    simp only [liftTest, neg_neg, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]
    ring

private def mixed (s : ℝ) (a b : ℝ → ℝ) (p : ℝ × ℝ) :=
  liftTest s a p.1 * liftTest (-s) b p.2

private def mixedPair (s : ℝ) (a b : ℝ → ℝ) (p : ℝ × ℝ) :=
  (1/2 : ℝ) • (mixed s a b p + mixed s a b p.swap)

private theorem mixed_integrable {H : ℝ} (hH : H < 1/2)
    (F : Lp ℂ 2 ((spectralMeasure H).prod (spectralMeasure H))) (s : ℝ)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b) :
    Integrable (fun p => inner ℝ (F p) (mixedPair s a b p)) ((spectralMeasure H).prod (spectralMeasure H)) := by
  let := spectralMeasure_locallyFinite hH
  have hc : Continuous (mixed s a b) :=
    ((lift_smooth s ha).continuous.comp continuous_fst).mul ((lift_smooth (-s) hb).continuous.comp continuous_snd)
  have hk : HasCompactSupport (mixed s a b) := compactSupport_product_test (lift_compact s ca) (lift_compact (-s) cb)
  have hkc : HasCompactSupport (fun p : ℝ × ℝ => mixed s a b p.swap) := hk.comp_homeomorph (Homeomorph.prodComm _ _)
  have hm : MemLp (mixedPair s a b) 2 ((spectralMeasure H).prod (spectralMeasure H)) := by
    unfold mixedPair
    apply Continuous.memLp_of_hasCompactSupport
    · exact (hc.add (hc.comp continuous_swap)).const_smul (1/2 : ℝ)
    · exact (hk.add hkc).comp_left (g := fun z : ℂ => (1/2 : ℝ) • z) (smul_zero _)
  exact (L2.integrable_inner (𝕜 := ℝ) F (hm.toLp _)).congr (by
    filter_upwards [hm.coeFn_toLp] with p hp using congrArg (inner ℝ (F p)) hp)

private theorem mixed_real (a b : ℝ → ℝ) (p : ℝ × ℝ) (s : ℝ) (hs : s^2 = 1) :
    (mixed s a b p).re = (a p.1 * b p.2 + a (-p.1) * b (-p.2))/2 := by
  simp [mixed, liftTest, Complex.mul_re, Complex.mul_im]
  linear_combination (norm := ring) (a p.1 - a (-p.1)) * (b p.2 - b (-p.2)) / 4 * hs

private theorem mixed_pair_sum (z : ℂ) (a b : ℝ → ℝ) (p : ℝ × ℝ) :
    inner ℝ z (mixedPair 1 a b p) + inner ℝ z (mixedPair (-1) a b p) =
      2 * (z.re * symEvenTest (fun p => a p.1 * b p.2) p) := by
  change ((mixedPair 1 a b p * starRingEnd ℂ z).re + (mixedPair (-1) a b p * starRingEnd ℂ z).re) = _
  simp [mixedPair, mixed, liftTest, symEvenTest, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

private theorem kernel_neg (t : ℝ) (p : ℝ × ℝ) :
    SecondChaos.symmetricCoefficient t (-p.1) (-p.2) = SecondChaos.symmetricCoefficient t p.1 p.2 := by
  simp only [SecondChaos.symmetricCoefficient, SecondChaos.orderedKernel, ← neg_add, mul_neg, Real.sinc_neg]


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} {W : SpatialGaussianField H P} {δ : GaussianDivergence W}
  {T : ENNReal} {u : SquareIntegrableField P}

theorem IsSkorokhodSolutionOn.exists_second_kernel
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H < 1/2) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    let μ := (spectralMeasure H).prod (spectralMeasure H)
    ∃ E : Lp ℝ 2 μ, 2 * ‖E‖^2 ≤ ‖u.value t 0 - unitField P‖^2 ∧
      ⇑E =ᵐ[μ] fun p => SecondChaos.symmetricCoefficient t p.1 p.2 := by
  intro μ
  let := spectralMeasure_locallyFinite hH
  let S := fun p : ℝ × ℝ => SecondChaos.symmetricCoefficient t p.1 p.2
  have hS : Continuous S := SecondChaos.continuous_symmetricCoefficient t
  obtain ⟨F, hn, tests⟩ := hu.exists_second_spectral_local_tests hH ht hT
  obtain ⟨E, hE, proj⟩ := exists_real_spectral_projection F
  refine ⟨E, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hE 2) (by norm_num)).trans hn, ?_⟩
  have li : LocallyIntegrable (fun p => E p - S p) μ :=
    ((Lp.memLp E).locallyIntegrable (by norm_num)).sub hS.locallyIntegrable
  have hz := ae_zero_of_local_product_tests li
  suffices h : (fun p => E p - S p) =ᵐ[μ] 0 from h.mono (fun p hp => sub_eq_zero.mp hp)
  apply hz
  intro a b ha ca hb cb
  let v := fun p : ℝ × ℝ => a p.1 * b p.2
  have hv : Continuous v := (ha.continuous.comp continuous_fst).mul (hb.continuous.comp continuous_snd)
  have cv : HasCompactSupport v := compactSupport_product_test ca cb
  have vm : MemLp v 2 μ := hv.memLp_of_hasCompactSupport cv
  have pr := proj (vm.toLp v) v vm.coeFn_toLp
  rw [L2.inner_def] at pr
  have lhs : (∫ p, v p * E p ∂μ) = ∫ p, (F p).re * symEvenTest v p ∂μ := by
    refine Eq.trans (integral_congr_ae ?_) pr
    filter_upwards [vm.coeFn_toLp] with p hp
    change v p * E p = (vm.toLp v) p * E p
    rw [hp]
  let n := fun p : ℝ × ℝ => (-p.1,-p.2)
  have neg : MeasurePreserving n μ μ := (spectral_neg_preserving H).prod (spectral_neg_preserving H)
  have emb : MeasurableEmbedding n := ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
  have iS : Integrable (fun p => v p * S p) μ :=
    hS.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hv cv
  have iE : Integrable (fun p => v p * E p) μ :=
    ((Lp.memLp E).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hv cv
  have flip (p : ℝ × ℝ) : S (n p) = S p := kernel_neg t p
  have iN : Integrable (fun p => v (n p) * S p) μ := by
    simpa only [Function.comp_def, flip] using (neg.integrable_comp_emb emb).mpr iS
  have nEq : (∫ p, v (n p) * S p ∂μ) = ∫ p, v p * S p ∂μ := by
    simpa only [flip] using neg.integral_comp emb (fun p => v p * S p)
  have eqn (s : ℝ) (hs : s^2 = 1) :
      (∫ p, inner ℝ (F p) (mixedPair s a b p) ∂μ) = ∫ p, v p * S p ∂μ := by
    have hw := tests (liftTest s a) (liftTest (-s) b) (lift_smooth s ha) (lift_compact s ca)
      (lift_hermitian s a) (lift_smooth (-s) hb) (lift_compact (-s) cb) (lift_hermitian (-s) b)
    calc
      _ = ∫ p, (mixed s a b p).re * S p ∂μ := by
        simpa only [mixedPair, mixed, Prod.swap, mul_comm (liftTest s a _)] using hw
      _ = (1/2 : ℝ) * ((∫ p, v p * S p ∂μ) + ∫ p, v (n p) * S p ∂μ) := by
        rw [← integral_add iS iN, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with p
        rw [mixed_real a b p s hs]
        dsimp only [v, n]
        ring
      _ = _ := by rw [nEq]; ring
  have sum := congrArg₂ (· + ·) (eqn 1 (by norm_num)) (eqn (-1) (by norm_num))
  rw [← integral_add (mixed_integrable hH F 1 ha ca hb cb) (mixed_integrable hH F (-1) ha ca hb cb)] at sum
  simp_rw [mixed_pair_sum, integral_const_mul] at sum
  change 2 * (∫ p, (F p).re * symEvenTest v p ∂μ) = _ at sum
  rw [← lhs] at sum
  calc
    _ = (∫ p, v p * E p ∂μ) - ∫ p, v p * S p ∂μ := by
      rw [← integral_sub iE iS]
      apply integral_congr_ae
      filter_upwards with p using mul_sub (v p) _ _
    _ = 0 := by linarith

/-- The identified L² function represents the candidate's own tensor on every
Schwartz tensor test, with the factorial already accounted for in the coefficient. -/
theorem IsSkorokhodSolutionOn.second_tensor_representative
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H < 1/2) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    let μ := (spectralMeasure H).prod (spectralMeasure H)
    let Z := u.value t 0 - unitField P
    ∃ E : Lp ℝ 2 μ, 2 * ‖E‖^2 ≤ ‖Z‖^2 ∧
      (⇑E =ᵐ[μ] fun p => SecondChaos.symmetricCoefficient t p.1 p.2) ∧
      ∀ φ ψ : SchwartzMap ℝ ℝ,
        inner ℝ (secondTensorOf W Z) (symmetricHilbertPair _ (testVector hH ψ) (testVector hH φ)) =
          ∫ p, (angularSchwartz φ p.1 * angularSchwartz ψ p.2).re * E p ∂μ := by
  intro μ Z
  obtain ⟨E, hn, he⟩ := hu.exists_second_kernel hH ht hT
  refine ⟨E, hn, he, fun φ ψ => (hu.secondTensorOf_schwartz hH ht hT φ ψ).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [he] with p hp using congrArg (_ * ·) hp.symm

/-- Necessary energy estimate for the manuscript kernel, including its exact factor 2!. -/
theorem IsSkorokhodSolutionOn.second_kernel_energy
    (hu : IsSkorokhodSolutionOn T W δ u) (hH : H < 1/2) {t : ℝ} (ht : 0 < t)
    (hT : ENNReal.ofReal t < T) :
    2 * (∫ p : ℝ × ℝ, SecondChaos.symmetricCoefficient t p.1 p.2 ^ 2
      ∂(spectralMeasure H).prod (spectralMeasure H)) ≤ ‖u.value t 0 - unitField P‖^2 := by
  obtain ⟨E, hn, he⟩ := hu.exists_second_kernel hH ht hT
  rw [← real_inner_self_eq_norm_sq E, L2.inner_def] at hn
  convert hn using 2
  apply integral_congr_ae
  filter_upwards [he] with p hp
  simp [hp, pow_two]

/-- Necessity in Theorem 1.1 for the prescribed noise on any positive horizon. -/
theorem no_local_solution_of_le_neg_quarter (hH : H ≤ -(1/4 : ℝ)) (hT : 0 < T) :
    ¬ IsSkorokhodSolutionOn T W δ u := by
  apply no_solution_of_second_spectral_identification hH hT
  intro hu t ht hTt
  obtain ⟨E, _, he⟩ := hu.exists_second_kernel (by linarith) ht hTt
  exact ⟨E, he⟩

end WXZ
