import WXZ.StoppedOccupation
import WXZ.RandomField
import Mathlib.Algebra.Order.Chebyshev

/-! Signed integer moments of the physical two-path Fourier cutoff from the squared
single-path permutation sum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ComplexConjugate
namespace WXZ.BrownianModel

def permutationResolvent {n : ℕ} (ξ : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ j, 2 / (2 + (cumulativeFrequency (ξ ∘ σ) j)^2)

abbrev PathClock := (ℝ≥0 → ℝ) × ℝ
def pathClock (i : Fin 2) (ω : Sample) : PathClock := (ω (.inl i), clock i ω)
private def observed (x : PathClock) (ξ : ℝ) :=
  Occupation.multiplier (fun s => brownian s.toNNReal x.1) x.2 ξ

private theorem measurable_observed : Measurable (Function.uncurry observed) :=
  Occupation.measurable_multiplier
    (measurable_brownian_uncurry.comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_fst.comp measurable_fst))))
    (measurable_snd.comp measurable_fst) measurable_snd

private theorem measurable_pair (i : Fin 2) : Measurable (pathClock i) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem independent_pathClock_pairs : IndepFun (pathClock 0) (pathClock 1) law := by
  have h : iIndepFun (fun j (ω : Sample) => ω j) law :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  exact h.indepFun_prodMk_prodMk (fun _ => measurable_pi_apply _) (.inl 0) (.inr 0) (.inl 1) (.inr 1)
    (by simp) (by simp) (by simp) (by simp)

private def crossFactor (ω : Sample) (ξ : ℝ) : ℂ :=
  observed (pathClock 0 ω) ξ * conj (observed (pathClock 1 ω) ξ)

/-- Integrating first in the two paths leaves the square of the real one-path sum. -/
theorem product_crossFactor_mean {n : ℕ} [NeZero n] (ξ : Fin n → ℝ) :
    (∫ ω, ∏ j, (Occupation.multiplier (realPath 0 ω) (clock 0 ω) (ξ j) *
      conj (Occupation.multiplier (realPath 1 ω) (clock 1 ω) (ξ j))) ∂law) =
      ((permutationResolvent ξ ^ 2 : ℝ) : ℂ) := by
  let f := fun x : PathClock => ∏ j, observed x (ξ j)
  have hm : Measurable f := Finset.measurable_prod _ fun j _ =>
    measurable_observed.comp (f := fun x : PathClock => (x,ξ j)) (measurable_id.prodMk measurable_const)
  have hmean (i : Fin 2) : (∫ ω, f (pathClock i ω) ∂law) = (permutationResolvent ξ : ℂ) :=
    stopped_multiplier_prefix i i ξ
  simp_rw [Finset.prod_mul_distrib, ← map_prod]
  have he := independent_pathClock_pairs.integral_fun_comp_mul_comp (measurable_pair 0).aemeasurable
    (measurable_pair 1).aemeasurable hm.aestronglyMeasurable
    (Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable
  change (∫ ω, f (pathClock 0 ω) * conj (f (pathClock 1 ω)) ∂law) = _
  dsimp only [Function.comp_apply] at he
  rw [he, hmean, integral_conj, hmean]
  simp [pow_two]

/-- For any finite frequency measure, Fubini exchanges all frequency variables with
both stopped paths. This covers symmetric bands as well as annular differences. -/
private theorem finiteMeasure_moment (ν : Measure ℝ) [IsFiniteMeasure ν] {n : ℕ} [NeZero n] :
    (∫ ω, (∫ ξ, crossFactor ω ξ ∂ν)^n ∂law) =
      ↑(∫ ξ : Fin n → ℝ, permutationResolvent ξ ^ 2 ∂Measure.pi (fun _ => ν)) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => ν
  let F := fun (ω : Sample) (ξ : Fin n → ℝ) => ∏ j, crossFactor ω (ξ j)
  have hm (i : Fin 2) (j : Fin n) : Measurable (fun z : Sample × (Fin n → ℝ) =>
      observed (pathClock i z.1) (z.2 j)) :=
    measurable_observed.comp (f := fun z : Sample × (Fin n → ℝ) => (pathClock i z.1,z.2 j))
      (((measurable_pair i).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))
  have hmF : Measurable (Function.uncurry F) :=
    Finset.measurable_prod _ fun j _ => (hm 0 j).mul (Complex.continuous_conj.measurable.comp (hm 1 j))
  have hind : IndepFun (clock 0) (clock 1) law :=
    independent.indepFun (show Sum.inr (0:Fin 2) ≠ (Sum.inr (1:Fin 2) : Index) by simp)
  have hi := (hind.comp (measurable_id.pow_const n) (measurable_id.pow_const n)).integrable_mul
    (integrable_clock_pow 0 n) (integrable_clock_pow 1 n)
  have hF : Integrable (Function.uncurry F) (law.prod μ) := by
    refine (hi.comp_fst μ).mono' hmF.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := law) (ν := μ)).ae (clock_pos_ae 0),
      (Measure.quasiMeasurePreserving_fst (μ := law) (ν := μ)).ae (clock_pos_ae 1)] with z h0 h1
    change ‖∏ j, crossFactor z.1 (z.2 j)‖ ≤ clock 0 z.1 ^ n * clock 1 z.1 ^ n
    rw [norm_prod, ← mul_pow]
    calc
      _ ≤ ∏ _ : Fin n, (clock 0 z.1 * clock 1 z.1) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
        rw [crossFactor, norm_mul, Complex.norm_conj]
        exact mul_le_mul (Occupation.multiplier_norm_le _ h0.le _) (Occupation.multiplier_norm_le _ h1.le _)
          (norm_nonneg _) h0.le
      _ = _ := by simp
  calc
    _ = ∫ ω, ∫ ξ, F ω ξ ∂μ ∂law := by
      apply integral_congr_ae
      exact .of_forall fun ω => by
        dsimp [F, μ]
        rw [integral_fintype_prod_eq_prod (fun _ s => crossFactor ω s)]
        simp
    _ = ∫ ξ, ∫ ω, F ω ξ ∂law ∂μ := integral_integral_swap hF
    _ = _ := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun ξ => product_crossFactor_mean ξ)

theorem finite_spectral_restriction {H R : ℝ} (hH : H < 1/2) {B : Set ℝ}
    (hm : MeasurableSet B) (hb : B ⊆ Icc (-R) R) :
    IsFiniteMeasure ((spectralMeasure H).restrict B) := by
  apply isFiniteMeasure_restrict.2
  rw [spectralMeasure, withDensity_apply _ hm]
  exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun x => spectralDensity_nonneg H x)).1
    ((continuous_spectralDensity hH).integrableOn_Icc.mono_set hb).hasFiniteIntegral).ne

theorem band_interaction {H R : ℝ} (hH : H < 1/2) (hR : 0 ≤ R)
    (p q : ℝ → ℝ) (s t : ℝ) :
    Occupation.interaction H R p q s t = ∫ ξ in Ioc (-R) R,
      Occupation.multiplier p s ξ * conj (Occupation.multiplier q t ξ) ∂spectralMeasure H := by
  rw [Occupation.interaction, intervalIntegral.integral_of_le (by linarith), spectralMeasure,
    restrict_withDensity measurableSet_Ioc,integral_withDensity_eq_integral_toReal_smul
      (continuous_spectralDensity hH).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
    Complex.real_smul, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun ξ => by
    dsimp only
    rw [ENNReal.toReal_ofReal (spectralDensity_nonneg _ _), Complex.real_smul]
    unfold spectralDensity
    push_cast
    ring

theorem cutoff_eq_band_at {H R : ℝ} (hH : H < 1/2) (hR : 0 ≤ R) (s t : ℝ) (ω : Sample) :
    (cutoff H R s t ω : ℂ) = ∫ ξ in Ioc (-R) R, Occupation.multiplier (realPath 0 ω) s ξ *
      conj (Occupation.multiplier (realPath 1 ω) t ξ) ∂spectralMeasure H := by
  rw [ofReal_cutoff, band_interaction hH hR]

private theorem cutoff_eq_band {H R : ℝ} (hH : H < 1/2) (hR : 0 ≤ R) (ω : Sample) :
    (killedCutoff H R ω : ℂ) = ∫ ξ in Ioc (-R) R, crossFactor ω ξ ∂spectralMeasure H :=
  cutoff_eq_band_at hH hR _ _ _

/-- Signed moments at one finite symmetric cutoff for all positive integer orders. -/
theorem killedCutoff_moment {H R : ℝ} (hH : H < 1/2) (hR : 0 ≤ R) (n : ℕ) [NeZero n] :
    (∫ ω, (killedCutoff H R ω)^n ∂law) =
      ∫ ξ : Fin n → ℝ, permutationResolvent ξ ^ 2
        ∂Measure.pi (fun _ => (spectralMeasure H).restrict (Ioc (-R) R)) := by
  have := finite_spectral_restriction hH measurableSet_Ioc (R := R) Ioc_subset_Icc_self
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, cutoff_eq_band hH hR]
  exact finiteMeasure_moment _

/-- Signed moments of a finite annular difference. For positive even orders these
also give the absolute tail moments in the cutoff-removal estimate. -/
theorem killedCutoff_sub_moment {H R S : ℝ} (hH : H < 1/2) (hR : 0 ≤ R) (hRS : R ≤ S)
    (n : ℕ) [NeZero n] : (∫ ω, (killedCutoff H S ω - killedCutoff H R ω)^n ∂law) =
      ∫ ξ : Fin n → ℝ, permutationResolvent ξ ^ 2
        ∂Measure.pi (fun _ => (spectralMeasure H).restrict (Ioc (-S) S \ Ioc (-R) R)) := by
  have := finite_spectral_restriction hH (R := S) measurableSet_Ioc Ioc_subset_Icc_self
  have := finite_spectral_restriction hH (R := S) (B := Ioc (-S) S \ Ioc (-R) R) (measurableSet_Ioc.diff measurableSet_Ioc)
    (sdiff_subset.trans Ioc_subset_Icc_self)
  have hm (i : Fin 2) (ω : Sample) : Measurable (fun x => observed (pathClock i ω) x) :=
    measurable_observed.comp (f := fun x => (pathClock i ω,x)) (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ ω ∂law, ((killedCutoff H S ω - killedCutoff H R ω : ℝ) : ℂ) =
      ∫ ξ in Ioc (-S) S \ Ioc (-R) R, crossFactor ω ξ ∂spectralMeasure H := by
    filter_upwards [clock_pos_ae 0, clock_pos_ae 1] with ω h0 h1
    rw [Complex.ofReal_sub, cutoff_eq_band hH (hR.trans hRS), cutoff_eq_band hH hR, setIntegral_sdiff
      measurableSet_Ioc _ (Ioc_subset_Ioc (neg_le_neg hRS) hRS)]
    apply (integrable_const (clock 0 ω * clock 1 ω)).mono'
      ((hm 0 ω).mul (Complex.continuous_conj.measurable.comp (hm 1 ω))).aestronglyMeasurable
    exact .of_forall fun ξ => by
      change ‖crossFactor ω ξ‖ ≤ clock 0 ω * clock 1 ω
      rw [crossFactor, norm_mul, Complex.norm_conj]
      exact mul_le_mul (Occupation.multiplier_norm_le _ h0.le _) (Occupation.multiplier_norm_le _ h1.le _)
        (norm_nonneg _) h0.le
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ ω, (∫ ξ in Ioc (-S) S \ Ioc (-R) R, crossFactor ω ξ ∂spectralMeasure H)^n ∂law :=
      integral_congr_ae (he.mono fun _ h => by rw [Complex.ofReal_pow, h])
    _ = _ := finiteMeasure_moment _

/-- Cauchy–Schwarz in the permutation sum and symmetry of the product frequency
law reduce an absolute even moment to one ordered integral, at the cost of (n!)². -/
theorem killedCutoff_sub_abs_moment_le {H R S : ℝ} (hH : H < 1/2)
    (hR : 0 ≤ R) (hRS : R ≤ S) (n : ℕ) [NeZero n] (hn : Even n) :
    (∫ ω, |killedCutoff H S ω - killedCutoff H R ω|^n ∂law) ≤
      (n.factorial : ℝ)^2 * ∫ ξ : Fin n → ℝ, (∏ j, (2:ℝ) / (2 + (cumulativeFrequency ξ j)^2))^2
        ∂Measure.pi (fun _ => (spectralMeasure H).restrict (Ioc (-S) S \ Ioc (-R) R)) := by
  let ν := (spectralMeasure H).restrict (Ioc (-S) S \ Ioc (-R) R)
  have : IsFiniteMeasure ν := finite_spectral_restriction hH (R := S)
    (measurableSet_Ioc.diff measurableSet_Ioc) (sdiff_subset.trans Ioc_subset_Icc_self)
  let μ := Measure.pi (fun _ : Fin n => ν)
  let f := fun ξ : Fin n → ℝ => ∏ j, (2:ℝ) / (2 + (cumulativeFrequency ξ j)^2)
  have cm : Continuous f := by
    have h := (cumulativeFrequency (n := n)).continuous_of_finiteDimensional
    exact continuous_finsetProd _ fun j _ => continuous_const.div
      (continuous_const.add (((continuous_apply j).comp h).pow 2)) (fun _ => by positivity)
  have hbound (ξ : Fin n → ℝ) : f ξ ∈ Icc 0 1 := by
    exact ⟨Finset.prod_nonneg fun _ _ => by positivity, Finset.prod_le_one₀
      (fun _ _ => by positivity) (fun j _ => (div_le_one (by positivity)).2 (by linarith [sq_nonneg (cumulativeFrequency ξ j)]))⟩
  have hperm (σ : Equiv.Perm (Fin n)) : Measurable (fun ξ : Fin n → ℝ => ξ ∘ σ) :=
    Measurable.of_eval fun j => measurable_pi_apply (σ j)
  have hi (σ : Equiv.Perm (Fin n)) : Integrable (fun ξ => f (ξ ∘ σ)^2) μ := by
    refine (integrable_const (1:ℝ)).mono' ((cm.measurable.comp (hperm σ)).pow_const 2).aestronglyMeasurable ?_
    exact .of_forall fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 (by rw [abs_of_nonneg (hbound _).1]; exact (hbound _).2)
  have he (σ : Equiv.Perm (Fin n)) : (∫ ξ, f (ξ ∘ σ)^2 ∂μ) = ∫ ξ, f ξ^2 ∂μ := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have hp (ξ : Fin n → ℝ) : ξ ∘ σ = e ξ := by
      ext j
      simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm ξ (σ j)).symm
    simp_rw [hp]
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => ν) σ.symm).integral_comp' (fun ξ => f ξ^2)
  have hcs (ξ : Fin n → ℝ) : permutationResolvent ξ ^ 2 ≤
      (n.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin n), f (ξ ∘ σ)^2 := by
    simpa [permutationResolvent, f, Fintype.card_perm] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun σ : Equiv.Perm (Fin n) => f (ξ ∘ σ)))
  have hr := (integrable_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n))) fun σ _ => hi σ).const_mul (n.factorial : ℝ)
  have hl : Integrable (fun ξ => permutationResolvent ξ^2) μ := by
    have hm : Measurable (permutationResolvent (n := n)) :=
      Finset.measurable_sum _ fun σ _ => cm.measurable.comp (hperm σ)
    exact hr.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun ξ => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hcs ξ)
  simp_rw [hn.pow_abs, killedCutoff_sub_moment hH hR hRS n]
  calc
    _ ≤ ∫ ξ, (n.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin n), f (ξ ∘ σ)^2 ∂μ :=
      integral_mono hl hr hcs
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun σ _ => hi σ)]
      simp_rw [he]
      simp [Fintype.card_perm, nsmul_eq_mul, pow_two, mul_assoc, μ, ν, f]

end WXZ.BrownianModel
