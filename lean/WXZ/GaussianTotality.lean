/-
Copyright (c) 2026 The lean-malliavin contributors. All rights reserved.
Released under Apache 2.0, see ../third-party/lean-malliavin-LICENSE.
The exponential power-series argument is adapted from
savarin/lean-malliavin@a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272,
Malliavin/BrownianCylinderDensity.lean. The characteristic-function
separation uses finite-coordinate laws and the noise-generated σ-algebra.
-/
import WXZ.GaussianCore
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Totality of Gaussian polynomials inside the observable L² subspace of a
prescribed isonormal process. The probability space may also carry unrelated
randomness. This suffices to construct the domain-bearing Skorokhod operator. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter NormedSpace
open scoped ENNReal

namespace WXZ.SpatialGaussianField

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ}
variable (W : SpatialGaussianField H P)

omit [IsProbabilityMeasure P] in
private theorem exp_abs_memLp (h : spectralSpace H) :
    MemLp (fun ω => Real.exp |W.sample h ω|) 2 P := by
  have hExp (t : ℝ) : Integrable (fun ω => Real.exp (t * W.sample h ω)) P := by
    apply Integrable.comp_measurable (g := fun x : ℝ => Real.exp (t * x)) _ (W.measurable h)
    rw [(W.gaussian.hasGaussianLaw_eval h).map_eq_gaussianReal]
    exact integrable_exp_mul_gaussianReal t
  apply (memLp_two_iff_integrable_sq (f := fun ω => Real.exp |W.sample h ω|)
    (μ := P) ((Real.measurable_exp.comp (continuous_abs.measurable.comp (W.measurable h))).aestronglyMeasurable)).mpr
  have hi := integrable_exp_abs_mul_abs (hExp 2) (hExp (-2))
  simpa only [abs_of_pos (zero_lt_two : (0 : ℝ) < 2), ← Real.exp_nat_mul, Nat.cast_ofNat] using hi

omit [IsProbabilityMeasure P] in
/-- Orthogonality to powers of a single Gaussian coordinate implies
orthogonality to its complex characteristic function. -/
private theorem integral_character_eq_zero (z : Lp ℝ 2 P) (h : spectralSpace H)
    (hp : ∀ n : ℕ, (∫ ω, W.sample h ω ^ n * z ω ∂P) = 0) :
    (∫ ω, Complex.exp ((W.sample h ω : ℂ) * Complex.I) * (z ω : ℂ) ∂P) = 0 := by
  let X := W.sample h
  have hm : Measurable X := W.measurable h
  let F : ℕ → Ω → ℂ := fun n ω =>
    ((X ω : ℂ) * Complex.I) ^ n / (Nat.factorial n : ℂ) * (z ω : ℂ)
  let b : ℕ → Ω → ℝ := fun n ω => |z ω| * (|X ω| ^ n / Nat.factorial n)
  have hb (ω : Ω) : HasSum (fun n => b n ω) (|z ω| * Real.exp |X ω|) := by
    simpa only [b, mul_div_assoc, ← Real.exp_eq_exp_ℝ] using
      (expSeries_div_hasSum_exp |X ω|).mul_left |z ω|
  have hem := ((Lp.memLp z).integrable_mul (W.exp_abs_memLp h)).norm
  have hs : HasSum (fun n => ∫ ω, F n ω ∂P)
      (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) * (z ω : ℂ) ∂P) :=
    hasSum_integral_of_dominated_convergence (F := F) (f := _) b
      (fun n => by dsimp only [F]; fun_prop)
      (fun n => by
        filter_upwards with ω
        dsimp only [F, b]
        rw [norm_mul, norm_div, norm_pow]
        simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          norm_natCast, Real.norm_eq_abs]
        rw [mul_comm])
      (.of_forall fun ω => (hb ω).summable)
      (by
        have hb' : (fun ω => ∑' n, b n ω) = (fun ω => |z ω| * Real.exp |X ω|) :=
          funext fun ω => (hb ω).tsum_eq
        rw [hb']
        simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using hem)
      (.of_forall fun ω => by
        dsimp only [F]
        simpa only [← Complex.exp_eq_exp_ℂ] using
          (expSeries_div_hasSum_exp ((X ω : ℂ) * Complex.I)).mul_right (z ω : ℂ))
  have hterm (n : ℕ) : ∫ ω, F n ω ∂P = 0 := by
    calc
      ∫ ω, F n ω ∂P = (Complex.I ^ n / (Nat.factorial n : ℂ)) *
          ∫ ω, ((X ω ^ n * z ω : ℝ) : ℂ) ∂P := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [F]
        push_cast
        rw [mul_pow]
        ring
      _ = 0 := by rw [integral_complex_ofReal, hp n]; simp
  rw [← hs.tsum_eq]
  simp only [hterm, tsum_zero]

omit [IsProbabilityMeasure P] in
private theorem sample_sum_ae {ι : Type*} [Fintype ι] (c : ι → ℝ) (h : ι → spectralSpace H) :
    W.sample (∑ i, c i • h i) =ᵐ[P] fun ω => ∑ i, c i * W.sample (h i) ω := by
  have hh := W.realizes (∑ i, c i • h i)
  rw [map_sum] at hh
  simp only [map_smul] at hh
  refine hh.trans ((Lp.coeFn_fun_finsetSum _ _).trans ?_)
  have hs (i : ι) : (⇑(c i • W.isometry (h i))) =ᵐ[P]
      fun ω => c i * W.sample (h i) ω :=
    (Lp.coeFn_smul _ _).trans (by
      filter_upwards [W.realizes (h i)] with ω hω
      rw [Pi.smul_apply, hω, smul_eq_mul])
  filter_upwards [ae_all_iff.mpr hs] with ω hω
  exact Finset.sum_congr rfl fun i _ => hω i

omit [IsProbabilityMeasure P] in
private theorem finite_coordinate_dual_ae (I : Finset (spectralSpace H))
    (L : StrongDual ℝ (I → ℝ)) :
    ∃ h : spectralSpace H, W.sample h =ᵐ[P] fun ω => L (I.restrict (W.sample · ω)) := by
  classical
  let c (i : I) := L (Pi.single i 1)
  refine ⟨∑ i : I, c i • i.val, (W.sample_sum_ae c (·.val)).trans (.of_forall fun ω => ?_)⟩
  refine Eq.trans ?_ (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) L (I.restrict (W.sample · ω)))
  apply Finset.sum_congr rfl
  intro i _
  have hlin := (L.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i)).map_smul
    (W.sample i.val ω) (1 : ℝ)
  simpa [c, smul_eq_mul, mul_comm, Finset.restrict_def] using hlin.symm

omit [IsProbabilityMeasure P] in
private theorem weighted_paths_eq (g : Ω → ℝ) (hg : Measurable g) (hint : Integrable g P)
    (hchar : ∀ h, (∫ ω, Complex.exp ((W.sample h ω : ℂ) * Complex.I) * (g ω : ℂ) ∂P) = 0) :
    (P.withDensity (fun ω => ENNReal.ofReal (g ω))).map (fun ω h => W.sample h ω) =
      (P.withDensity (fun ω => ENNReal.ofReal (-g ω))).map (fun ω h => W.sample h ω) := by
  let gp := fun ω => max (g ω) 0
  let gm := fun ω => max (-g ω) 0
  let νp := P.withDensity (fun ω => ENNReal.ofReal (g ω))
  let νm := P.withDensity (fun ω => ENNReal.ofReal (-g ω))
  let : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  let : IsFiniteMeasure νm := isFiniteMeasure_withDensity_ofReal hint.neg.hasFiniteIntegral
  let path := fun ω h => W.sample h ω
  have hpath : Measurable path := .of_eval W.measurable
  have finite (I : Finset (spectralSpace H)) :
      νp.map (fun ω => I.restrict (path ω)) = νm.map (fun ω => I.restrict (path ω)) := by
    let U := fun ω => I.restrict (path ω)
    have hU : Measurable U := (Finset.measurable_restrict _).comp hpath
    apply Measure.ext_of_charFunDual
    funext L
    let e := fun ω => Complex.exp ((L (U ω) : ℂ) * Complex.I)
    have he : MemLp e ∞ P := memLp_top_of_bound (by dsimp [e]; fun_prop) 1
      (.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
    have hpi : Integrable (fun ω => gp ω • e ω) P := hint.pos_part.smul_of_top_left he
    have hmi : Integrable (fun ω => gm ω • e ω) P := hint.neg_part.smul_of_top_left he
    obtain ⟨h, hh⟩ := W.finite_coordinate_dual_ae I L
    have hzero : (∫ ω, g ω • e ω ∂P) = 0 := by
      rw [← hchar h]
      apply integral_congr_ae
      filter_upwards [hh] with ω hω
      rw [hω, Complex.real_smul, mul_comm]
    rw [charFunDual_apply, charFunDual_apply, integral_map hU.aemeasurable (by fun_prop),
      integral_map hU.aemeasurable (by fun_prop)]
    dsimp only [νp, νm]
    rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (f := fun ω => ENNReal.ofReal (-g ω)) hg.neg.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal']
    change (∫ ω, gp ω • e ω ∂P) = ∫ ω, gm ω • e ω ∂P
    rw [← sub_eq_zero, ← integral_sub hpi hmi, ← hzero]
    apply integral_congr_ae
    filter_upwards with ω
    rw [← sub_smul, show gp ω - gm ω = g ω from max_zero_sub_eq_self _]
  have hp : IsProjectiveLimit (νp.map path) (fun I => νm.map (fun ω => I.restrict (path ω))) :=
    fun I => ((isProjectiveLimit_map (X := W.sample) (P := νp) hpath.aemeasurable) I).trans (finite I)
  exact hp.unique (isProjectiveLimit_map (X := W.sample) (P := νm) hpath.aemeasurable)

/-- Pure ordinary powers of single directions already separate the
noise-observable L² variables. The directions range over the whole space. -/
theorem pure_power_totality (z : Lp ℝ 2 P) (hz : NoiseObservable W z)
    (hpow : ∀ (h : spectralSpace H) (n : ℕ), (∫ ω, W.sample h ω ^ n * z ω ∂P) = 0) : z = 0 := by
  obtain ⟨g, hg, hzg⟩ := hz
  have hgm : Measurable[W.noiseSigma] g := hg.measurable
  have hga : Measurable g := hgm.mono W.noiseSigma_le le_rfl
  have hint : Integrable g P := ((Lp.memLp z).integrable one_le_two).congr hzg
  have hchar (h : spectralSpace H) :
      (∫ ω, Complex.exp ((W.sample h ω : ℂ) * Complex.I) * (g ω : ℂ) ∂P) = 0 := by
    rw [← W.integral_character_eq_zero z h (fun n => ?_)]
    · apply integral_congr_ae
      filter_upwards [hzg] with ω heq
      rw [heq]
    · exact hpow h n
  have hpaths := W.weighted_paths_eq g hga hint hchar
  let νp := P.withDensity fun ω => ENNReal.ofReal (g ω)
  let νm := P.withDensity fun ω => ENNReal.ofReal (-g ω)
  have ht : νp.trim W.noiseSigma_le = νm.trim W.noiseSigma_le := by
    apply @Measure.ext Ω W.noiseSigma
    intro s hs
    have hc : MeasurableSet[MeasurableSpace.comap (fun ω h => W.sample h ω) inferInstance] s := by
      rwa [MeasurableSpace.comap_process_pi]
    obtain ⟨t, ht, rfl⟩ := hc
    have hpaths_t := congrArg (fun m : Measure (spectralSpace H → ℝ) => m t) hpaths
    rw [Measure.map_apply (.of_eval W.measurable) ht, Measure.map_apply (.of_eval W.measurable) ht] at hpaths_t
    simpa only [trim_measurableSet_eq _ hs] using hpaths_t
  dsimp only [νp, νm] at ht
  have hneg : Measurable[W.noiseSigma] (fun ω => -g ω) := hgm.neg
  rw [trim_withDensity W.noiseSigma_le (f := fun ω => ENNReal.ofReal (g ω)) hgm.ennreal_ofReal,
    trim_withDensity W.noiseSigma_le (f := fun ω => ENNReal.ofReal (-g ω)) hneg.ennreal_ofReal] at ht
  have hd := (withDensity_eq_iff_of_sigmaFinite (μ := P.trim W.noiseSigma_le)
    (f := fun ω => ENNReal.ofReal (g ω)) (g := fun ω => ENNReal.ofReal (-g ω))
    hgm.ennreal_ofReal.aemeasurable hneg.ennreal_ofReal.aemeasurable).mp ht
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [ae_of_ae_trim W.noiseSigma_le hd, hzg] with ω hω heq
  have hr := congrArg ENNReal.toReal hω
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at hr
  simpa only [heq, Pi.zero_apply] using (show g ω = 0 by linarith [max_zero_sub_eq_self (g ω)])

/-- A noise-observable square-integrable variable orthogonal to every
Gaussian monomial vanishes, on an arbitrary ambient probability space. -/
theorem polynomial_totality (z : Lp ℝ 2 P) (hz : NoiseObservable W z)
    (hortho : ∀ (n : ℕ) (h : Fin n → spectralSpace H), inner ℝ z (W.monomial h) = 0) : z = 0 := by
  apply W.pure_power_totality z hz
  intro h n
  rw [← hortho n (fun _ => h), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.monomial_ae (n := n) (fun _ => h)] with ω heq
  simp [heq, mul_comm]

/-- The maximal noise-observable divergence for this prescribed isonormal
field is constructed from its adjoint graph. -/
def divergence : GaussianDivergence W :=
  GaussianDivergence.of_polynomial_totality W.polynomial_totality

end WXZ.SpatialGaussianField
