import WXZ.SubcriticalCutoffRemoval

/-! Finite-band comparison with the two independent stopped self energies. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ComplexConjugate
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

theorem selfCutoff_eq_band_norm {H R : ℝ} (hH : H < cap) (hR : 0 ≤ R)
    (s : ℝ) (i : Fin 2) (ω : Sample) :
    selfCutoff H R s i ω = ∫ ξ in Ioc (-R) R, ‖Occupation.multiplier (realPath i ω) s ξ‖^2 ∂spectralMeasure H := by
  rw [selfCutoff,band_interaction hH hR]
  have he (z : ℂ) : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [RCLike.mul_conj]; push_cast; rfl
  simp_rw [he]
  rw [integral_complex_ofReal]
  rfl

/-- Pathwise bound at all deterministic nonnegative times, on the finite band. -/
theorem cutoff_sqrt_le_self {H R s t : ℝ} (hH : H < cap) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ω : Sample) :
    Real.sqrt |cutoff H R s t ω| ≤
      (Real.sqrt (selfCutoff H R s 0 ω) + Real.sqrt (selfCutoff H R t 1 ω))/2 := by
  let μ := (spectralMeasure H).restrict (Ioc (-R) R)
  have : IsFiniteMeasure μ := finite_spectral_restriction hH measurableSet_Ioc Ioc_subset_Icc_self
  let m := fun (i : Fin 2) (r : ℝ) => Occupation.multiplier (realPath i ω) r
  have hLp (i : Fin 2) {r : ℝ} (hr : 0 ≤ r) : MemLp (m i r) (ENNReal.ofReal 2) μ :=
    MemLp.of_bound ((Occupation.multiplier_continuous
      ((continuous_brownian (ω (.inl i))).comp continuous_real_toNNReal) r).aestronglyMeasurable)
      r (.of_forall (Occupation.multiplier_norm_le _ hr))
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hLp 0 hs) (hLp 1 ht)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have hcs : |cutoff H R s t ω| ≤ Real.sqrt (selfCutoff H R s 0 ω) * Real.sqrt (selfCutoff H R t 1 ω) := by
    rw [selfCutoff_eq_band_norm hH hR,selfCutoff_eq_band_norm hH hR,← Real.norm_eq_abs,← Complex.norm_real,cutoff_eq_band_at hH hR]
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_mul,Complex.norm_conj] using h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (Real.sqrt (selfCutoff H R s 0 ω) - Real.sqrt (selfCutoff H R t 1 ω))]

def singleStoppedExp (H R a : ℝ) (x : PathClock) : ℝ :=
  let p := fun s : ℝ => brownian s.toNNReal x.1
  Real.exp (a * Real.sqrt (Occupation.interaction H R p p x.2 x.2).re)

theorem measurable_singleStoppedExp (H R a : ℝ) : Measurable (singleStoppedExp H R a) := by
  have hp : Measurable (fun w : PathClock × ℝ => brownian w.2.toNNReal w.1.1) :=
    measurable_brownian_uncurry.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_fst))
  exact ((Complex.continuous_re.measurable.comp
    (Occupation.measurable_interaction hp hp measurable_const measurable_snd measurable_snd)).sqrt.const_mul a).exp

/-- Use the single-path killed bound with half the double-path parameter. -/
theorem stoppedSubcriticalIntegrability_of_self {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hband : ∀ {R : ℝ}, 1 ≤ R → ∀ {b : ℝ}, 0 < b → b < (2/variationalSupremum H 1)^((1+H)/2)/2 →
      ∀ i : Fin 2, Integrable (fun ω => Real.exp (b*Real.sqrt (selfCutoff H R (clock i ω) i ω))) law) :
    StoppedSubcriticalIntegrability hlo hhi := by
  apply stoppedSubcriticalIntegrability_of_cutoffs hlo hhi
  intro R hR a ha hac
  let F := singleStoppedExp H R (a/2)
  have hi (i : Fin 2) : Integrable (F ∘ pathClock i) law := hband hR (by positivity) (by linarith) i
  have hind := independent_pathClock_pairs.comp (measurable_singleStoppedExp H R (a/2)) (measurable_singleStoppedExp H R (a/2))
  apply (hind.integrable_mul (hi 0) (hi 1)).mono_nonneg
  · exact (((continuous_abs.measurable.comp (measurable_killedCutoff H R)).sqrt.const_mul a).exp).aestronglyMeasurable
  · exact .of_forall fun _ => (Real.exp_pos _).le
  · filter_upwards [clock_pos_ae 0,clock_pos_ae 1] with ω h0 h1
    change Real.exp (a * Real.sqrt |cutoff H R (clock 0 ω) (clock 1 ω) ω|) ≤
      Real.exp (a/2*Real.sqrt (selfCutoff H R (clock 0 ω) 0 ω)) * Real.exp (a/2*Real.sqrt (selfCutoff H R (clock 1 ω) 1 ω))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    exact (mul_le_mul_of_nonneg_left (cutoff_sqrt_le_self (R := R) hhi (by linarith) h0.le h1.le ω) ha.le).trans_eq (by ring)

/-- Theorem 1.2 for the prescribed noise, assuming just the stopped one-path
bound in (band_kill) of Lemma 3.4. -/
theorem momentTheoremFor_of_stopped_self_energy {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hband : ∀ (_ : -(1/4:ℝ) < H) (_ : H < 1/2) {R : ℝ}, 1 ≤ R →
      ∀ {b : ℝ}, 0 < b → b < (2/variationalSupremum H 1)^((1+H)/2)/2 →
        ∀ i : Fin 2, Integrable (fun ω => Real.exp (b*Real.sqrt (selfCutoff H R (clock i ω) i ω))) law) :
    MomentTheoremFor W :=
  momentTheoremFor_of_stopped_integrability W fun hlo hhi =>
    stoppedSubcriticalIntegrability_of_self hlo hhi (hband hlo hhi)

end WXZ.BrownianModel
