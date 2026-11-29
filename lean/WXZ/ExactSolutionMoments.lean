import WXZ.OccupationOrbitExtraction
import WXZ.SingleOrbitRecovery

/-! Theorem 1.2 on the prescribed spatial noise. All occupation, Brownian
and symmetric-kernel estimates used in the proof are discharged here. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace WXZ

namespace BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

theorem occupation_superlevel {H : ℝ} (hhi : H < cap) (R : ℝ) (i : Fin 2) :
    OccupationSuperlevelUpper H R i :=
  Occupation.occupation_superlevel_of_local_separation hhi R
    (Occupation.local_separation_of_orbit_decompositions Occupation.has_orbit_decompositions
      Occupation.joint_family_dirichlet_recovery hhi R) i

/-- Deterministic-time exponential moments in the logarithmic rate are finite. -/
theorem fixed_band_exp_integrable {H R a t : ℝ} (hhi : H < cap) (hR : 0 < R)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (i : Fin 2) :
    Integrable (fun ω => Real.exp (a*Real.sqrt (selfCutoff H R t i ω))) law := by
  refine (integrable_const (Real.exp (a*Real.sqrt (Occupation.bandMass H R*t*t)))).mono_nonneg
    (((measurable_selfCutoff measurable_id measurable_const measurable_const i).sqrt.const_mul _).exp.aestronglyMeasurable)
    (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall fun ω => ?_)
  apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) ha)
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    (Occupation.interaction_norm_le_mass hhi hR ht ht (realPath i ω) (realPath i ω)))

/-- Lemma 3.4, the limsup in the extended reals. -/
theorem fixed_band_laplace_limsup {H R a : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hR : 0 < R) (ha : 0 < a) (i : Fin 2) :
    limsup (fun t : ℝ => ((Real.log (∫ ω, Real.exp (a*Real.sqrt (selfCutoff H R t i ω)) ∂law)/t : ℝ) : EReal)) atTop ≤
      (((2:ℝ)^((1-H)/(1+H))*a^(2/(1+H))*variationalSupremum H 1 : ℝ) : EReal) := by
  let C := (2:ℝ)^((1-H)/(1+H))*a^(2/(1+H))*variationalSupremum H 1
  by_contra! hab
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hab
  have h := fixed_band_laplace_of_superlevel hlo hhi hR ha i (occupation_superlevel hhi R i)
    (sub_pos.mpr (show C < b from EReal.coe_lt_coe_iff.mp hb))
  exact hb'.not_ge (limsup_le_of_le (by isBoundedDefault) (h.mono fun t ht =>
    EReal.coe_le_coe_iff.mpr (by dsimp [C] at ht; linarith only [ht])))

theorem fixed_band_killed_integrable {H R a : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hR : 0 < R) (ha : 0 < a) (i : Fin 2)
    (hc : a < (2/variationalSupremum H 1)^((1+H)/2)/2) :
    Integrable (fun ω => Real.exp (a*Real.sqrt (selfCutoff H R (clock i ω) i ω))) law :=
  band_kill_of_superlevel hlo hhi hR ha i (occupation_superlevel hhi R i) hc

/-- Proposition 3.2 for the full two-path interaction at independent exponential clocks. -/
theorem stopped_subcritical_integrability {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) :
    StoppedSubcriticalIntegrability hlo hhi := by
  apply stoppedSubcriticalIntegrability_of_self hlo hhi
  intro R hR b hb hc i
  exact fixed_band_killed_integrable hlo hhi (lt_of_lt_of_le zero_lt_one hR) hb i hc

end BrownianModel

/-- Lemma 5.4, including order zero. -/
theorem sharp_unit_kernel_bound {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    SharpUnitKernelBound hlo hhi :=
  sharpUnitKernelBound_of_stopped_integrability hlo hhi (BrownianModel.stopped_subcritical_integrability hlo hhi)

universe u
variable {H : ℝ}

/-- Proposition 5.1 with one constant for all real orders, times and positions. -/
theorem sharp_solution_moment_bounds (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : SpatialGaussianField H P) {δ : GaussianDivergence W} {f : SquareIntegrableField P},
      IsSkorokhodSolutionOn ⊤ W δ f → ∀ {p : ℝ}, 2 ≤ p → ∀ t : ℝ≥0, ∀ x : ℝ,
      Real.exp (leadingConstant H (variationalSupremum H 1) * MomentLimits.scale H (p,t)) / 2 ≤
        lpNorm (f.sample t x) (ENNReal.ofReal p) P ∧
      lpNorm (f.sample t x) (ENNReal.ofReal p) P ≤ C * Real.exp
        ((leadingConstant H (variationalSupremum H 1) + ε) * MomentLimits.scale H (p,t)) :=
  sharpMomentBounds_of_unitKernel hlo hhi (sharp_unit_kernel_bound hlo hhi) hε

/-- The variational optimizer gives exactly the explicit constant in (tpHK). -/
theorem leadingConstant_eq_paper {G : ℝ} (hlo : -(1/4:ℝ) < H) (hG : 0 < G) :
    leadingConstant H G =
      (2*H+1)/(2*(H+1)^((2*H+2)/(2*H+1))) * G^((H+1)/(2*H+1)) := by
  have h : 0 < 1 + H := by linarith
  unfold leadingConstant VariationalConstant.optimizer
  rw [Real.div_rpow (Real.sqrt_nonneg _) h.le,Real.sqrt_eq_rpow,← Real.rpow_mul hG.le,
    show (1/2:ℝ)*((2+2*H)/(1+2*H)) = (H+1)/(2*H+1) by ring,
    show 2+2*H = 2*H+2 by ring,show 1+2*H = 2*H+1 by ring,add_comm 1 H]
  ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : SpatialGaussianField H P)

/-- Theorem 1.2, for every global solution driven by the given noise. -/
theorem momentTheoremFor : MomentTheoremFor W :=
  momentTheoremFor_of_unitKernel W sharp_unit_kernel_bound

/-- The theorem on the constructed physical solution, with its actual divergence. -/
theorem physical_solution_exact_moments (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    ExactMomentAsymptotics H (physicalCandidateField W hlo hhi) :=
  momentTheoremFor W hlo hhi _ _ (physicalCandidateField_global_solution W hlo hhi)

/-- Corollary 1.3 shares the variational witness for its two limits. -/
theorem solution_moment_corollary (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2)
    {δ : GaussianDivergence W} {f : SquareIntegrableField P} (hf : IsSkorokhodSolutionOn ⊤ W δ f) :
    ∃ G : ℝ, 0 < G ∧ IsVariationalConstant H G ∧ ∀ x : ℝ,
      (∀ p : ℝ, 2 ≤ p → Tendsto
        (fun t => f.logMoment x p t / t ^ ((2*H+2)/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * (p-1)^(1/(2*H+1))))) ∧
      (∀ t : ℝ, 0 < t → Tendsto
        (fun p => f.logMoment x p t / (p-1)^(1/(2*H+1))) atTop
        (𝓝 (leadingConstant H G * t^((2*H+2)/(2*H+1))))) :=
  corollary_of_exactMoments hlo (momentTheoremFor W hlo hhi _ _ hf)

end WXZ
