import WXZ.OccupationAnchorMoments
import WXZ.SmoothGeneratorRecovery

/-! Open-neighborhood generator tests for smooth square densities and for every
probability with a positive atom, including measures with a diffuse remainder. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WXZ.Occupation
open BrownianModel

theorem localGenerator_smooth_square {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hc : HasCompactSupport g) (hp : ∀ x, 0 ≤ g x) (μ : ProbabilityMeasure ℝ)
    (hμ : (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (g x ^ 2)))
    {z : ℝ} (hz : z < (∫ x, (deriv g x)^2)/2) : HasLocalGenerator (occupationPoint μ) z := by
  let b := (∫ x, (deriv g x)^2)/2-z
  let K := ∫ x, |iteratedDeriv 2 g x|
  have hb : 0 < b := sub_pos.mpr hz
  have hK : 0 ≤ K := integral_nonneg fun _ => abs_nonneg _
  let n := (K+1)/b
  have hn : 0 < n := by dsimp [n]; positivity
  have hn' : b*n = K+1 := by dsimp [n]; field_simp
  have herr : K/(2*n) < b := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hh := (abs_le.mp (smooth_generator_recovery hg hc hp hn)).1
  apply localGenerator_of_strict_integral (v := fun x => n*g x) (contDiff_const.mul hg)
    hc.mul_left (fun x => mul_nonneg hn.le (hp x)) μ
  rw [hμ,integral_withDensity_eq_integral_toReal_smul
    (hg.continuous.measurable.pow_const 2).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  dsimp only [K,b] at herr
  linarith only [hh,herr]

/-- A compact generator shrunk about an atom retains exactly the atom's
contribution after removal of the quadratic diffusion scaling. -/
theorem shrinking_test_at_atom {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (μ : ProbabilityMeasure ℝ) (u : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (n*(x-u)) ∂(μ : Measure ℝ)) atTop
      (𝓝 ((μ : Measure ℝ).real {u} * f 0)) := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  let F := fun (n : ℕ) (x : ℝ) => f (n*(x-u))
  have hh : ∀ x : ℝ, Tendsto (fun n => F n x) atTop
      (𝓝 (({u}:Set ℝ).indicator (fun _ => f 0) x)) := by
    intro x
    by_cases hx : x = u
    · simp [hx,F]
    · rw [indicator_of_notMem (show x ∉ ({u}:Set ℝ) from hx)]
      rcases lt_or_gt_of_ne hx with h|h
      · exact (hs.is_zero_at_infty.mono_left atBot_le_cocompact).comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr h))
      · exact (hs.is_zero_at_infty.mono_left atTop_le_cocompact).comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h))
  have h := tendsto_integral_of_dominated_convergence (F := F) (μ := (μ : Measure ℝ)) (fun _ => M)
    (fun n => (hf.comp (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun x => hM ((n:ℝ)*(x-u))) (.of_forall hh)
  simpa only [F,integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul] using h

/-- Any strictly positive point mass forces infinite local cost, even with
an arbitrary residual measure. -/
theorem localGenerator_of_atom (μ : ProbabilityMeasure ℝ) (u : ℝ) (hm : 0 < (μ : Measure ℝ).real {u})
    (z : ℝ) : HasLocalGenerator (occupationPoint μ) z := by
  obtain ⟨v,hv,hs,hp,hpos⟩ := exists_generator_at_zero 0
  let V := generatorPotential (fun x => 1+v x)
  let c := (μ : Measure ℝ).real {u} * V 0
  have hc : 0 < c := mul_pos hm hpos
  have hlim := shrinking_test_at_atom (show Continuous V from (generatorPairFunction hv hs hp).continuous)
    (generator_compact hs) μ u
  have hsmall := hlim.eventually_const_lt (show c/2 < c by linarith)
  have hlarge : ∀ᶠ n : ℕ in atTop, z < (n:ℝ)^2*(c/2) := by
    exact ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
      |>.atTop_mul_const (by linarith : 0 < c/2)).eventually_gt_atTop z
  obtain ⟨n,hn,hn',hn0⟩ := (hsmall.and (hlarge.and (eventually_gt_atTop (0:ℕ)))).exists
  have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-u)).trans (Homeomorph.mulLeft₀ (n:ℝ) hnpos.ne')
  let w := fun x : ℝ => v ((n:ℝ)*(x-u))
  have hw : ContDiff ℝ 3 w := hv.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have he : w = v ∘ e := by funext x; change v (_*(x-u)) = v (_*(x + -u)); rw [sub_eq_add_neg]; rfl
  apply localGenerator_of_strict_integral hw (he ▸ hs.comp_homeomorph e) (fun _ => hp _) μ
  have hid (x : ℝ) : generatorPotential (fun y => 1+w y) x = (n:ℝ)^2*V ((n:ℝ)*(x-u)) := by
    have h2 : iteratedDeriv 2 w x = (n:ℝ)^2 * iteratedDeriv 2 v ((n:ℝ)*(x-u)) := by
      change iteratedDeriv 2 (fun y => (fun t => v ((n:ℝ)*t)) (y-u)) x = _
      exact (congrFun (iteratedDeriv_comp_sub_const (f := fun t => v ((n:ℝ)*t)) (s := u) (n := 2)) x).trans
        (congrFun (iteratedDeriv_comp_const_mul (n := 2) (hv.of_le (by norm_num)) (n:ℝ)) (x-u))
    simp only [generatorPotential,V,iteratedDeriv_const_add (by decide : 0 < 2),h2,w]
    ring
  simp_rw [hid,integral_const_mul]
  exact hn'.trans (mul_lt_mul_of_pos_left hn (pow_pos hnpos 2))

end WXZ.Occupation
