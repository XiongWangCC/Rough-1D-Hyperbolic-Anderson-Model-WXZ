import WXZ.SingleOrbitGenerator

/-! A finite upper bound on the single-orbit local generator gives a sharp
quadratic inequality for distributional derivatives of the probability. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace WXZ.Occupation
open BrownianModel

/-- The score inequality uses the full compact smooth test class. Its sharp
constant corresponds to half the Dirichlet energy of the square root. -/
def HasScoreBound (μ : ProbabilityMeasure ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
    (∫ x, deriv q x ∂(μ : Measure ℝ))^2 ≤ 8*b*∫ x, (q x)^2 ∂(μ : Measure ℝ)

private theorem deriv_exp_generator {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    generatorPotential (fun t => Real.exp (g t)) x = -(deriv (deriv g) x + (deriv g x)^2)/2 := by
  have hd := hg.differentiable (by simp)
  have hdd := (contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp)
  have he : deriv (fun t => Real.exp (g t)) = fun t => Real.exp (g t)*deriv g t :=
    funext fun t => (hd t).hasDerivAt.exp.deriv
  have he' := ((hd x).hasDerivAt.exp.mul (hdd x).hasDerivAt).deriv
  simp only [generatorPotential,iteratedDeriv_succ,iteratedDeriv_zero,he]
  simp only [Pi.mul_def] at he'
  rw [he']
  field_simp [Real.exp_ne_zero]; ring

private theorem compact_log_bound (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ¬ HasLocalGenerator (occupationPoint μ) b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (hpos : ∀ x, 0 ≤ g x) :
    (∫ x, -(deriv (deriv g) x+(deriv g x)^2)/2 ∂(μ : Measure ℝ)) ≤ b := by
  let v := fun x => Real.exp (g x)-1
  have hv : ContDiff ℝ 3 v := (hg.exp.sub contDiff_const).of_le (by simp)
  have hc : HasCompactSupport v := hs.comp_left (g := fun u => Real.exp u-1) (by simp)
  have hp (x) : 0 ≤ v x := sub_nonneg.mpr (Real.one_le_exp (hpos x))
  have he : (fun x => 1+v x) = fun x => Real.exp (g x) := by funext x; dsimp [v]; ring
  by_contra! hn
  apply hb (localGenerator_of_strict_integral hv hc hp μ _)
  rw [he]
  simpa only [deriv_exp_generator hg] using hn

/-- Removing the large spatial cutoff permits a bounded smooth logarithm with
bounded first and second derivatives. -/
theorem bounded_log_generator (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ¬ HasLocalGenerator (occupationPoint μ) b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 ≤ g x)
    (hB : ∃ B : ℝ, ∀ x, |g x| ≤ B ∧ |deriv g x| ≤ B ∧ |deriv (deriv g) x| ≤ B) :
    (∫ x, -(deriv (deriv g) x+(deriv g x)^2)/2 ∂(μ : Measure ℝ)) ≤ b := by
  let χ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχ' := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ'' := (contDiff_infty_iff_deriv.mp hχ').2
  obtain ⟨A,hA⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous hχ'.continuous
  obtain ⟨D,hD⟩ := χ.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hχ''.continuous
  obtain ⟨B,hB⟩ := hB
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have der (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (x : ℝ) := (hw.differentiable (by simp) x).hasDerivAt
  let u := fun (r x : ℝ) => χ (r*x)*g x
  let d := fun (r x : ℝ) => deriv χ (r*x)*r*g x+χ (r*x)*deriv g x
  let dd := fun (r x : ℝ) => deriv (deriv χ) (r*x)*r*r*g x+
    2*(deriv χ (r*x)*r*deriv g x)+χ (r*x)*deriv (deriv g) x
  have chain (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (r x : ℝ) :
      HasDerivAt (fun t => w (r*t)) (deriv w (r*x)*r) x := by
    simpa [Function.comp_def] using (der w hw (r*x)).comp x ((hasDerivAt_id x).const_mul r)
  have hd (r) : deriv (u r) = d r := funext fun x => ((chain _ hχ r x).mul (der g hg x)).deriv
  have hdd (r) : deriv (d r) = dd r := by
    funext x
    have h := (((chain _ hχ' r x).mul_const r).mul (der g hg x)).add ((chain _ hχ r x).mul (der _ hg' x))
    exact h.deriv.trans (by dsimp [dd]; ring)
  let r := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n) : |r n| ≤ 1 := by rw [abs_of_pos (hr _)]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let Z := fun (s x : ℝ) => -(dd s x+(d s x)^2)/2
  have hZ (s : ℝ) : Continuous (Z s) := by
    dsimp [Z,dd,d]
    fun_prop (disch := assumption)
  have hcost (n : ℕ) : (∫ x, Z (r n) x ∂(μ : Measure ℝ)) ≤ b := by
    have hs : ContDiff ℝ ∞ (u (r n)) := (hχ.comp (contDiff_const.mul contDiff_id)).mul hg
    have hsc : HasCompactSupport (fun x => χ (r n*x)) :=
      χ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ (hr n).ne')
    simpa only [hd,hdd,Z] using compact_log_bound μ hb hs hsc.mul_right (fun x => mul_nonneg χ.nonneg (hp x))
  have hZb (n x) : ‖Z (r n) x‖ ≤ (D*B+2*(A*B)+B+(A*B+B)^2)/2 := by
    have hχb : |χ (r n*x)| ≤ 1 := (abs_of_nonneg χ.nonneg).trans_le χ.le_one
    have ha : |deriv χ (r n*x)*r n| ≤ A := (abs_mul ..).trans_le
      ((mul_le_of_le_one_right (abs_nonneg _) (hr1 n)).trans (hA _))
    have hd2 : |deriv (deriv χ) (r n*x)*r n*r n| ≤ D := by
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hr1 n)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hr1 n)).trans (hD _))
    have hb₀ : 0 ≤ B := (abs_nonneg _).trans (hB x).1
    have hm {t v M : ℝ} (ht : |t| ≤ M) (hv : |v| ≤ B) : |t*v| ≤ M*B := by
      rw [abs_mul]; exact mul_le_mul ht hv (abs_nonneg _) ((abs_nonneg _).trans ht)
    have hu₁ : |d (r n) x| ≤ A*B+B := by
      simpa [d] using (abs_add_le _ _).trans (add_le_add (hm ha (hB x).1) (hm hχb (hB x).2.1))
    have hu₂ : |dd (r n) x| ≤ D*B+2*(A*B)+B := by
      have h2 := abs_add_le (deriv (deriv χ) (r n*x)*r n*r n*g x) (2*(deriv χ (r n*x)*r n*deriv g x))
      have hterm : |2*(deriv χ (r n*x)*r n*deriv g x)| ≤ 2*(A*B) := by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left (hm ha (hB x).2.1) (by norm_num)
      exact (abs_add_le _ _).trans (add_le_add (h2.trans (add_le_add (hm hd2 (hB x).1) hterm))
        (by simpa using hm hχb (hB x).2.2))
    dsimp only [Z]
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (abs_add_le ..).trans (add_le_add hu₂ (by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hu₁ 2))
  have hlimZ (x : ℝ) : Tendsto (fun n => Z (r n) x) atTop (𝓝 (-(deriv (deriv g) x+(deriv g x)^2)/2)) := by
    have hc : Continuous (fun s => Z s x) := by dsimp [Z,dd,d]; fun_prop (disch := assumption)
    have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
    simpa [Function.comp_def,Z,dd,d,hχ0] using (hc.tendsto 0).comp hlim
  exact le_of_tendsto ((tendsto_integral_of_dominated_convergence _ (fun n => (hZ _).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (hZb n)) (.of_forall hlimZ))) (.of_forall hcost)

/-- Compact test derivatives are bounded on L²(μ) when the local threshold is
unattained. The discriminant gives the constant 8 even at zero test norm. -/
theorem score_bound_of_no_local (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ¬ HasLocalGenerator (occupationPoint μ) b) : HasScoreBound μ b := by
  refine ⟨le_of_not_gt (fun h => hb (hasLocalGenerator_nonpositive _ h.le)),fun q hq hs => ?_⟩
  let F := fun x : ℝ => ∫ u in (0:ℝ)..x, q u
  have hF (x) : HasDerivAt F (q x) x := intervalIntegral.integral_hasDerivAt_right
    (hq.continuous.intervalIntegrable _ _) hq.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt
  have hFd : deriv F = q := funext fun x => (hF x).deriv
  have hFc : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr ⟨fun x => (hF x).differentiableAt,hFd ▸ hq⟩
  let M := ∫ x, ‖q x‖
  have hFb (x) : |F x| ≤ M := intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral (hq.continuous.integrable_of_hasCompactSupport hs).norm (.of_forall fun _ => norm_nonneg _))
  have hq' := (contDiff_infty_iff_deriv.mp hq).2
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuous hq.continuous
  obtain ⟨D,hD⟩ := hs.deriv.exists_bound_of_continuous hq'.continuous
  let I := ∫ x, (q x)^2 ∂(μ : Measure ℝ)
  let J := ∫ x, deriv q x ∂(μ : Measure ℝ)
  suffices h : ∀ t : ℝ, 0 ≤ I*(t*t)+J*t+2*b by
    change J^2 ≤ 8*b*I
    have hd := discrim_le_zero h
    unfold discrim at hd; nlinarith only [hd]
  intro t
  let g := fun x => |t| * M+t*F x
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hFc)
  have ht (x) : |t*F x| ≤ |t| * M := (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hFb x) (abs_nonneg _))
  have hgp (x) : 0 ≤ g x := by dsimp [g]; linarith [(abs_le.mp (ht x)).1]
  have hd : deriv g = fun x => t*q x := funext fun x => ((hF x).const_mul t |>.const_add _).deriv
  have hdd : deriv (deriv g) = fun x => t*deriv q x := by
    rw [hd]; exact funext fun x => (((hq.differentiable (by simp) x).hasDerivAt).const_mul t).deriv
  have h0 : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have ha := (norm_nonneg _).trans (hA 0)
  have hd₀ := (norm_nonneg _).trans (hD 0)
  have hh := bounded_log_generator μ hb hg hgp (by
    refine ⟨2*(|t| * M)+|t| * A+|t| * D,fun x => ?_⟩
    rw [hdd,hd]
    have hx := (abs_le.mp (ht x)).2
    have hta := mul_le_mul_of_nonneg_left (hA x) (abs_nonneg t)
    have htd := mul_le_mul_of_nonneg_left (hD x) (abs_nonneg t)
    simp only [Real.norm_eq_abs] at hta htd
    rw [abs_of_nonneg (hgp x),abs_mul,abs_mul]
    have hM₀ := mul_nonneg (abs_nonneg t) h0
    have hA₀ := mul_nonneg (abs_nonneg t) ha
    have hD₀ := mul_nonneg (abs_nonneg t) hd₀
    dsimp [g]; exact ⟨by linarith,by linarith,by linarith⟩)
  have hI : Integrable (fun x => (q x)^2) (μ : Measure ℝ) :=
    (hq.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using (show HasCompactSupport (q*q) from hs.mul_right))
  have hJ := hq'.continuous.integrable_of_hasCompactSupport (μ := (μ : Measure ℝ)) hs.deriv
  simp_rw [hdd,hd,mul_pow] at hh
  rw [integral_div,integral_neg,integral_add (hJ.const_mul t) (hI.const_mul (t^2)),
    integral_const_mul,integral_const_mul] at hh
  dsimp [I,J]; linarith only [hh]

end WXZ.Occupation
