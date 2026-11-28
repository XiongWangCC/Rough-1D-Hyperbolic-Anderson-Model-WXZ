import WXZ.UnitTestProfile
import WXZ.VariationalDilation
import WXZ.WeakProfileDensity
import Mathlib.MeasureTheory.Function.Holder

/-! The variational quantity Λ(V) in equation `spec_val` and its scaling. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
noncomputable section

namespace WXZ

/-- The potential energy minus the Dirichlet energy of a normalized real profile. -/
def potentialProfileValue (V : ℝ → ℝ) (g : UnitProfile) : ℝ :=
  (∫ x, V x * (g.g x)^2) - ‖g.dg‖^2

/-- The variational spectral value Λ(V) of the paper, taken over the full weak Sobolev domain. -/
def potentialSpectralValue (V : ℝ → ℝ) : ℝ := sSup (range (potentialProfileValue V))

theorem UnitProfile.integral_sq_eq_one (g : UnitProfile) : (∫ x, (g.g x)^2) = 1 := by
  have h := real_inner_self_eq_norm_sq g.g
  simpa only [L2.inner_def, Real.inner_apply, g.normalized, pow_two, one_mul] using h

/-- Every potential-energy integral in the supremum exists for an essentially bounded potential. -/
theorem UnitProfile.integrable_potential_sq (g : UnitProfile) {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) :
    Integrable (fun x => V x * (g.g x)^2) volume :=
  (Lp.memLp g.g).integrable_sq.bdd_mul hm hM

/-- A common essential bound for the potential is also an upper bound for every profile payoff. -/
theorem potentialProfileValue_le_bound {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) (g : UnitProfile) :
    potentialProfileValue V g ≤ M := by
  have h : (∫ x, V x * (g.g x)^2) ≤ ∫ x, M * (g.g x)^2 := by
    apply integral_mono_ae (g.integrable_potential_sq hm hM) ((Lp.memLp g.g).integrable_sq.const_mul M)
    filter_upwards [hM] with x hx
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (sq_nonneg _)
  rw [integral_const_mul, g.integral_sq_eq_one, mul_one] at h
  exact (sub_le_self _ (sq_nonneg _)).trans h

private theorem profileRange_nonempty (V : ℝ → ℝ) : (range (potentialProfileValue V)).Nonempty :=
  ⟨_, ⟨unitProfile_nonempty.some, rfl⟩⟩

/-- Λ(V) is a genuine finite least upper bound for every essentially bounded measurable potential. -/
theorem potentialSpectralValue_isLUB {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) :
    IsLUB (range (potentialProfileValue V)) (potentialSpectralValue V) := by
  refine isLUB_csSup (profileRange_nonempty V) ?_
  exact ⟨M, by rintro _ ⟨g,rfl⟩; exact potentialProfileValue_le_bound hm hM g⟩

theorem potentialProfileValue_le_spectralValue {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) (g : UnitProfile) :
    potentialProfileValue V g ≤ potentialSpectralValue V :=
  (potentialSpectralValue_isLUB hm hM).1 (mem_range_self g)

theorem potentialSpectralValue_le_bound {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) :
    potentialSpectralValue V ≤ M := by
  apply (potentialSpectralValue_isLUB hm hM).2
  rintro _ ⟨g,rfl⟩
  exact potentialProfileValue_le_bound hm hM g

/-- A strictly positive spectral value is witnessed by a single normalized weak profile. -/
theorem potentialSpectralValue_pos_iff {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) :
    0 < potentialSpectralValue V ↔ ∃ g : UnitProfile, 0 < potentialProfileValue V g := by
  constructor
  · intro h
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := exists_lt_of_lt_csSup (profileRange_nonempty V) h
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact hg.trans_le (potentialProfileValue_le_spectralValue hm hM g)

/-- Simultaneously scaling the potential and the profile multiplies both energies by `a²`. -/
theorem potentialProfileValue_dilate (V : ℝ → ℝ) (g : UnitProfile) {a : ℝ} (ha : 0 < a) :
    potentialProfileValue (fun x => a^2 * V (a*x)) (g.dilate ha) = a^2 * potentialProfileValue V g := by
  have hi : (∫ x, (a^2 * V (a*x)) * ((g.dilate ha).g x)^2) =
      (a^2 * a) * ∫ x, V (a*x) * (g.g (a*x))^2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [g.dilate_g_ae ha] with x hx
    rw [hx, mul_pow, Real.sq_sqrt ha.le]
    ring
  unfold potentialProfileValue
  rw [hi, g.dilate_dg_norm_sq ha,
    Measure.integral_comp_mul_left (fun x => V x * (g.g x)^2) a,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  field_simp

/-- Dilation is onto on the normalized domain, giving the exact scaling of Λ. -/
theorem potentialSpectralValue_dilate {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) {a : ℝ} (ha : 0 < a) :
    potentialSpectralValue (fun x => a^2 * V (a*x)) = a^2 * potentialSpectralValue V := by
  let U (x : ℝ) := a^2 * V (a*x)
  have hRange : range (potentialProfileValue U) = (fun z => a^2*z) '' range (potentialProfileValue V) := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨g,rfl⟩ := UnitProfile.dilate_surjective ha k
      exact ⟨_, mem_range_self g, (potentialProfileValue_dilate V g ha).symm⟩
    · rintro ⟨_, ⟨g,rfl⟩, rfl⟩
      exact ⟨g.dilate ha, potentialProfileValue_dilate V g ha⟩
  change sSup (range (potentialProfileValue U)) = _
  apply IsLUB.csSup_eq _ (profileRange_nonempty U)
  rw [hRange]
  exact (potentialSpectralValue_isLUB hm hM).mul_left (sq_nonneg a)

/-- The potential-energy quadratic form is continuous in the ambient `L²` norm. -/
theorem continuous_potentialEnergy {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) :
    Continuous (fun u : Lp ℝ 2 (volume : Measure ℝ) => ∫ x, V x * (u x)^2) := by
  have hV : MemLp V ∞ volume := memLp_top_of_bound hm M hM
  let B := ContinuousLinearMap.mul ℝ ℝ
  let T := B.holderL (volume : Measure ℝ) ∞ 2 2 (hV.toLp V)
  have he (u : Lp ℝ 2 (volume : Measure ℝ)) : inner ℝ (T u) u = ∫ x, V x * (u x)^2 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [B.coeFn_holder (r := 2) (hV.toLp V) u, hV.coeFn_toLp] with x hx hx'
    change (T u) x = (hV.toLp V) x * u x at hx
    rw [Real.inner_apply, hx, hx']
    ring
  simpa only [← he] using! (T.continuous.inner continuous_id)

/-- A positive value of Λ(V) is already witnessed by a smooth, compactly supported, normalized
test profile. -/
theorem exists_compact_test_of_potentialSpectralValue_pos {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M)
    (hpos : 0 < potentialSpectralValue V) :
    ∃ (k : UnitProfile) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      k.g =ᵐ[volume] φ ∧ k.dg =ᵐ[volume] deriv φ ∧ 0 < potentialProfileValue V k := by
  obtain ⟨g, hg⟩ := (potentialSpectralValue_pos_iff hm hM).mp hpos
  obtain ⟨φ, hφ, hgφ, hdφ⟩ := weakH1_testApprox_real g.g g.dg g.weak_derivative
  have hf (n : ℕ) : MemLp (φ n) 2 volume := (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2
  have hd (n : ℕ) : MemLp (deriv (φ n)) 2 volume :=
    ((hφ n).1.continuous_deriv (by simp)).memLp_of_hasCompactSupport (hφ n).2.deriv
  let G (n : ℕ) := (hf n).toLp (φ n)
  let D (n : ℕ) := (hd n).toLp (deriv (φ n))
  have hg' : Tendsto G atTop (𝓝 g.g) := by
    simpa only [Lp.toLp_coeFn] using! (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ (Lp.memLp g.g)).mpr hgφ
  have hd' : Tendsto D atTop (𝓝 g.dg) := by
    simpa only [Lp.toLp_coeFn] using! (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hd _ (Lp.memLp g.dg)).mpr hdφ
  have hlim := ((continuous_potentialEnergy hm hM).continuousAt.tendsto.comp hg').sub (hd'.norm.pow 2)
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hg).exists
  change 0 < (∫ x, V x * (G n x)^2) - ‖D n‖^2 at hn
  have hnonzero : ∃ x, φ n x ≠ 0 := by
    by_contra! hz
    have hz' : G n = 0 := by
      apply Lp.ext
      filter_upwards [(hf n).coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with x hx hx'
      exact hx.trans ((hz x).trans hx'.symm)
    have he : (∫ x, V x * (G n x)^2) = 0 := by
      rw [hz']
      exact integral_eq_zero_of_ae <| (Lp.coeFn_zero ℝ 2 volume).mono fun _ _ => by simp
    linarith [sq_nonneg ‖D n‖]
  obtain ⟨k, c, hc, hk, hkd⟩ := exists_unitProfile_of_compact_test (hφ n).1 (hφ n).2 hnonzero
  refine ⟨k, fun x => c * φ n x, contDiff_const.mul (hφ n).1, (hφ n).2.mul_left, hk, ?_, ?_⟩
  · filter_upwards [hkd] with x hx
    rw [hx, deriv_const_mul _ ((hφ n).1.differentiable (by simp) x)]
  · have he : (∫ x, V x * (k.g x)^2) = c^2 * ∫ x, V x * (G n x)^2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hk, (hf n).coeFn_toLp] with x hx hy
      change G n x = _ at hy
      rw [hx, hy]
      ring
    have hdEq : k.dg = c • D n := by
      apply Lp.ext
      filter_upwards [hkd, Lp.coeFn_smul c (D n), (hd n).coeFn_toLp] with x hx hy hz
      change D n x = _ at hz
      rw [hx, hy, Pi.smul_apply, smul_eq_mul, hz]
    unfold potentialProfileValue
    rw [he, hdEq, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, ← mul_sub]
    exact mul_pos (sq_pos_of_pos hc) hn

end WXZ
