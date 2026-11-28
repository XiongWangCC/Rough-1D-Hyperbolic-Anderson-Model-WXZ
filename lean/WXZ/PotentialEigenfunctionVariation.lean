import WXZ.PotentialSpectralValue
import Mathlib.Algebra.QuadraticDiscriminant

/-! The first variation of the actual potential Rayleigh quotient on weak Sobolev profiles. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace WXZ

abbrev HasProfileDerivative (u d : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u x * deriv φ x) = -(∫ x, d x * φ x)

theorem HasProfileDerivative.smul {u d : Lp ℝ 2 (volume : Measure ℝ)}
    (h : HasProfileDerivative u d) (a : ℝ) : HasProfileDerivative (a • u) (a • d) := by
  intro φ hφ hc
  have e (v : Lp ℝ 2 (volume : Measure ℝ)) (w : ℝ → ℝ) :
      (∫ x, (a • v : Lp ℝ 2 volume) x * w x) = a * ∫ x, v x * w x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a v] with x hx
    change (a • v : Lp ℝ 2 volume) x = a * v x at hx
    rw [hx, mul_assoc]
  rw [e,e,h φ hφ hc,mul_neg]

theorem HasProfileDerivative.add {u d v e : Lp ℝ 2 (volume : Measure ℝ)}
    (h : HasProfileDerivative u d) (h' : HasProfileDerivative v e) :
    HasProfileDerivative (u+v) (d+e) := by
  intro φ hφ hc
  have pair (f k : Lp ℝ 2 (volume : Measure ℝ)) {w : ℝ → ℝ} (hw : MemLp w 2 volume) :
      (∫ x, (f+k) x * w x) = (∫ x, f x * w x) + ∫ x, k x * w x := by
    have hf : Integrable (fun x => f x * w x) := (Lp.memLp f).integrable_mul hw
    have hk : Integrable (fun x => k x * w x) := (Lp.memLp k).integrable_mul hw
    rw [← integral_add hf hk]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f k] with x hx
    change (f+k) x = f x + k x at hx
    rw [hx,add_mul]
  rw [pair u v ((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv),
    pair d e (hφ.continuous.memLp_of_hasCompactSupport hc), h φ hφ hc, h' φ hφ hc, neg_add]

/-- No normalization or sign condition on the test profile is needed for the quadratic bound. -/
theorem potentialEnergy_le_spectralValue_mul_norm_sq (V : SchwartzMap ℝ ℝ)
    (u d : Lp ℝ 2 (volume : Measure ℝ)) (h : HasProfileDerivative u d) :
    (∫ x, V x * (u x)^2) - ‖d‖^2 ≤ potentialSpectralValue V * ‖u‖^2 := by
  by_cases hz : u = 0
  · subst u
    simp
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hz
  let a := ‖u‖⁻¹
  have ha : 0 < a := inv_pos.mpr hn
  let p : UnitProfile := ⟨a • u, a • d, by
    rw [norm_smul, Real.norm_of_nonneg ha.le]; exact inv_mul_cancel₀ hn.ne', h.smul a⟩
  have hb := potentialProfileValue_le_spectralValue V.continuous.aestronglyMeasurable
    (.of_forall (SchwartzMap.norm_le_seminorm ℝ V)) p
  have hi : (∫ x, V x * (p.g x)^2) = a^2 * ∫ x, V x * (u x)^2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a u] with x hx
    change (a • u : Lp ℝ 2 volume) x = a * u x at hx
    change V x * ((a • u : Lp ℝ 2 volume) x)^2 = _
    rw [hx]; ring
  change (∫ x, V x * (p.g x)^2) - ‖a • d‖^2 ≤ _ at hb
  rw [hi,norm_smul, Real.norm_of_nonneg ha.le, mul_pow, ← mul_sub] at hb
  have hc : a^2 * ‖u‖^2 = 1 := by rw [← mul_pow]; simp [a, hn.ne']
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖u‖)
  simpa only [mul_right_comm (a^2), hc, one_mul] using hb'

private theorem squareForm_expand (V : SchwartzMap ℝ ℝ) (u v : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) :
    (∫ x, V x * ((u+a • v) x)^2) = (∫ x, V x * (u x)^2) +
      2*a * (∫ x, V x * (u x * v x)) + a^2 * ∫ x, V x * (v x)^2 := by
  have pair (f k : Lp ℝ 2 (volume : Measure ℝ)) : Integrable (fun x => V x * (f x * k x)) :=
    ((Lp.memLp f).integrable_mul (Lp.memLp k)).bdd_mul V.continuous.aestronglyMeasurable
      (.of_forall (SchwartzMap.norm_le_seminorm ℝ V))
  have sqint (f : Lp ℝ 2 (volume : Measure ℝ)) : Integrable (fun x => V x * (f x)^2) := by
    simpa only [sq] using pair f f
  have hi : Integrable (fun x => V x * (u x)^2 + 2*a * (V x * (u x * v x))) :=
    (sqint u).add ((pair u v).const_mul (2*a))
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (sqint u) ((pair u v).const_mul (2*a)),
      ← integral_add hi ((sqint v).const_mul (a^2))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u (a • v), Lp.coeFn_smul a v] with x hx hy
  change (u+a • v) x = u x + (a • v : Lp ℝ 2 volume) x at hx
  change (a • v : Lp ℝ 2 volume) x = a * v x at hy
  rw [hx,hy]
  ring

/-- At a maximizing profile, the Rayleigh form vanishes against every weak Sobolev variation. -/
theorem potentialMaximizer_stationary (V : SchwartzMap ℝ ℝ) (g : UnitProfile)
    (hg : potentialProfileValue V g = potentialSpectralValue V)
    (v e : Lp ℝ 2 (volume : Measure ℝ)) (hv : HasProfileDerivative v e) :
    (∫ x, V x * (g.g x * v x)) - inner ℝ g.dg e =
      potentialSpectralValue V * inner ℝ g.g v := by
  let L := potentialSpectralValue V
  let A := (∫ x, V x * (v x)^2) - ‖e‖^2 - L * ‖v‖^2
  let B := (∫ x, V x * (g.g x * v x)) - inner ℝ g.dg e - L * inner ℝ g.g v
  have he (u w : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) :
      ‖u + a • w‖^2 = ‖u‖^2 + 2*a*inner ℝ u w + a^2 * ‖w‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hpoly (a : ℝ) : A * (a*a) + (2*B)*a + 0 ≤ 0 := by
    have h := potentialEnergy_le_spectralValue_mul_norm_sq V _ _
      (HasProfileDerivative.add g.weak_derivative (hv.smul a))
    rw [squareForm_expand,he,he,g.normalized] at h
    change (∫ x, V x * (g.g x)^2) - ‖g.dg‖^2 = L at hg
    dsimp [A,B]
    dsimp only [L] at hg ⊢
    nlinarith only [h,hg]
  have hd := discrim_le_zero_of_nonpos hpoly
  simp only [discrim, mul_zero, sub_zero] at hd
  have hz : B = 0 := by nlinarith [sq_nonneg B]
  exact sub_eq_zero.mp hz

/-- Euler–Lagrange in distributional form: the derivative g′ has weak derivative (Λ−V)g. -/
theorem potentialMaximizer_weak_eigenfunction (V : SchwartzMap ℝ ℝ) (g : UnitProfile)
    (hg : potentialProfileValue V g = potentialSpectralValue V)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, g.dg x * deriv φ x) = -(∫ x, ((potentialSpectralValue V - V x) * g.g x) * φ x) := by
  have hm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd : MemLp (deriv φ) 2 volume := (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  let f := hm.toLp φ
  let d := hd.toLp (deriv φ)
  have hw : HasProfileDerivative f d := by
    intro ψ hψ hψc
    have hψm : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
    have hψd : MemLp (deriv ψ) 2 volume := (hψ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hψc.deriv
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hψ.differentiable (by simp) x).hasDerivAt)
      (hm.integrable_mul hψd) (hd.integrable_mul hψm) (hm.integrable_mul hψm)
    calc
      _ = ∫ x, φ x * deriv ψ x := integral_congr_ae (hm.coeFn_toLp.mono fun x hx =>
        congrArg (· * deriv ψ x) hx)
      _ = _ := h
      _ = _ := congrArg Neg.neg (integral_congr_ae (hd.coeFn_toLp.symm.mono fun x hx =>
        congrArg (· * ψ x) hx))
  have hs := potentialMaximizer_stationary V g hg f d hw
  have he (u v : Lp ℝ 2 (volume : Measure ℝ)) {w : ℝ → ℝ} (hw : ⇑v =ᵐ[volume] w) :
      inner ℝ u v = ∫ x, u x * w x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    simp [hx,mul_comm]
  rw [he _ _ hd.coeFn_toLp, he _ _ hm.coeFn_toLp] at hs
  have hf : (∫ x, V x * (g.g x * f x)) = ∫ x, V x * (g.g x * φ x) :=
    integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (fun z => V x * (g.g x * z)) hx)
  rw [hf] at hs
  have hi : Integrable (fun x => g.g x * φ x) := (Lp.memLp g.g).integrable_mul hm
  have hi' : Integrable (fun x => V x * (g.g x * φ x)) :=
    hi.bdd_mul V.continuous.aestronglyMeasurable (.of_forall (SchwartzMap.norm_le_seminorm ℝ V))
  have hx (x : ℝ) : ((potentialSpectralValue V - V x) * g.g x) * φ x =
      potentialSpectralValue V * (g.g x * φ x) - V x * (g.g x * φ x) := by ring
  simp_rw [hx]
  rw [integral_sub (hi.const_mul _) hi', integral_const_mul]
  linarith

end WXZ
