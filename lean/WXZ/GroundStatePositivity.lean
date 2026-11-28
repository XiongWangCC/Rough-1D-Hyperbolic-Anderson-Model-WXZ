import WXZ.GroundStateDecay
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Strict positivity of a nonnegative nonzero solution of the potential eigenvalue equation. -/

noncomputable section
open Filter
namespace WXZ

private theorem energy_factor_deriv (a x : ℝ) :
    HasDerivAt (fun y => Real.exp (a*y)) (Real.exp (a*x)*a) x := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul a).exp)

/-- A solution of a bounded-coefficient linear second-order equation vanishes everywhere
if its value and first derivative vanish at a point. -/
theorem potentialODE_zero_of_zero_data {u q : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {C : ℝ} (hq : ∀ x, |1 + q x| ≤ C)
    (hODE : ∀ x, deriv (deriv u) x = q x * u x) {a : ℝ}
    (hzero : u a = 0) (hflat : deriv u a = 0) : ∀ x, u x = 0 := by
  let E x := u x ^ 2 + deriv u x ^ 2
  let dE x := 2 * (1 + q x) * u x * deriv u x
  have he (x : ℝ) : HasDerivAt E (dE x) x := by
    have h₁ := (hu.differentiable (by norm_num) x).hasDerivAt
    have h₂ := ((show ContDiff ℝ 1 (deriv u) from hu.deriv').differentiable one_ne_zero x).hasDerivAt
    convert (h₁.pow 2).add (h₂.pow 2) using 1
    dsimp [dE]
    rw [hODE]
    ring
  have hbound (x : ℝ) : |dE x| ≤ C * E x := by
    have hprod : 2 * |u x| * |deriv u x| ≤ E x := by
      dsimp [E]
      nlinarith [sq_nonneg (|u x| - |deriv u x|), sq_abs (u x), sq_abs (deriv u x)]
    calc
      |dE x| = |1 + q x| * (2 * |u x| * |deriv u x|) := by
        dsimp [dE]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        ring
      _ ≤ C * E x := mul_le_mul (hq x) hprod (by positivity) ((abs_nonneg _).trans (hq x))
  let F (c x : ℝ) := Real.exp (c*x) * E x
  have hF (c x : ℝ) : HasDerivAt (F c) (Real.exp (c*x) * (c*E x + dE x)) x := by
    convert (energy_factor_deriv c x).mul (he x) using 1
    ring
  have hdown : Antitone (F (-C)) := antitone_of_deriv_nonpos
    (fun x => (hF _ x).differentiableAt) fun x => by
      rw [(hF _ x).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [(le_abs_self _).trans (hbound x)]
  have hup : Monotone (F C) := monotone_of_deriv_nonneg
    (fun x => (hF _ x).differentiableAt) fun x => by
      rw [(hF _ x).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      linarith [(neg_le_abs _).trans (hbound x)]
  have ha (c : ℝ) : F c a = 0 := by simp [F,E,hzero,hflat]
  intro x
  have hEx : E x ≤ 0 := by
    rcases le_total x a with h | h
    · exact nonpos_of_mul_nonpos_right ((hup h).trans_eq (ha C)) (Real.exp_pos _)
    · exact nonpos_of_mul_nonpos_right ((hdown h).trans_eq (ha (-C))) (Real.exp_pos _)
  dsimp [E] at hEx
  nlinarith [sq_nonneg (deriv u x), sq_nonneg (u x)]

/-- A nonnegative nonzero classical eigenfunction for a real Schwartz potential is positive
at every point of the real line. -/
theorem potentialEigenfunction_strictlyPositive (V : SchwartzMap ℝ ℝ) {Λ : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hnon : ∀ x, 0 ≤ u x) (hne : ∃ x, u x ≠ 0)
    (hODE : ∀ x, deriv (deriv u) x = (Λ - V x) * u x) : ∀ x, 0 < u x := by
  intro x
  by_contra! h
  have hx := le_antisymm h (hnon x)
  have hmin : IsLocalMin u x := Filter.Eventually.of_forall fun y => hx ▸ hnon y
  obtain ⟨y, hy⟩ := hne
  apply hy
  apply potentialODE_zero_of_zero_data hu (q := fun z => Λ - V z) (a := x)
    (C := |1 + Λ| + SchwartzMap.seminorm ℝ 0 0 V) _ hODE hx hmin.deriv_eq_zero
  intro z
  calc
    |1 + (Λ - V z)| = |(1 + Λ) - V z| := by congr 1; ring
    _ ≤ |1 + Λ| + |V z| := abs_sub _ _
    _ ≤ |1 + Λ| + _ := add_le_add_right (SchwartzMap.norm_le_seminorm ℝ V z) _

end WXZ
