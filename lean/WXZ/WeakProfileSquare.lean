import WXZ.SobolevProfileBound
import WXZ.WeakProfileDensity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-! The one-dimensional Sobolev estimate and the square's weak derivative for
profiles approximated in the joint L² norm of the profile and its derivative. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
namespace WXZ

private abbrev ProfileL2 := Lp ℝ 2 (volume : Measure ℝ)

private theorem tendsto_profile_classes (g : ProfileL2) {v : ℕ → ℝ → ℝ}
    (hv : ∀ n, MemLp (v n) 2 volume)
    (ht : Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 g) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv _ (Lp.memLp g)).mpr ht
  simpa only [Lp.toLp_coeFn] using h

/-- The squared essential-supremum bound passes to a simultaneous Sobolev approximation. -/
theorem ae_sq_le_of_profile_approx (g d : ProfileL2) (φ : ℕ → ℝ → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n))
    (hg : Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2 volume) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (fun x => deriv (φ n) x - d x) 2 volume) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, |g x| ^ 2 ≤ 2 * ‖g‖ * ‖d‖ := by
  have hφ n := (hs n).1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) (hs n).2
  have hδ n := ((hs n).1.continuous_deriv (by simp)).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (hs n).2.deriv
  have htφ : Tendsto (fun n => lpNorm (φ n) 2 volume) atTop (𝓝 ‖g‖) := by
    simpa only [Lp.norm_toLp, toReal_eLpNorm] using (tendsto_profile_classes g hφ hg).norm
  have htδ : Tendsto (fun n => lpNorm (deriv (φ n)) 2 volume) atTop (𝓝 ‖d‖) := by
    simpa only [Lp.norm_toLp, toReal_eLpNorm] using (tendsto_profile_classes d hδ hd).norm
  obtain ⟨l,hl,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) hg).exists_seq_tendsto_ae
  filter_upwards [ha] with x hx
  apply le_of_tendsto_of_tendsto' (hx.abs.pow 2) (((tendsto_const_nhds.mul htφ).mul htδ).comp hl.tendsto_atTop)
  intro n
  exact sq_abs_le_two_mul_lpNorm_mul_lpNorm_deriv ((hs (l n)).1.of_le (by simp)) (hs (l n)).2 x

/-- Squaring and differentiation of a unit-independent profile give L¹ and L² functions.
The L² bounds retain the Sobolev constant and the separate profile and derivative norms. -/
theorem profileSquare_integrability (g d : ProfileL2)
    (hb : ∀ᵐ x ∂volume, |g x|^2 ≤ 2*‖g‖*‖d‖) :
    Integrable (fun x => g x ^ 2) ∧ Integrable (fun x => 2 * g x * d x) ∧
    MemLp (fun x => g x ^ 2) 2 volume ∧ MemLp (fun x => 2 * g x * d x) 2 volume ∧
    lpNorm (fun x => g x ^ 2) 2 volume ≤ Real.sqrt (2*‖g‖*‖d‖) * ‖g‖ ∧
    lpNorm (fun x => 2 * g x * d x) 2 volume ≤ 2 * Real.sqrt (2*‖g‖*‖d‖) * ‖d‖ := by
  let K := Real.sqrt (2*‖g‖*‖d‖)
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have hsup : ∀ᵐ x ∂volume, ‖g x‖ ≤ K := hb.mono fun x hx => by
    apply le_of_sq_le_sq _ hk
    simpa only [K, Real.sq_sqrt (by positivity : 0 ≤ 2*‖g‖*‖d‖), Real.norm_eq_abs] using hx
  have hprod (B : ℝ) (hB : 0 ≤ B) (v : ℝ → ℝ) (hv : AEStronglyMeasurable v volume)
      (a : ProfileL2) (hle : ∀ᵐ x ∂volume, ‖v x‖ ≤ B * ‖a x‖) :
      MemLp v 2 volume ∧ lpNorm v 2 volume ≤ B * ‖a‖ := by
    have hle' : ∀ᵐ x ∂volume, ‖v x‖ ≤ ‖B • a x‖ := hle.mono fun x hx => by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB] using hx
    have hBa := (Lp.memLp a).const_smul B
    refine ⟨hBa.mono hv hle', ?_⟩
    have hem : eLpNorm v 2 volume ≤ eLpNorm (fun x => B • a x) 2 volume := eLpNorm_mono_ae hv hle'
    have hreal := ENNReal.toReal_mono hBa.eLpNorm_ne_top hem
    change lpNorm v 2 volume ≤ lpNorm (B • (a : ℝ → ℝ)) 2 volume at hreal
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hB] at hreal
    exact hreal
  have hsq := hprod K hk (fun x => g x ^ 2) ((Lp.stronglyMeasurable g).measurable.pow_const 2).aestronglyMeasurable g
    (hsup.mono fun x hx => by simpa only [pow_two, norm_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (g x)))
  have hδ := hprod (2*K) (by positivity) (fun x => 2 * g x * d x)
    (((Lp.aestronglyMeasurable g).const_mul 2).mul (Lp.aestronglyMeasurable d)) d
    (hsup.mono fun x hx => by simpa only [norm_mul, Real.norm_ofNat] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg (d x)))
  exact ⟨(Lp.memLp g).integrable_sq, by simpa only [mul_assoc, Pi.mul_apply] using
    ((Lp.memLp g).integrable_mul (Lp.memLp d)).const_mul 2, hsq.1, hδ.1, hsq.2, hδ.2⟩

/-- The L¹ norm of a squared profile is its squared L² norm, and the L¹ norm of
its formal derivative is bounded by twice the product of the two L² norms. -/
theorem profileSquare_lpNorm_one (g d : ProfileL2) :
    lpNorm (fun x => g x ^ 2) 1 volume = ‖g‖ ^ 2 ∧
    lpNorm (fun x => 2 * g x * d x) 1 volume ≤ 2 * ‖g‖ * ‖d‖ := by
  have hmass : (∫ x, (g x)^2) = ‖g‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, sq]
  constructor
  · rw [lpNorm_one_eq_integral_norm (Lp.memLp g).integrable_sq.aestronglyMeasurable]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hmass
  · let U := (Lp.memLp g).norm.toLp _
    let V := (Lp.memLp d).norm.toLp _
    have eqn : (∫ x, ‖g x‖ * ‖d x‖) = inner ℝ U V := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(Lp.memLp g).norm.coeFn_toLp, (Lp.memLp d).norm.coeFn_toLp] with x hx hy
      change ‖g x‖ * ‖d x‖ = V x * U x
      rw [show U x = ‖g x‖ from hx, show V x = ‖d x‖ from hy, mul_comm]
    have hnorm (a : ProfileL2) : ‖(Lp.memLp a).norm.toLp _‖ = ‖a‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp a).aestronglyMeasurable, Lp.norm_def]
    have hmeas : AEStronglyMeasurable (fun x => 2 * g x * d x) volume :=
      ((Lp.aestronglyMeasurable g).const_mul 2).mul (Lp.aestronglyMeasurable d)
    rw [lpNorm_one_eq_integral_norm hmeas]
    simp only [norm_mul, Real.norm_ofNat, mul_assoc, integral_const_mul, eqn]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm U V).trans_eq (congrArg₂ (·*·) (hnorm g) (hnorm d))) (by norm_num)

private theorem tends_bilinear {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (M : E →L[ℝ] F →L[ℝ] G) {u : ℕ → E} {v : ℕ → F} {a : E} {b : F}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => M (u n) (v n)) atTop (𝓝 (M a b)) := by
  have huv : Tendsto (fun n => (u n, v n)) atTop (𝓝 (a, b)) := hu.prodMk_nhds hv
  exact (M.continuous₂.tendsto (a, b)).comp huv

private theorem tested_product_tendsto {a b : ProfileL2} {A D : ℕ → ProfileL2}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto D atTop (𝓝 b))
    {ψ : ℝ → ℝ} (hψ : MemLp ψ ∞ volume) :
    Tendsto (fun n => ∫ x, A n x * D n x * ψ x) atTop (𝓝 (∫ x, a x * b x * ψ x)) := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  let mult := M.holderL (volume : Measure ℝ) 2 2 1
  let pair := M.lpPairing (volume : Measure ℝ) 1 ∞
  let v := hψ.toLp ψ
  have eqn (a b : ProfileL2) : pair (mult a b) v = ∫ x, a x * b x * ψ x := by
    rw [show pair (mult a b) v = _ from M.lpPairing_eq_integral (mult a b) v]
    apply integral_congr_ae
    filter_upwards [M.coeFn_holder (r := 1) a b, hψ.coeFn_toLp] with x h1 h2
    change (M.holder 1 a b) x * v x = _
    rw [h1, show v x = _ from h2]
    rfl
  simp_rw [← eqn]
  apply tends_bilinear pair _ (tendsto_const_nhds (x := v))
  exact tends_bilinear mult ha hb

private theorem smooth_square_test {u ψ : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    (∫ x, u x * u x * deriv ψ x) = -(2 * (∫ x, u x * deriv u x * ψ x)) := by
  have hder (x : ℝ) : HasDerivAt (fun x => u x * u x) (2*(u x * deriv u x)) x := by
    have h := (hu.differentiable (by simp) x).hasDerivAt
    convert h.mul h using 1
    ring
  have hI := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => u x * u x) (u' := fun x => 2*(u x * deriv u x)) (v := ψ) (v' := deriv ψ)
    (fun x _ => hder x) (fun x _ => (hψ.differentiable (by simp) x).hasDerivAt)
    ((hu.continuous.mul hu.continuous).mul (hψ.continuous_deriv (by simp)) |>.integrable_of_hasCompactSupport hc.deriv.mul_left)
    (((continuous_const.mul (hu.continuous.mul (hu.continuous_deriv (by simp)))).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (((hu.continuous.mul hu.continuous).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
  simpa only [Pi.mul_apply, mul_assoc, integral_const_mul] using hI

/-- The weak derivative of the square, proved by convergence against each compactly supported smooth test. -/
theorem weakDerivative_sq_of_profile_approx (g d : ProfileL2) (φ : ℕ → ℝ → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n))
    (hg : Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2 volume) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (fun x => deriv (φ n) x - d x) 2 volume) atTop (𝓝 0))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, (g x)^2 * deriv ψ x) = -(∫ x, 2 * g x * d x * ψ x) := by
  have hA n := (hs n).1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) (hs n).2
  have hB n := ((hs n).1.continuous_deriv (by simp)).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (hs n).2.deriv
  let A n := (hA n).toLp (φ n)
  let B n := (hB n).toLp (deriv (φ n))
  have hAg := tendsto_profile_classes g hA hg
  have hBd := tendsto_profile_classes d hB hd
  have hl := tested_product_tendsto hAg hAg ((hψ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv)
  have hr := (tendsto_const_nhds (x := (2:ℝ))).mul (tested_product_tendsto hAg hBd (hψ.continuous.memLp_of_hasCompactSupport hc))
  have eqn (n : ℕ) : (∫ x, A n x * A n x * deriv ψ x) = -(2*(∫ x, A n x * B n x * ψ x)) := by
    calc
      _ = ∫ x, φ n x * φ n x * deriv ψ x := integral_congr_ae ((hA n).coeFn_toLp.mono fun x hx => by simp only [A,hx])
      _ = _ := smooth_square_test (hs n).1 hψ hc
      _ = _ := by
        congr 2
        apply integral_congr_ae
        filter_upwards [(hA n).coeFn_toLp, (hB n).coeFn_toLp] with x hx hy
        simp only [A,B,hx,hy]
  have e := tendsto_nhds_unique hl ((hr.neg).congr (fun n => (eqn n).symm))
  simpa only [pow_two, mul_assoc, integral_const_mul] using e

/-- Every real H¹ profile on the line satisfies the essential supremum estimate. -/
theorem ae_sq_le_of_weakDerivative (g d : ProfileL2)
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, g x * deriv ψ x) = -(∫ x, d x * ψ x)) :
    ∀ᵐ x ∂volume, |g x| ^ 2 ≤ 2 * ‖g‖ * ‖d‖ := by
  obtain ⟨φ, hs, hg, hd⟩ := weakH1_testApprox_real g d hw
  exact ae_sq_le_of_profile_approx g d φ hs hg hd

/-- If the weak derivative of a real H¹ profile is d, its square has weak derivative 2gd. -/
theorem weakDerivative_sq_of_weakDerivative (g d : ProfileL2)
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, g x * deriv ψ x) = -(∫ x, d x * ψ x))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, (g x)^2 * deriv ψ x) = -(∫ x, 2 * g x * d x * ψ x) := by
  obtain ⟨φ, hs, hg, hd⟩ := weakH1_testApprox_real g d hw
  exact weakDerivative_sq_of_profile_approx g d φ hs hg hd ψ hψ hc

end WXZ
