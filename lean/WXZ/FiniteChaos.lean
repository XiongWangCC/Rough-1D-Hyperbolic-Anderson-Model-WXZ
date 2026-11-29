import WXZ.GaussianHermite
import WXZ.WickExponential
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-! Wick powers and finite products of Hermite coordinates of the spatial
isonormal field. Finite orthonormal systems give independent standard normals;
the multi-index Gram matrix is diagonal with the exact factorial weights. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- A variance-adjusted Wick power of a single prescribed noise direction. -/
def wickPower (h : spectralSpace H) (n : ℕ) (ω : Ω) : ℝ :=
  (Hermite.varianceHermite (‖h‖ ^ 2) n).eval (W.sample h ω)

theorem wickPower_memLp (h : spectralSpace H) (n : ℕ) : MemLp (wickPower W h n) 2 P := by
  let p := Hermite.varianceHermite (‖h‖ ^ 2) n
  have hm : Measurable (wickPower W h n) := p.continuous.measurable.comp (W.measurable h)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi := Hermite.integrable_polynomial_centeredGaussian (‖h‖₊ ^ 2) (p ^ 2)
  rw [← (W.hasLaw_component h).map_eq] at hi
  simpa [wickPower, p, Function.comp_def, Polynomial.eval_pow] using hi.comp_measurable (W.measurable h)

/-- Pure powers in the probability L² space. -/
def wickPowerLp (h : spectralSpace H) (n : ℕ) : Lp ℝ 2 P := (wickPower_memLp W h n).toLp _

theorem wickPowerLp_ae (h : spectralSpace H) (n : ℕ) :
    ⇑(wickPowerLp W h n) =ᵐ[P] wickPower W h n := (wickPower_memLp W h n).coeFn_toLp

theorem integral_wickPower_mul_self_direction (h : spectralSpace H) (m n : ℕ) :
    (∫ ω, wickPower W h m ω * wickPower W h n ω ∂P) =
      if m = n then m.factorial * (‖h‖ ^ 2) ^ m else 0 := by
  let f := fun x : ℝ => (Hermite.varianceHermite (‖h‖ ^ 2) m).eval x *
    (Hermite.varianceHermite (‖h‖ ^ 2) n).eval x
  have hlaw := (W.hasLaw_component h).integral_comp (f := f) (by dsimp [f]; fun_prop)
  change (∫ ω, (f ∘ W.sample h) ω ∂P) = _
  rw [hlaw]
  have hv : ((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖h‖ ^ 2 := by norm_cast
  have horth := Hermite.integral_varianceHermite_mul_centeredGaussian (‖h‖₊ ^ 2) m n
  rw [hv] at horth
  exact horth

theorem inner_wickPowerLp_self_direction (h : spectralSpace H) (m n : ℕ) :
    inner ℝ (wickPowerLp W h m) (wickPowerLp W h n) =
      if m = n then m.factorial * (‖h‖ ^ 2) ^ m else 0 := by
  rw [L2.inner_def, ← integral_wickPower_mul_self_direction W h m n]
  apply integral_congr_ae
  filter_upwards [wickPowerLp_ae W h m, wickPowerLp_ae W h n] with ω hm hn
  rw [Real.inner_apply, hm, hn]

/-- The two correlated coordinates split into a multiple of the first and an
independent Gaussian residual. The coefficient convention also covers h = 0. -/
private theorem wickPower_mixed_recurrence (h k : spectralSpace H) (m n : ℕ) :
    (∫ ω, wickPower W h (m+1) ω * wickPower W k n ω ∂P) =
      inner ℝ h k * n * ∫ ω, wickPower W h m ω * wickPower W k (n-1) ω ∂P := by
  let c := inner ℝ h k / ‖h‖^2
  let j := k - c • h
  have hc : c * ‖h‖^2 = inner ℝ h k := by
    by_cases h0 : h = 0
    · simp [c, h0]
    · exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  have ho : inner ℝ h j = 0 := by
    change inner ℝ h (k - c • h) = 0
    rw [inner_sub_right, real_inner_smul_right h h c, real_inner_self_eq_norm_sq h, hc, sub_self]
  have hi : IndepFun (W.sample h) (W.sample j) P := by
    apply (W.gaussian.hasGaussianLaw_prodMk (s := h) (t := j)).indepFun_of_covariance_eq_zero
    rw [covariance_eq_sub (W.gaussian.hasGaussianLaw_eval h).memLp_two
      (W.gaussian.hasGaussianLaw_eval j).memLp_two, W.centered, W.centered, zero_mul, sub_zero]
    exact (W.secondMoment h j).trans ho
  have hlin : W.isometry k = c • W.isometry h + W.isometry j := by
    simp [j]
  have hsum : (fun ω => c * W.sample h ω + W.sample j ω) =ᵐ[P] W.sample k := by
    filter_upwards [W.realizes k, W.realizes j, W.realizes h,
      Lp.coeFn_add (c • W.isometry h) (W.isometry j), Lp.coeFn_smul c (W.isometry h)]
      with ω hk hj hh hadd hsmul
    rw [hk, hlin, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hj, hh]
  let U := fun ω => (W.sample h ω, W.sample j ω)
  let v := ‖h‖₊^2
  let ν := gaussianReal 0 (‖j‖₊^2)
  have hv : (v : ℝ) = ‖h‖^2 := by dsimp [v]
  have hU : Measurable U := (W.measurable h).prodMk (W.measurable j)
  have hmap : P.map U = (gaussianReal 0 v).prod ν := by
    unfold v ν
    rw [← (W.hasLaw_component j).map_eq, ← (W.hasLaw_component h).map_eq]
    exact hi.map_prod_eq_prod_map_map (W.measurable h).aemeasurable (W.measurable j).aemeasurable
  let F := fun a b (xy : ℝ × ℝ) =>
    (Hermite.varianceHermite v a).eval xy.1 *
      (Hermite.varianceHermite (‖k‖^2) b).eval (c*xy.1 + xy.2)
  have eval (a b : ℕ) :
      (∫ ω, wickPower W h a ω * wickPower W k b ω ∂P) =
        ∫ y, ∫ x, F a b (x,y) ∂gaussianReal 0 v ∂ν := by
    have hm : Measurable (F a b) := by dsimp [F]; fun_prop
    have hae : (fun ω => F a b (U ω)) =ᵐ[P] fun ω => wickPower W h a ω * wickPower W k b ω := by
      filter_upwards [hsum] with ω hω
      simp [F, U, wickPower, hv, hω]
    have hint : Integrable (F a b) ((gaussianReal 0 v).prod ν) := by
      rw [← hmap, integrable_map_measure hm.aestronglyMeasurable hU.aemeasurable]
      exact ((wickPower_memLp W h a).integrable_mul (wickPower_memLp W k b)).congr hae.symm
    rw [← integral_prod_symm _ hint, ← hmap, integral_map hU.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae hae.symm
  rw [eval, eval, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hs := Hermite.wick_stein_affine v (‖k‖^2) c y m n
  rw [show (v:ℝ) * c = inner ℝ h k by rw [hv, mul_comm, hc]] at hs
  exact hs

/-- Full Gram formula on pure directions of the isonormal field. No
orthogonality of the two directions and no positive variance are required. -/
theorem integral_wickPower_mul (h k : spectralSpace H) (m n : ℕ) :
    (∫ ω, wickPower W h m ω * wickPower W k n ω ∂P) =
      if m = n then m.factorial * (inner ℝ h k)^m else 0 := by
  induction m generalizing n with
  | zero =>
    have h0 (a : spectralSpace H) (ω : Ω) : wickPower W a 0 ω = 1 := by simp [wickPower, Hermite.varianceHermite]
    simpa only [h0, one_mul, Nat.factorial_zero, Nat.cast_one, pow_zero] using
      integral_wickPower_mul_self_direction W k 0 n
  | succ m ih =>
    rw [wickPower_mixed_recurrence]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, ih]
      by_cases heq : m = n
      · subst n; simp [Nat.factorial_succ, pow_succ]; ring
      · simp [heq]

theorem inner_wickPowerLp (h k : spectralSpace H) (m n : ℕ) :
    inner ℝ (wickPowerLp W h m) (wickPowerLp W k n) =
      if m = n then m.factorial * (inner ℝ h k)^m else 0 := by
  rw [L2.inner_def, ← integral_wickPower_mul W h k m n]
  apply integral_congr_ae
  filter_upwards [wickPowerLp_ae W h m, wickPowerLp_ae W k n] with ω hm hn
  rw [Real.inner_apply, hm, hn]

variable {ι : Type*} [Fintype ι]

/-- Orthogonal Gaussian coordinates on the prescribed space are independent. -/
theorem independent_orthonormal_samples {e : ι → spectralSpace H} (he : Orthonormal ℝ e) :
    iIndepFun (fun i => W.sample (e i)) P := by
  classical
  let I := Finset.univ.image e
  let j (i : ι) : I := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hgauss : HasGaussianLaw (fun ω i => W.sample (e i) ω) P :=
    (W.gaussian.hasGaussianLaw I).map (Pi.compRightL ℝ (fun _ : I => ℝ) j)
  apply hgauss.iIndepFun_of_covariance_eq_zero
  intro i k hik
  have hL (a : ι) := (W.gaussian.hasGaussianLaw_eval (e a)).memLp_two
  rw [covariance_eq_sub (hL i) (hL k), W.centered, W.centered, zero_mul, sub_zero]
  exact (W.secondMoment (e i) (e k)).trans (he.inner_eq_zero hik)

/-- A polynomial supported on a finite family of noise directions. -/
def wickCoordinateProduct (e : ι → spectralSpace H) (α : ι → ℕ) (ω : Ω) : ℝ :=
  ∏ i, wickPower W (e i) (α i) ω

theorem integral_wickCoordinateProduct_mul {e : ι → spectralSpace H} (he : Orthonormal ℝ e)
    (α β : ι → ℕ) [Decidable (α = β)] :
    (∫ ω, wickCoordinateProduct W e α ω * wickCoordinateProduct W e β ω ∂P) =
      if α = β then ∏ i, ((α i).factorial : ℝ) else 0 := by
  classical
  let f (i : ι) (x : ℝ) := (Hermite.varianceHermite (‖e i‖ ^ 2) (α i)).eval x *
    (Hermite.varianceHermite (‖e i‖ ^ 2) (β i)).eval x
  have hd := (independent_orthonormal_samples W he).integral_fun_prod_comp (f := f)
    (fun i => (W.measurable _).aemeasurable) (fun i => by dsimp [f]; fun_prop)
  calc
    _ = ∫ ω, ∏ i, f i (W.sample (e i) ω) ∂P := by simp [wickCoordinateProduct, wickPower, f, Finset.prod_mul_distrib]
    _ = ∏ i, ∫ ω, wickPower W (e i) (α i) ω * wickPower W (e i) (β i) ω ∂P := hd
    _ = _ := by
      simp only [integral_wickPower_mul_self_direction, he.norm_eq_one, one_pow, mul_one]
      rw [Fintype.prod_ite_zero]
      simp only [← funext_iff]

theorem wickCoordinateProduct_memLp {e : ι → spectralSpace H} (he : Orthonormal ℝ e) (α : ι → ℕ) :
    MemLp (wickCoordinateProduct W e α) 2 P := by
  classical
  have hm (i : ι) : Measurable (wickPower W (e i) (α i)) :=
    (Hermite.varianceHermite _ _).continuous.measurable.comp (W.measurable _)
  apply (memLp_two_iff_integrable_sq ((Finset.measurable_prod _ (fun i _ => hm i)).aestronglyMeasurable)).mpr
  by_contra hi
  have hz := integral_undef (μ := P) hi
  change (∫ ω, (wickCoordinateProduct W e α ω)^2 ∂P) = 0 at hz
  simp only [pow_two, integral_wickCoordinateProduct_mul W he] at hz
  exact (Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (α i))) : (0:ℝ) < _).ne' hz

def wickCoordinateLp {e : ι → spectralSpace H} (he : Orthonormal ℝ e) (α : ι → ℕ) : Lp ℝ 2 P :=
  (wickCoordinateProduct_memLp W he α).toLp _

theorem inner_wickCoordinateLp {e : ι → spectralSpace H} (he : Orthonormal ℝ e) (α β : ι → ℕ)
    [Decidable (α = β)] :
    inner ℝ (wickCoordinateLp W he α) (wickCoordinateLp W he β) =
      if α = β then ∏ i, ((α i).factorial : ℝ) else 0 := by
  rw [L2.inner_def, ← integral_wickCoordinateProduct_mul W he α β]
  apply integral_congr_ae
  filter_upwards [(wickCoordinateProduct_memLp W he α).coeFn_toLp,
    (wickCoordinateProduct_memLp W he β).coeFn_toLp] with ω hα hβ
  change (wickCoordinateLp W he α) ω = _ at hα
  change (wickCoordinateLp W he β) ω = _ at hβ
  rw [Real.inner_apply, hα, hβ]

end WXZ
