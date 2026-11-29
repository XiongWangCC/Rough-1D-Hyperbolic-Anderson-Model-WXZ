import WXZ.ChaosCompleteness
import WXZ.SpectralPairing

/-! All-order directional Wick testing of the Skorokhod graph and the mild
equation. The physical time convolution is paired against the previous chaos. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace WXZ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {H : ℝ} {W : SpatialGaussianField H P}
  {v : Lp (spectralSpace H) 2 P} {z : Lp ℝ 2 P}

private theorem PolynomialDuality.directional_monomial (hd : PolynomialDuality W v z)
    (h : spectralSpace H) (n : ℕ) :
    Integrable (fun ω => z ω * W.sample h ω ^ n) P ∧
    Integrable (fun ω => (n:ℝ) * (W.sample h ω ^ (n-1) * inner ℝ h (v ω))) P ∧
    (∫ ω, z ω * W.sample h ω ^ n ∂P) =
      ∫ ω, (n:ℝ) * (W.sample h ω ^ (n-1) * inner ℝ h (v ω)) ∂P := by
  simpa [Finset.card_erase_of_mem, nsmul_eq_mul] using hd n (fun _ => h)

/-- The directional version of the Gaussian adjoint identity for every
univariate polynomial, with integrability on both sides. -/
theorem PolynomialDuality.directional_polynomial (hd : PolynomialDuality W v z)
    (h : spectralSpace H) (p : Polynomial ℝ) :
    Integrable (fun ω => z ω * p.eval (W.sample h ω)) P ∧
    Integrable (fun ω => p.derivative.eval (W.sample h ω) * inner ℝ h (v ω)) P ∧
    (∫ ω, z ω * p.eval (W.sample h ω) ∂P) =
      ∫ ω, p.derivative.eval (W.sample h ω) * inner ℝ h (v ω) ∂P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add, mul_add, add_mul]
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, by
      rw [integral_add hp.1 hq.1, integral_add hp.2.1 hq.2.1, hp.2.2, hq.2.2]⟩
  | monomial n a =>
    obtain ⟨hL,hR,he⟩ := hd.directional_monomial h n
    simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    have eL (ω : Ω) : z ω * (a * W.sample h ω ^ n) = a * (z ω * W.sample h ω ^ n) := by ring
    have eR (ω : Ω) : a * n * W.sample h ω ^ (n-1) * inner ℝ h (v ω) =
        a * ((n:ℝ) * (W.sample h ω ^ (n-1) * inner ℝ h (v ω))) := by ring
    simp_rw [eL, eR]
    exact ⟨hL.const_mul a, hR.const_mul a, by rw [integral_const_mul, integral_const_mul, he]⟩

/-- The derivative of the variance-normalized Wick polynomial supplies the
coefficient n+1 with no restriction on the variance. -/
theorem PolynomialDuality.wickPower_succ (hd : PolynomialDuality W v z) (h : spectralSpace H) (n : ℕ) :
    (∫ ω, z ω * wickPower W h (n+1) ω ∂P) =
      (n+1 : ℕ) * ∫ ω, wickPower W h n ω * inner ℝ h (v ω) ∂P := by
  have he := (hd.directional_polynomial h (Hermite.varianceHermite (‖h‖^2) (n+1))).2.2
  rw [Hermite.derivative_varianceHermite, Nat.add_sub_cancel] at he
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, integral_const_mul] at he
  exact he

variable [IsProbabilityMeasure P] {δ : GaussianDivergence W} {T : ℝ≥0∞} {u : SquareIntegrableField P}

/-- The deterministic coefficient tested by any repeated direction h. -/
theorem IsSkorokhodSolutionOn.wickPower_time_recursion (hu : IsSkorokhodSolutionOn T W δ u)
    {t : ℝ} (ht : 0 < t) (hT : ENNReal.ofReal t < T) (x : ℝ) (h : spectralSpace H) (n : ℕ) :
    inner ℝ (wickPowerLp W h (n+1)) (u.value t x - unitField P) =
      (n+1 : ℕ) * ∫ ξ, inner ℝ (h.val ξ)
        (fourierPositive (fun y => ((∫ s in Ioc 0 t, waveKernel (t-s) (x-y) *
          inner ℝ (wickPowerLp W h n) (u.value s y) : ℝ) : ℂ)) ξ) ∂spectralMeasure H := by
  obtain ⟨v, hv, hd⟩ := hu.polynomial_test (x := x) ht hT
  let Z := wickPowerLp W h n
  have hvec : Integrable (fun ω => Z ω • v ω) P :=
    memLp_one_iff_integrable.mp ((Lp.memLp Z).smul (Lp.memLp v))
  calc
    _ = ∫ ω, (u.value t x - unitField P) ω * wickPower W h (n+1) ω ∂P := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [wickPowerLp_ae W h (n+1)] with ω hω
      simp [hω]
    _ = _ := by
      rw [hd.wickPower_succ h n]
      congr 1
      calc
        _ = inner ℝ h (∫ ω, Z ω • v ω ∂P) := by
          rw [← integral_inner hvec]
          apply integral_congr_ae
          filter_upwards [wickPowerLp_ae W h n] with ω hω
          exact (congrArg (fun a : ℝ => a * inner ℝ h (v ω)) hω.symm).trans
            (real_inner_smul_right h (v ω) (Z ω)).symm
        _ = _ := by
          rw [hu.spectral_weighted_pair ht hT x Z hv h]
          simp_rw [hu.test_time_convolution ht hT x _ Z]
          rfl

private theorem wick_zero_pair_mean (h : spectralSpace H) (t x : ℝ) :
    inner ℝ (wickPowerLp W h 0) (u.value t x) = ∫ ω, u.sample t x ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wickPowerLp_ae W h 0, (u.memLp t x).coeFn_toLp] with ω hh hu
  simpa only [SquareIntegrableField.value, hh, wickPower, Hermite.varianceHermite, Polynomial.eval_one, Real.inner_apply, one_mul] using hu

/-- Two mild solutions have identical pairings with every Wick power. This
induction uses the physical time-space convolution on the full horizon. -/
theorem IsSkorokhodSolutionOn.wick_coefficients_unique {u' : SquareIntegrableField P}
    {δ' : GaussianDivergence W} (hu : IsSkorokhodSolutionOn T W δ u)
    (hu' : IsSkorokhodSolutionOn T W δ' u') (h : spectralSpace H) (n : ℕ) :
    ∀ t x : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
      inner ℝ (wickPowerLp W h n) (u.value t x) = inner ℝ (wickPowerLp W h n) (u'.value t x) := by
  induction n with
  | zero =>
    intro t x ht hT
    rcases ht.eq_or_lt with rfl | ht
    · rw [hu.initial, hu'.initial]
    · rw [wick_zero_pair_mean, wick_zero_pair_mean, hu.expectation_eq_one ht hT, hu'.expectation_eq_one ht hT]
  | succ n ih =>
    intro t x ht hT
    rcases ht.eq_or_lt with rfl | ht
    · rw [hu.initial, hu'.initial]
    have hconv (y : ℝ) :
        (∫ s in Ioc 0 t, waveKernel (t-s) (x-y) * inner ℝ (wickPowerLp W h n) (u.value s y)) =
        ∫ s in Ioc 0 t, waveKernel (t-s) (x-y) * inner ℝ (wickPowerLp W h n) (u'.value s y) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact congrArg (waveKernel (t-s) (x-y) * ·) (ih s y hs.1.le ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hT))
    have he : inner ℝ (wickPowerLp W h (n+1)) (u.value t x-unitField P) =
        inner ℝ (wickPowerLp W h (n+1)) (u'.value t x-unitField P) := by
      rw [hu.wickPower_time_recursion ht hT, hu'.wickPower_time_recursion ht hT]
      simp_rw [hconv]
    simpa only [inner_sub_right, sub_left_inj] using he

/-- Uniqueness on a common positive horizon in the sense of the manuscript's
solution definition. The two divergence graphs may be presented separately. -/
theorem IsSkorokhodSolutionOn.equalOnHorizon {u' : SquareIntegrableField P}
    {δ' : GaussianDivergence W} (hu : IsSkorokhodSolutionOn T W δ u)
    (hu' : IsSkorokhodSolutionOn T W δ' u') : EqualOnHorizon T u u' := by
  intro t x ht hT
  apply sub_eq_zero.mp
  apply wickPowerLp_totality W
  · refine ⟨fun ω => u.sample t x ω - u'.sample t x ω,
      ((hu.noise_measurable t x ht hT).sub (hu'.noise_measurable t x ht hT)).stronglyMeasurable, ?_⟩
    exact (Lp.coeFn_sub _ _).trans ((u.memLp t x).coeFn_toLp.sub (u'.memLp t x).coeFn_toLp)
  · intro h n
    rw [real_inner_comm, inner_sub_right, hu.wick_coefficients_unique hu' h n t x ht hT, sub_self]

end WXZ
