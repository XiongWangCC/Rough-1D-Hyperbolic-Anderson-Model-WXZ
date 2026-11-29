import WXZ.FiniteMehlerCoordinates
import WXZ.ChaosHypercontractiveExtension

/-! At Nelson's critical noise level, finite-dimensional Gaussian Mehler contraction
implies the paper's real-exponent estimate on every Wiener–Itô integral. -/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace WXZ
variable {cap : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- At the critical noise level, the standard Gaussian contraction supplies the exact
finite Wick-span estimate with the paper's constant. -/
theorem finiteWickHypercontractivity_of_standardMehler {p : ℝ} (hp : 2 ≤ p)
    (hstandard : StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p))
    (n : ℕ) : FiniteWickHypercontractivity W n p := by
  classical
  intro F hF
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hF
  let J := a.support
  let s := Real.sqrt (p-1)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hρ : (s⁻¹)^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hs.le) ((inv_le_one₀ hs).mpr hs1)
  have hf : ∑ j : J, a j.val • observableWickPower W n j.val = F := by
    rw [Finset.sum_coe_sort J (fun h => a h • observableWickPower W n h)]
    exact ha
  let Z (ω : Ω) := ∑ j : J, a j.val * wickPower W j.val n ω
  have hrep : (F.val : Ω → ℝ) =ᵐ[P] Z := by
    have hfs : F.val = ∑ j : J, a j.val • wickPowerLp W j.val n := by
      rw [← hf]
      exact Submodule.coe_sum _ _ _
    rw [hfs]
    apply (Lp.coeFn_fun_finsetSum _ _).trans
    have he (j : J) : ⇑(a j.val • wickPowerLp W j.val n) =ᵐ[P]
        fun ω => a j.val * wickPower W j.val n ω := by
      filter_upwards [Lp.coeFn_smul (a j.val) (wickPowerLp W j.val n),
        wickPowerLp_ae W j.val n] with ω h₁ h₂
      rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
    filter_upwards [ae_all_iff.mpr he] with ω hω
    exact Finset.sum_congr rfl fun j _ => hω j
  have hb := finiteWick_eLpNorm_le_of_standard W hρ hstandard
    (Finset.univ : Finset J) (fun j => j.val) (fun j => a j.val) n
  change ‖(s⁻¹)^n‖ₑ * eLpNorm Z (ENNReal.ofReal p) P ≤ eLpNorm Z 2 P at hb
  have hcancel : ‖s^n‖ₑ * ‖(s⁻¹)^n‖ₑ = 1 := by
    rw [← enorm_mul, ← mul_pow, mul_inv_cancel₀ hs.ne']
    simp
  have hpow : (p-1) ^ ((n:ℝ)/2) = s^n := by
    rw [show (n:ℝ)/2 = (1/2 : ℝ) * n by ring,
      Real.rpow_mul_natCast (by linarith : 0 ≤ p-1), ← Real.sqrt_eq_rpow]
  calc
    eLpNorm (F.val : Ω → ℝ) (ENNReal.ofReal p) P =
        ‖s^n‖ₑ * (‖(s⁻¹)^n‖ₑ * eLpNorm Z (ENNReal.ofReal p) P) := by
          rw [eLpNorm_congr_ae hrep, ← mul_assoc, hcancel, one_mul]
    _ ≤ ‖s^n‖ₑ * eLpNorm Z 2 P := mul_le_mul_right hb _
    _ = _ := by
      rw [← eLpNorm_congr_ae (p := 2) hrep, hpow,
        Real.enorm_of_nonneg (pow_nonneg hs.le _), ENNReal.ofReal_mul (pow_nonneg hs.le _),
        Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- Wiener–Itô hypercontractivity in every order, conditional only on the critical standard
Gaussian Mehler contraction for the specified real exponent. -/
theorem spectralWienerIto_hypercontractivity_of_standardMehler (hhi : H < cap)
    {p : ℝ} (hp : 2 ≤ p)
    (hstandard : StandardMehlerL2Bound (Real.sqrt (p-1))⁻¹ (ENNReal.ofReal p))
    (n : ℕ) (f : symmetricSpectralPower H n) :
    MemLp (spectralWienerIto W hhi n f : Ω → ℝ) (ENNReal.ofReal p) P ∧
      lpNorm (spectralWienerIto W hhi n f : Ω → ℝ) (ENNReal.ofReal p) P ≤
        (p-1)^((n:ℝ)/2) * Real.sqrt n.factorial * ‖f‖ :=
  spectralWienerIto_hypercontractivity_of_finite W hhi hp
    (finiteWickHypercontractivity_of_standardMehler W hp hstandard n) f

end WXZ
