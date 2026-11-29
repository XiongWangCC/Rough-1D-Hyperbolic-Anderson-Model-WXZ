import WXZ.VectorSpectralIntegral

/-! Coefficient uniqueness for an arbitrary convergent vector-valued chaos expansion. -/
noncomputable section
open MeasureTheory
namespace WXZ
variable {cap : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

/-- Extract one test pairing from any convergent vector-valued multiple-integral expansion. -/
theorem vectorSpectral_expansion_pairing (hH : H < cap) {X : ObservableL2 W (spectralSpace H)}
    {f : (n : ℕ) → partialSpectralPower H n}
    (hf : HasSum (fun n => vectorSpectralIntegral W hH n (f n)) X)
    (m : ℕ) (u : partialSpectralPower H m) :
    inner ℝ (vectorSpectralIntegral W hH m u) X = (m.factorial : ℝ) * inner ℝ u (f m) := by
  have hs := (innerSL ℝ (vectorSpectralIntegral W hH m u)).hasSum hf
  simp only [innerSL_apply_apply] at hs
  apply hs.unique
  convert hasSum_ite_eq m ((m.factorial : ℝ) * inner ℝ u (f m)) using 1
  ext n
  split_ifs with h
  · subst n
    exact vectorSpectralIntegral_inner W hH m u (f m)
  · exact vectorSpectralIntegral_cross_inner W hH (Ne.symm h) u (f n)

/-- Every convergent vector expansion has the canonical vector spectral coefficients. -/
theorem vectorSpectralCoefficient_of_hasSum (hH : H < cap) {X : ObservableL2 W (spectralSpace H)}
    {f : (n : ℕ) → partialSpectralPower H n}
    (hf : HasSum (fun n => vectorSpectralIntegral W hH n (f n)) X) (m : ℕ) :
    vectorSpectralCoefficient W hH m X = f m := by
  let u := vectorSpectralCoefficient W hH m X - f m
  have hp : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpair := (vectorSpectral_expansion_pairing W hH (vectorSpectralCoefficient_expansion W hH X).1 m u).symm.trans
    (vectorSpectral_expansion_pairing W hH hf m u)
  have hz : inner ℝ u u = 0 := by
    rw [show u = vectorSpectralCoefficient W hH m X - f m from rfl, inner_sub_right, sub_eq_zero]
    exact mul_left_cancel₀ hp hpair
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end WXZ
