import WXZ.PotentialMaximizerCompactness
import WXZ.PotentialMaximizerSequence
import WXZ.PotentialEigenfunctionVariation
import WXZ.WeakHilbertSubsequence

/-! A positive variational spectral value of a real Schwartz potential is attained. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace WXZ

/-- For a Schwartz potential on the line, strict positivity prevents loss of mass at infinity.
The resulting normalized weak H¹ profile attains the variational value Λ(V). -/
theorem exists_potentialProfile_maximizer (V : SchwartzMap ℝ ℝ)
    (hpos : 0 < potentialSpectralValue V) :
    ∃ u : UnitProfile, potentialProfileValue V u = potentialSpectralValue V := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hb : ∀ᵐ x ∂volume, |V x| ≤ (SchwartzMap.seminorm ℝ 0 0) V :=
    Eventually.of_forall (SchwartzMap.norm_le_seminorm ℝ V)
  obtain ⟨u, C, hC, _, hu⟩ := exists_potential_maximizing_sequence V.continuous.aestronglyMeasurable hb
  obtain ⟨φ,g,hφ,hg1,hg⟩ := exists_inner_tendsto_subsequence (fun n => (u n).g)
    (fun n => (u n).normalized.le)
  obtain ⟨ψ,d,hψ,_,hd⟩ := exists_inner_tendsto_subsequence (fun n => (u (φ n)).dg)
    (fun n => hC (φ n))
  let v (n : ℕ) := u (φ (ψ n))
  have hG (y) : Tendsto (fun n => inner ℝ (v n).g y) atTop (𝓝 (inner ℝ g y)) :=
    (hg y).comp hψ.tendsto_atTop
  have hD (y) : Tendsto (fun n => inner ℝ (v n).dg y) atTop (𝓝 (inner ℝ d y)) := hd y
  have hw := weakDerivative_of_profile_weak_limit v g d hG hD
  have hP := potentialEnergy_tendsto_of_profile_weak_limit V V.integrable v g d
    (fun n => hC (φ (ψ n))) hG hD
  have hQ : Tendsto (fun n => potentialProfileValue V (v n)) atTop (𝓝 (potentialSpectralValue V)) :=
    (hu.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  have hlim := norm_sq_le_of_inner_tendsto hD (hP.sub hQ) (Eventually.of_forall fun n => by
    change ‖(v n).dg‖ ^ 2 ≤ _ - potentialProfileValue V (v n)
    unfold potentialProfileValue
    linarith)
  have he := potentialEnergy_le_spectralValue_mul_norm_sq V g d hw
  have hunit : ‖g‖ = 1 := by
    apply le_antisymm hg1
    by_contra! h
    have hsq : ‖g‖^2 < 1 := by nlinarith [norm_nonneg g]
    have := mul_lt_mul_of_pos_left hsq hpos
    linarith
  refine ⟨⟨g, d, hunit, hw⟩, ?_⟩
  change (∫ x, V x * (g x)^2) - ‖d‖^2 = _
  rw [hunit, one_pow, mul_one] at he
  linarith

end WXZ
