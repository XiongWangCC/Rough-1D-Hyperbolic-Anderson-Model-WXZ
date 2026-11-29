import WXZ.VectorChaosPairing
import WXZ.PartialTensorPolarization
import WXZ.ChaosSeries

/-! The spectral-space-valued chaos series with the actual partial physical
coefficients. Its identification with physical convolution is a separate step. -/
noncomputable section
open MeasureTheory
open scoped NNReal

set_option backward.isDefEq.respectTransparency false

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)

variable (hlo : -(1/4:ℝ) < H) (hhi : H < cap)

/-- The deterministic energy criterion for the partially symmetrized convolutions
at a physical point, with scalar-chaos order n and physical order n+1. -/
theorem physicalPartialCoefficient_energy_summable (t : ℝ≥0) (x : ℝ) :
    Summable (fun n : ℕ => (n.factorial : ℝ) * ‖physicalPartialCoefficient hlo hhi t.2 n x‖^2) := by
  obtain ⟨K, hK, h⟩ := physicalTensor_gamma_factorial_bounds H hlo hhi
  let b := K * (t:ℝ)^(2*H+2)
  let k := fun n : ℕ => if n = 0 then 0 else ‖physicalOrderedTensor hlo hhi t.2 n x‖^2
  apply summable_partial_symm_energy (k := k) (b := b) hlo (mul_nonneg hK.le (Real.rpow_nonneg t.2 _))
  · intro n
    dsimp only [k]
    split <;> positivity
  · exact fun _ => sq_nonneg _
  · intro n
    cases n with
    | zero => simp [k]
    | succ n =>
      simpa only [k, Nat.succ_ne_zero, ite_false, b, mul_pow,
          Real.rpow_mul_natCast (show 0 ≤ (t:ℝ) from t.2)] using (h (n+1) (by omega) t t.2 x).2.2
  · intro n
    simp only [k, Nat.succ_ne_zero, ite_false]
    exact pow_le_pow_left₀ (norm_nonneg _) (physicalPartialTensor_norm_le hlo hhi t.2 n x) 2

/-- The n-th vector-valued multiple integral uses the first n coordinates
of the physical kernel of degree n+1, retaining the output direction. -/
def physicalVectorChaosTerm (n : ℕ) (t : ℝ≥0) (x : ℝ) : ObservableL2 W (spectralSpace H) :=
  vectorSpectralIntegral W hhi n (physicalPartialCoefficient hlo hhi t.2 n x)

/-- The spectral candidate for the time-integrated physical convolution. -/
def physicalVectorChaosCandidate (t : ℝ≥0) (x : ℝ) : ObservableL2 W (spectralSpace H) :=
  ∑' n, physicalVectorChaosTerm W hlo hhi n t x

private theorem vector_sum_of_weighted_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (g : ∀ n : ℕ, vectorHomogeneousChaos W E n)
    (h : Summable (fun n => (n.factorial : ℝ) * ‖g n‖^2)) :
    Summable (fun n => Real.sqrt (n.factorial : ℝ) • (g n).val) := by
  have hs := (orthogonal_series_iff_weighted_kernel_sq (E := ↥(ObservableL2 W E))
    (G := fun n : ℕ => ↥(vectorHomogeneousChaos W E n)) (vectorHomogeneousChaos_orthogonal (E := E) W) g).mpr h
  exact hs.congr fun n => by rw [map_smul]; rfl

theorem physicalVectorChaosTerm_hasSum (t : ℝ≥0) (x : ℝ) :
    HasSum (fun n => physicalVectorChaosTerm W hlo hhi n t x) (physicalVectorChaosCandidate W hlo hhi t x) := by
  let f := fun n => physicalPartialCoefficient hlo hhi t.2 n x
  let g := fun n => vectorSpectralEquiv W hhi n (f n)
  have hs : Summable (fun n => (n.factorial : ℝ) * ‖g n‖^2) := by
    simpa only [g, LinearIsometryEquiv.norm_map] using physicalPartialCoefficient_energy_summable hlo hhi t x
  exact (vector_sum_of_weighted_energy W g hs).hasSum

theorem physicalVectorChaosCandidate_coefficient (t : ℝ≥0) (x : ℝ) (n : ℕ) :
    vectorSpectralCoefficient W hhi n (physicalVectorChaosCandidate W hlo hhi t x) =
      physicalPartialCoefficient hlo hhi t.2 n x :=
  vectorSpectralCoefficient_of_hasSum W hhi (physicalVectorChaosTerm_hasSum W hlo hhi t x) n

theorem physicalVectorChaosCandidate_norm_sq (t : ℝ≥0) (x : ℝ) :
    ‖physicalVectorChaosCandidate W hlo hhi t x‖^2 =
      ∑' n : ℕ, (n.factorial : ℝ) * ‖physicalPartialCoefficient hlo hhi t.2 n x‖^2 := by
  simpa only [physicalVectorChaosCandidate_coefficient] using
    (vectorSpectralCoefficient_expansion W hhi (physicalVectorChaosCandidate W hlo hhi t x)).2.tsum_eq.symm

end WXZ
