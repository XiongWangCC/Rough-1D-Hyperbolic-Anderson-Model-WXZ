import WXZ.VectorChaosPairing
import WXZ.DivergenceTensorTest
import WXZ.WickDualityCharacterization
import WXZ.SpectralWienerItoLowOrder

/-! The divergence raises the order of observable vector-valued chaos by one,
fully symmetrizing the tensor including its output coordinate. -/
noncomputable section
open MeasureTheory
namespace WXZ
variable {cap : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P) (hH : H < cap)

/-- The scalar kernel series of the divergence has no constant component. -/
def divergenceCoefficient (v : ObservableL2 W (spectralSpace H)) :
    (k : ℕ) → symmetricSpectralPower H k
  | 0 => 0
  | n+1 => symmetrizePartialSpectralPower (vectorSpectralCoefficient W hH n v)

private theorem partial_diagonal_pair (n : ℕ) (h : spectralSpace H) (f : partialSpectralPower H n) :
    inner ℝ (spectralDiagonalTensor (n+1) h) (symmetrizePartialSpectralPower f) =
      inner ℝ (partialSpectralGenerator n (h,h)) f := by
  change inner ℝ (spectralDiagonalTensor (n+1) h).val (symmetrizeKernel (spectralMeasure H) f.val) = _
  rw [diagonal_inner_symmetrizeKernel]
  have he : Fin.snoc (fun _ : Fin n => h) h = (fun _ : Fin (n+1) => h) := by
    funext i
    exact Fin.lastCases (by simp) (fun j => by simp) i
  change inner ℝ (spectralPureTensor _) f.val = inner ℝ (spectralPureTensor (Fin.snoc _ _)) f.val
  rw [he]

theorem vectorSpectralCoefficient_pairing (v : ObservableL2 W (spectralSpace H))
    (m : ℕ) (u : partialSpectralPower H m) :
    inner ℝ (vectorSpectralIntegral W hH m u) v =
      (m.factorial : ℝ) * inner ℝ u (vectorSpectralCoefficient W hH m v) := by
  exact vectorSpectral_expansion_pairing W hH (vectorSpectralCoefficient_expansion W hH v).1 m u

private theorem scalar_wick_pair (h : spectralSpace H) (n : ℕ) (z : Lp ℝ 2 P) :
    inner ℝ (spectralWienerIto W hH n (spectralDiagonalTensor n h)) z =
      ∫ ω, z ω * wickPower W h n ω ∂P := by
  rw [spectralWienerIto_diagonal, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wickPowerLp_ae W h n] with ω hw
  simp [hw]

private theorem vector_wick_pair (h : spectralSpace H) (n : ℕ) (v : ObservableL2 W (spectralSpace H)) :
    inner ℝ (vectorSpectralIntegral W hH n (partialSpectralGenerator n (h,h))) v =
      ∫ ω, wickPower W h n ω * inner ℝ h (v.val ω) ∂P := by
  rw [vectorSpectralIntegral_generator]
  change inner ℝ (vectorWickPower W n (h,h)).val v.val = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorWickPower_ae W n h h] with ω hw
  rw [hw, real_inner_smul_left]

set_option maxHeartbeats 1000000 in
private theorem wickDirectional_iff_coefficients {v : ObservableL2 W (spectralSpace H)} {z : Lp ℝ 2 P}
    {f : (k : ℕ) → symmetricSpectralPower H k}
    (hf : HasSum (fun n => spectralWienerIto W hH n (f n)) z) :
    WickDirectionalDuality W v.val z ↔ f = divergenceCoefficient W hH v := by
  have hc (h : spectralSpace H) : (∫ ω, z ω ∂P) = inner ℝ (spectralDiagonalTensor 0 h) (f 0) := by
    have eqn := spectralWienerIto_expansion_pairing W hH hf 0 (spectralDiagonalTensor 0 h)
    rw [scalar_wick_pair] at eqn
    simpa [wickPower, Hermite.varianceHermite] using eqn
  have hn (h : spectralSpace H) (k : ℕ) :
      ((∫ ω, z ω * wickPower W h (k+1) ω ∂P) =
       (k+1 : ℕ) * ∫ ω, wickPower W h k ω * inner ℝ h (v.val ω) ∂P) ↔
        inner ℝ (spectralDiagonalTensor (k+1) h) (f (k+1)) =
        inner ℝ (spectralDiagonalTensor (k+1) h) (divergenceCoefficient W hH v (k+1)) := by
    rw [← scalar_wick_pair W hH, ← vector_wick_pair W hH, spectralWienerIto_expansion_pairing W hH hf,
      vectorSpectralCoefficient_pairing]
    change _ ↔ _ = inner ℝ _ (symmetrizePartialSpectralPower _)
    rw [partial_diagonal_pair, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
      mul_right_inj' (by exact_mod_cast Nat.succ_ne_zero k : ((k+1 : ℕ) : ℝ) ≠ 0),
      mul_right_inj' (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial : ℝ) ≠ 0)]
  constructor
  · rintro ⟨hz, ht⟩
    funext k
    apply symmetricTensor_eq_of_diagonal_inner
    intro h
    cases k with
    | zero => simpa [divergenceCoefficient, ← hc h] using hz
    | succ k => exact (hn h k).mp (ht h k)
  · rintro rfl
    refine ⟨?_, fun h n => (hn h n).mpr rfl⟩
    simp [hc (0 : spectralSpace H), divergenceCoefficient]

/-- For observable inputs and outputs the entire graph agrees with the concrete
Wiener–Itô series, including necessity of convergence and the value of its sum. -/
theorem GaussianDivergence.graph_iff_chaosSeries (δ : GaussianDivergence W)
    (v : ObservableL2 W (spectralSpace H)) (z : NoiseL2 W) :
    (∃ hv : v.val ∈ δ.operator.domain, δ.operator ⟨v.val,hv⟩ = z.val) ↔
      HasSum (fun n => spectralWienerIto W hH n (divergenceCoefficient W hH v n)) z.val := by
  obtain ⟨f, hf, _⟩ := exists_spectralWienerIto_expansion W hH z
  rw [δ.graph_iff_wickDirectionalDuality]
  have hv : NoiseObservable W v.val := v.property
  have hz : NoiseObservable W z.val := z.property
  simp only [hv, hz, true_and]
  rw [wickDirectional_iff_coefficients W hH hf]
  exact ⟨fun he => he ▸ hf, fun h => spectralWienerIto_expansion_unique W hH hf h⟩

theorem GaussianDivergence.domain_iff_chaosSummable (δ : GaussianDivergence W)
    (v : ObservableL2 W (spectralSpace H)) :
    v.val ∈ δ.operator.domain ↔
      Summable (fun n => spectralWienerIto W hH n (divergenceCoefficient W hH v n)) := by
  let f := divergenceCoefficient W hH v
  constructor
  · intro hv
    let z := δ.operator ⟨v.val,hv⟩
    have hz : NoiseObservable W z := ((δ.graph_iff v.val z).mp ⟨hv,rfl⟩).2.1
    exact ((δ.graph_iff_chaosSeries W hH v ⟨z,hz⟩).mp ⟨hv,rfl⟩).summable
  · intro hs
    let z := ∑' n, spectralWienerIto W hH n (f n)
    have hz : z ∈ NoiseL2 W := by
      have hclosed : IsClosed (NoiseL2 W : Set (Lp ℝ 2 P)) := isClosed_aestronglyMeasurable W.noiseSigma_le
      apply hclosed.mem_of_tendsto hs.hasSum
      apply Filter.Eventually.of_forall
      intro s
      apply Submodule.sum_mem
      intro n _
      obtain ⟨y,hy⟩ := spectralWienerIto_mem_homogeneousChaos W hH n (f n)
      exact hy ▸ y.val.property
    exact ((δ.graph_iff_chaosSeries W hH v ⟨z,hz⟩).mpr hs.hasSum).choose

end WXZ
