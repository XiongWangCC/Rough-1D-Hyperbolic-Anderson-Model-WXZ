import WXZ.WienerItoDecomposition
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The Wiener–Itô grading for noise-observable random variables with values
in an arbitrary real Hilbert space. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace WXZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℝ} (W : SpatialGaussianField H P)
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Hilbert-valued random variables with a noise-measurable representative. -/
abbrev ObservableL2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  lpMeas E ℝ W.noiseSigma 2 P

instance [CompleteSpace E] : CompleteSpace (ObservableL2 W E) := by
  let : Fact (W.noiseSigma ≤ ‹MeasurableSpace Ω›) := ⟨W.noiseSigma_le⟩
  exact inferInstanceAs (CompleteSpace (lpMeas E ℝ W.noiseSigma 2 P))

/-- Apply a continuous linear map to a noise-measurable random variable. -/
def observableMap (L : E →L[ℝ] F) (X : ObservableL2 W E) : ObservableL2 W F := by
  refine ⟨L.compLpL 2 P X.val, ?_⟩
  obtain ⟨g, hg, hx⟩ := X.property
  exact ⟨fun ω => L (g ω), L.continuous.comp_stronglyMeasurable hg,
    (L.coeFn_compLpL X.val).trans (hx.fun_comp L)⟩

omit [IsProbabilityMeasure P] in
theorem observableMap_ae (L : E →L[ℝ] F) (X : ObservableL2 W E) :
    (observableMap W L X).val =ᵐ[P] fun ω => L (X.val ω) := L.coeFn_compLpL _

/-- A pure order-n Wick polynomial in a fixed target direction. -/
def vectorWickPower (n : ℕ) (p : spectralSpace H × E) : ObservableL2 W E :=
  observableMap W (ContinuousLinearMap.toSpanSingleton ℝ p.2) (observableWickPower W n p.1)

theorem vectorWickPower_ae (n : ℕ) (h : spectralSpace H) (u : E) :
    (vectorWickPower W n (h,u)).val =ᵐ[P] fun ω => wickPower W h n ω • u := by
  filter_upwards [observableMap_ae W (ContinuousLinearMap.toSpanSingleton ℝ u)
    (observableWickPower W n h), wickPowerLp_ae W h n] with ω hv hw
  change (vectorWickPower W n (h,u)).val ω = _ at hv
  rw [hv]
  change wickPowerLp W h n ω • u = _
  rw [hw]

theorem vectorWickPower_pair (n : ℕ) (h : spectralSpace H) (u : E) (X : ObservableL2 W E) :
    inner ℝ (vectorWickPower W n (h,u)) X =
      inner ℝ (observableWickPower W n h) (observableMap W (innerSL ℝ u) X) := by
  change inner ℝ (vectorWickPower W n (h,u)).val X.val =
    inner ℝ (wickPowerLp W h n) (observableMap W (innerSL ℝ u) X).val
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vectorWickPower_ae W n h u, wickPowerLp_ae W h n,
    observableMap_ae W (innerSL ℝ u) X] with ω hv hw hi
  rw [hv, hw, hi, innerSL_apply_apply, real_inner_smul_left, Real.inner_apply]

theorem inner_vectorWickPower (m n : ℕ) (h k : spectralSpace H) (u v : E) :
    inner ℝ (vectorWickPower W m (h,u)) (vectorWickPower W n (k,v)) =
      (if m = n then (m.factorial : ℝ) * (inner ℝ h k)^m else 0) * inner ℝ u v := by
  rw [← inner_wickPowerLp W h k m n]
  change inner ℝ (vectorWickPower W m (h,u)).val (vectorWickPower W n (k,v)).val = _
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [vectorWickPower_ae W m h u, vectorWickPower_ae W n k v,
    wickPowerLp_ae W h m, wickPowerLp_ae W k n] with ω hu hv hh hk
  rw [hu, hv, hh, hk, real_inner_smul_left, real_inner_smul_right, Real.inner_apply]
  ring

/-- The n-th homogeneous chaos with values in E. -/
def vectorHomogeneousChaos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    Submodule ℝ (ObservableL2 W E) :=
  (Submodule.span ℝ (Set.range (vectorWickPower W (E := E) n))).topologicalClosure

instance [CompleteSpace E] (n : ℕ) : CompleteSpace (vectorHomogeneousChaos W E n) := by
  unfold vectorHomogeneousChaos
  infer_instance

theorem vectorHomogeneousChaos_orthogonal :
    OrthogonalFamily ℝ (fun n => vectorHomogeneousChaos W E n)
      (fun n => (vectorHomogeneousChaos W E n).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro m n hmn
  have hs : Submodule.IsOrtho (Submodule.span ℝ (Set.range (vectorWickPower W (E := E) m)))
      (Submodule.span ℝ (Set.range (vectorWickPower W (E := E) n))) := by
    apply Submodule.isOrtho_span.mpr
    rintro _ ⟨⟨h,u⟩, rfl⟩ _ ⟨⟨k,v⟩, rfl⟩
    change inner ℝ (vectorWickPower W m (h,u)) (vectorWickPower W n (k,v)) = 0
    rw [inner_vectorWickPower, ite_eq_right hmn, zero_mul]
  change Submodule.IsOrtho (vectorHomogeneousChaos W E m) (vectorHomogeneousChaos W E n)
  unfold vectorHomogeneousChaos
  rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_closure]
  exact Submodule.topologicalClosure_minimal _ hs (Submodule.isClosed_orthogonal _)


/-- Hilbert-valued Wick polynomial tests separate noise-measurable L² variables.
Strong measurability suffices even when the target Hilbert space is nonseparable. -/
theorem vectorWickPower_totality [CompleteSpace E] (X : ObservableL2 W E)
    (hX : ∀ (h : spectralSpace H) (u : E) (n : ℕ),
      inner ℝ (vectorWickPower W n (h,u)) X = 0) : X = 0 := by
  have hcoord (u : E) : (observableMap W (innerSL ℝ u) X).val = 0 := by
    apply wickPowerLp_totality W _ (observableMap W (innerSL ℝ u) X).property
    intro h n
    rw [real_inner_comm]
    exact (vectorWickPower_pair W n h u X).symm.trans (hX h u n)
  obtain ⟨t, ht, hXt⟩ := (Lp.aestronglyMeasurable X.val).isSeparable_ae_range
  have hae : (X.val : Ω → E) =ᵐ[P] 0 := by
    apply ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht _ hXt
    intro l
    let u := (InnerProductSpace.toDual ℝ E).symm l
    have hz := observableMap_ae W (innerSL ℝ u) X
    rw [hcoord] at hz
    filter_upwards [hz, Lp.coeFn_zero ℝ 2 P] with ω hω hzero
    change l (X.val ω) = 0
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := l)]
    exact hω.symm.trans hzero
  apply Subtype.ext
  exact Lp.ext (hae.trans (Lp.coeFn_zero E 2 P).symm)

/-- The Hilbert-valued homogeneous chaoses exhaust the observable L² space. -/
theorem vectorHomogeneousChaos_total [CompleteSpace E] :
    (⨆ n, vectorHomogeneousChaos W E n).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro X hX
  apply vectorWickPower_totality W X
  intro h u n
  have hm : vectorWickPower W n (h,u) ∈ vectorHomogeneousChaos W E n :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(h,u), rfl⟩)
  exact (Submodule.mem_orthogonal _ _).mp hX _ ((le_iSup (vectorHomogeneousChaos W E) n) hm)

theorem vectorHomogeneousChaos_isHilbertSum [CompleteSpace E] :
    IsHilbertSum ℝ (fun n : ℕ => vectorHomogeneousChaos W E n)
      (fun n => (vectorHomogeneousChaos W E n).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal _ (vectorHomogeneousChaos_orthogonal W)
    (by rw [vectorHomogeneousChaos_total])

/-- Canonical mutually orthogonal chaos components of an E-valued variable. -/
def vectorChaosComponents [CompleteSpace E] :
    ObservableL2 W E ≃ₗᵢ[ℝ] lp (fun n => vectorHomogeneousChaos W E n) 2 :=
  (vectorHomogeneousChaos_isHilbertSum W).linearIsometryEquiv

set_option maxHeartbeats 900000 in
theorem vectorChaosComponents_hasSum [CompleteSpace E] (X : ObservableL2 W E) :
    HasSum (fun n => ((vectorChaosComponents W X n).val : ObservableL2 W E)) X := by
  have hs := (vectorHomogeneousChaos_isHilbertSum W (E := E)).hasSum_linearIsometryEquiv_symm
    (vectorChaosComponents W X)
  change HasSum _ ((vectorChaosComponents W).symm (vectorChaosComponents W X)) at hs
  simpa only [LinearIsometryEquiv.symm_apply_apply, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply]
    using hs

theorem vectorChaosComponents_parseval [CompleteSpace E] (X : ObservableL2 W E) :
    HasSum (fun n => ‖vectorChaosComponents W X n‖^2) (‖X‖^2) := by
  simpa only [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map] using
    lp.hasSum_inner (𝕜 := ℝ) (vectorChaosComponents W X) (vectorChaosComponents W X)

end WXZ
