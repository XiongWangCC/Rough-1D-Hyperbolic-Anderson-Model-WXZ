import WXZ.PhysicalChaosSeries
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Joint strong measurability in nonnegative time and space of the physical
Fourier tensors, their Wiener–Itô integrals, and the L² chaos sum. -/

noncomputable section
open MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal NNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

private theorem stronglyMeasurable_of_dist {A E : Type*} [MeasurableSpace A]
    [MetricSpace E] [SecondCountableTopology E] {F : A → E}
    (hd : ∀ y : E, Measurable (fun a => dist (F a) y)) : StronglyMeasurable F := by
  borelize E
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro U hU
  choose r hr hsub using fun x : U => Metric.isOpen_iff.mp hU x.val x.property
  let B (x : U) := ball x.val (r x)
  have hUeq : (⋃ x : U, B x) = U := by
    apply Set.Subset.antisymm (iUnion_subset hsub)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨T, hT, hcover⟩ := isOpen_iUnion_countable B (fun _ => isOpen_ball)
  rw [← hUeq, ← hcover]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hT fun y _ => measurableSet_lt (hd y.val) measurable_const

/-- A jointly Borel representative gives a strongly measurable map into
separable L². Distances to fixed L² vectors are measurable parameter integrals. -/
theorem stronglyMeasurable_l2_of_joint_rep {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] [SecondCountableTopology (Lp ℂ 2 μ)]
    (K : A → Lp ℂ 2 μ) (F : A × X → ℂ) (hF : Measurable F)
    (hK : ∀ a, ⇑(K a) =ᵐ[μ] fun x => F (a,x)) : StronglyMeasurable K := by
  apply stronglyMeasurable_of_dist
  intro g
  let V (p : A × X) := F p - g p.2
  have hV : Measurable V := hF.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  let p := (2 : ℝ≥0∞)
  have hI : Measurable (fun a : A => ∫⁻ x, ‖V (a,x)‖ₑ ^ p.toReal ∂μ) :=
    (hV.enorm.pow_const p.toReal).lintegral_prod_right'
  have he (a : A) : dist (K a) g = ((∫⁻ x, ‖V (a,x)‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)).toReal := by
    rw [Lp.dist_def]
    have hv : (⇑(K a) - ⇑g) =ᵐ[μ] (fun x => V (a,x)) :=
      (hK a).mono fun x h => congrArg (· - g x) h
    have hva : Measurable (fun x => V (a,x)) := hV.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_congr_ae hv, eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num)
      (by norm_num) (hva.aestronglyMeasurable (μ := μ))]
  simp_rw [he]
  exact (hI.pow_const (1 / p.toReal)).ennreal_toReal

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable {H : ℝ} (hlo : -(1/4 : ℝ) < H) (hhi : H < cap)

private theorem measurable_physicalSymmetricFourier (n : ℕ) :
    Measurable (fun p : (ℝ≥0 × ℝ) × (Fin n → ℝ) =>
      spatialFourier (physicalSymmetricKernel n p.1.1 p.1.2) p.2) := by
  simp_rw [spatialFourier_physicalSymmetricKernel]
  have he : Measurable (fun p : (ℝ≥0 × ℝ) × (Fin n → ℝ) => ((p.1.1 : ℝ), p.2)) := by fun_prop
  have hm := (measurable_symmetrizedSpectralKernel n).comp he
  simp only [Function.comp_def] at hm
  have hphase : Measurable (fun p : (ℝ≥0 × ℝ) × (Fin n → ℝ) => angularPhase (∑ j, p.2 j) p.1.2) := by
    unfold angularPhase
    fun_prop
  exact hphase.mul hm

theorem stronglyMeasurable_physicalSymmetricFourierLp (n : ℕ) :
    StronglyMeasurable (fun p : ℝ≥0 × ℝ => physicalSymmetricFourierLp hlo hhi p.1.2 n p.2) :=
  stronglyMeasurable_l2_of_joint_rep _ _ _ (measurable_physicalSymmetricFourier n)
    (fun p => physicalSymmetricFourierLp_ae hlo hhi p.1.2 n p.2)

theorem stronglyMeasurable_physicalSymmetricTensor (n : ℕ) :
    StronglyMeasurable (fun p : ℝ≥0 × ℝ => physicalSymmetricTensor hlo hhi p.1.2 n p.2) := by
  borelize ↥(KernelL2 (Fin n) (spectralMeasure H))
  exact ((stronglyMeasurable_physicalSymmetricFourierLp hlo hhi n).measurable.subtype_mk).stronglyMeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : SpatialGaussianField H P)

theorem stronglyMeasurable_physicalChaosTerm (n : ℕ) :
    StronglyMeasurable (fun p : ℝ≥0 × ℝ => physicalChaosTerm W hlo hhi n p.1 p.2) :=
  (spectralWienerIto W hhi n).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_physicalSymmetricTensor hlo hhi n)

theorem stronglyMeasurable_physicalChaosCandidate :
    StronglyMeasurable (fun p : ℝ≥0 × ℝ => physicalChaosCandidate W hlo hhi p.1 p.2) :=
  StronglyMeasurable.tsum (fun n => stronglyMeasurable_physicalChaosTerm hlo hhi W n)

end WXZ
