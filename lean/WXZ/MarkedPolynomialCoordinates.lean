import WXZ.MarkedGraphMoments

/-! Polynomial functions of all local anchors and pair tests. A single
continuous statistic evaluates their product under both sampling laws. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation.TestGraph
variable {V E X : Type*} [MeasurableSpace X]

theorem measurable_observable (G : TestGraph V E) (f : V → LocalTest) (K : SampleKernel X)
    (η : Measure X) [SFinite η] (j : V ⊕ E) : Measurable (fun x => G.observable f K η x j) := by
  cases j with
  | inl v => exact (K.measurable_anchor η (f v)).comp (measurable_pi_apply v)
  | inr e =>
    have h : Measurable (fun x : V → X => (x (G.src e),x (G.dst e))) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (K.measurable _).comp h

theorem observable_bound (G : TestGraph V E) (f : V → LocalTest) (K : SampleKernel X)
    (η : Measure X) [IsProbabilityMeasure η] (x : V → X) (j : V ⊕ E) :
    ‖G.observable f K η x j‖ ≤ ‖((Sum.elim f G.test) j).toBoundedContinuousFunction‖ := by
  cases j with
  | inl v => exact K.bound_anchor η (f v) _
  | inr e => exact K.bound _ _ _

private theorem integral_product_polys {I A : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A] (η : Measure A)
    [IsFiniteMeasure η] (Y : A → I → ℝ) (hY : ∀ i, Measurable (fun x => Y x i))
    (B : I → ℝ) (hb : ∀ x i, ‖Y x i‖ ≤ B i) (P : I → Polynomial ℝ) :
    (∫ x, ∏ i, (P i).eval (Y x i) ∂η) =
      ∑ k : (∀ i, (P i).support), (∏ i, (P i).coeff (k i)) *
        ∫ x, ∏ i, (Y x i)^(k i : ℕ) ∂η := by
  classical
  let C := fun k : (∀ i, (P i).support) => ∏ i, (P i).coeff (k i)
  let Z := fun (k : ∀ i, (P i).support) (x : A) => ∏ i, (Y x i)^(k i : ℕ)
  have hZ (k) : Integrable (Z k) η := by
    apply (integrable_const (∏ i, (B i)^(k i : ℕ))).mono'
      (Finset.measurable_prod _ fun i _ => (hY i).pow_const _).aestronglyMeasurable
    refine .of_forall fun x => ?_
    simp only [norm_prod,norm_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb x i) _)
  have hpoly (x : A) (i) : (P i).eval (Y x i) = ∑ k : (P i).support, (P i).coeff k*(Y x i)^(k:ℕ) := by
    rw [← polyCombination_pow,polyCombination]
    exact (Finset.sum_coe_sort (P i).support (fun k => (P i).coeff k*(Y x i)^k)).symm
  have he (x : A) : ∏ i, (P i).eval (Y x i) = ∑ k, C k * Z k x := by
    simp_rw [hpoly,Fintype.prod_sum,Finset.prod_mul_distrib]; rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (hZ k).const_mul (C k))]
  simp only [integral_const_mul,C,Z]

theorem represented_marked_polynomials {ι : Type*} [Countable ι] {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {V E : Type} [Fintype V] [Fintype E] (G : TestGraph V E) (hloop : ∀ e, G.src e ≠ G.dst e)
    (f : V → LocalTest) (P : V ⊕ E → Polynomial ℝ) :
    ∃ F : C(CoordinateClosure,ℝ),
      (∀ ν : ProbabilityMeasure ℝ, F (occupationPoint ν) =
        ∫ x, ∏ i, (P i).eval (G.observable f realKernel ν x i) ∂Measure.pi (fun _ : V => (ν : Measure ℝ))) ∧
      F p = ∫ x, ∏ i, (P i).eval (G.observable f (familyKernel ι) (orbitSampleLaw m μ) x i)
        ∂Measure.pi (fun _ : V => orbitSampleLaw m μ) := by
  classical
  have := orbitSample_probability m μ hm h1
  choose A hA hC using fun k : ∀ i, (P i).support =>
    represented_marked_power hr hm h1 G hloop f (fun i => (k i : ℕ))
  let C := fun k : (∀ i, (P i).support) => ∏ i, (P i).coeff (k i)
  let F : C(CoordinateClosure,ℝ) := ∑ k, C k • A k
  refine ⟨F,fun ν => ?_,?_⟩
  · rw [integral_product_polys _ _ (G.measurable_observable f realKernel ν) _ (G.observable_bound f realKernel ν) P]
    simp [F,C,ContinuousMap.sum_apply,hA]
  · rw [integral_product_polys _ _ (G.measurable_observable f (familyKernel ι) _) _ (G.observable_bound f (familyKernel ι) _) P]
    simp [F,C,ContinuousMap.sum_apply,hC]

end WXZ.Occupation.TestGraph
