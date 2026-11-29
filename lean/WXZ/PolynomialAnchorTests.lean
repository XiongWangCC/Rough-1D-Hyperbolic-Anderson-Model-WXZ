import WXZ.TwoAnchorCoordinates
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Polynomial tests of local occupation values. The joined statistics retain
a compact cutoff in the relative distance between the two sampled centers. -/
noncomputable section
open MeasureTheory Set Filter
open scoped CompactlySupported BoundedContinuousFunction NNReal
namespace WXZ.Occupation

abbrev LocalTest := C_c(ℝ, ℝ)

def polyCombination (P : Polynomial ℝ) (v : ℕ → ℝ) := ∑ i ∈ P.support, P.coeff i * v i

theorem polyCombination_pow (P : Polynomial ℝ) (x : ℝ) :
    polyCombination P (fun i => x^i) = P.eval x := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum_def]; rfl

theorem polyCombination_scale (P : Polynomial ℝ) (c : ℝ) (v : ℕ → ℝ) :
    polyCombination P (fun i => c*v i) = c*polyCombination P v := by
  simp only [polyCombination,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem polyCombination_sum {ι : Type*} (P : Polynomial ℝ) (s : Finset ι) (v : ι → ℕ → ℝ) :
    polyCombination P (fun i => ∑ j ∈ s, v j i) = ∑ j ∈ s, polyCombination P (v j) := by
  simp only [polyCombination,Finset.mul_sum]; rw [Finset.sum_comm]

private theorem polyCombination_integral {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (P : Polynomial ℝ)
    (v : ℕ → α →ᵇ ℝ) :
    polyCombination P (fun i => ∫ x, v i x ∂μ) =
      ∫ x, polyCombination P (fun i => v i x) ∂μ := by
  unfold polyCombination
  rw [integral_finsetSum _ (fun i _ => (v i |>.integrable μ).const_mul _)]
  simp only [integral_const_mul]

def polynomialBCF {α : Type*} [TopologicalSpace α] (P : Polynomial ℝ)
    (X : α →ᵇ ℝ) : α →ᵇ ℝ := ∑ i ∈ P.support, P.coeff i • (X^i)

@[simp] theorem polynomialBCF_apply {α : Type*} [TopologicalSpace α] (P : Polynomial ℝ)
    (X : α →ᵇ ℝ) (x : α) : polynomialBCF P X x = P.eval (X x) := by
  simpa [polynomialBCF,polyCombination,BoundedContinuousFunction.coe_pow,smul_eq_mul]
    using polyCombination_pow P (X x)

theorem polynomial_mixed_integral {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (P Q : Polynomial ℝ)
    (K X Y : α →ᵇ ℝ) :
    polyCombination P (fun i => polyCombination Q (fun j => ∫ x, K x * X x^i * Y x^j ∂μ)) =
      ∫ x, K x * P.eval (X x) * Q.eval (Y x) ∂μ := by
  have hQ (i : ℕ) : polyCombination Q (fun j => ∫ x, K x * X x^i * Y x^j ∂μ) =
      ∫ x, K x * X x^i * Q.eval (Y x) ∂μ := by
    apply (polyCombination_integral μ Q (fun j => K * X^i * Y^j)).trans
    apply integral_congr_ae
    filter_upwards with x
    change polyCombination Q (fun j => K x * X x^i * Y x^j) = _
    rw [polyCombination_scale,polyCombination_pow]
  simp_rw [hQ]
  simp_rw [← polynomialBCF_apply Q Y]
  apply (polyCombination_integral μ P (fun i => K * X^i * polynomialBCF Q Y)).trans
  apply integral_congr_ae
  filter_upwards with x
  change polyCombination P (fun i => K x * X x^i * polynomialBCF Q Y x) = _
  simp_rw [polynomialBCF_apply,show ∀ t : ℝ, K x*t*Q.eval (Y x) = (K x*Q.eval (Y x))*t by intro; ring]
  rw [polyCombination_scale,polyCombination_pow]

def anchorFunction (f : LocalTest) (μ : ProbabilityMeasure ℝ) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (anchorValue f μ) (anchorValue_continuous f.continuous f.hasCompactSupport μ)
    ‖f.toBoundedContinuousFunction‖ (fun y => anchorValue_bound f.toBoundedContinuousFunction.norm_coe_le_norm μ y)

def marginalTest (f : LocalTest) (P : Polynomial ℝ) (p : CoordinateClosure) :=
  polyCombination P (fun n => powerCoordinate f.continuous f.hasCompactSupport n p)

def nearTest (h f g : LocalTest) (P Q : Polynomial ℝ) (p : CoordinateClosure) :=
  polyCombination P (fun n => polyCombination Q (fun m =>
    (p.val (joinedTest h.continuous h.hasCompactSupport f.continuous f.hasCompactSupport
      g.continuous g.hasCompactSupport n m)).val))

theorem continuous_marginalTest (f : LocalTest) (P : Polynomial ℝ) : Continuous (marginalTest f P) :=
  continuous_finsetSum _ fun n _ => (continuous_powerCoordinate _ _ n).const_mul _

theorem continuous_nearTest (h f g : LocalTest) (P Q : Polynomial ℝ) : Continuous (nearTest h f g P Q) :=
  continuous_finsetSum _ fun _ _ => (continuous_finsetSum _ fun _ _ =>
    (continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)).const_mul _).const_mul _

def marginalIntegral (f : LocalTest) (P : Polynomial ℝ) (t : ℝ) (μ : ProbabilityMeasure ℝ) :=
  ∫ x, P.eval (t*anchorValue f μ x) ∂(μ : Measure ℝ)

def nearIntegral (h f g : LocalTest) (P Q : Polynomial ℝ) (t : ℝ) (μ : ProbabilityMeasure ℝ) :=
  ∫ z : ℝ × ℝ, h (z.1-z.2)*P.eval (t*anchorValue f μ z.1)*Q.eval (t*anchorValue g μ z.2)
    ∂(μ : Measure ℝ).prod μ

private def leftAnchor (f : LocalTest) (t : ℝ) (μ : ProbabilityMeasure ℝ) : (ℝ × ℝ) →ᵇ ℝ :=
  (t • anchorFunction f μ).compContinuous ⟨_,continuous_fst⟩
private def rightAnchor (f : LocalTest) (t : ℝ) (μ : ProbabilityMeasure ℝ) : (ℝ × ℝ) →ᵇ ℝ :=
  (t • anchorFunction f μ).compContinuous ⟨_,continuous_snd⟩
private def distanceTest (h : LocalTest) : (ℝ × ℝ) →ᵇ ℝ :=
  h.toBoundedContinuousFunction.compContinuous ⟨_,continuous_fst.sub continuous_snd⟩

theorem marginalIntegral_expand (f : LocalTest) (P : Polynomial ℝ) (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    marginalIntegral f P t μ = polyCombination P (fun n => t^n*powerCoordinate f.continuous f.hasCompactSupport n (occupationPoint μ)) := by
  simp_rw [powerCoordinate_eq,← integral_const_mul]
  symm
  have H := polyCombination_integral (μ : Measure ℝ) P (fun n => (t • anchorFunction f μ)^n)
  simp only [BoundedContinuousFunction.coe_pow,Pi.pow_apply,BoundedContinuousFunction.coe_smul,smul_eq_mul,mul_pow] at H
  exact H.trans (integral_congr_ae (.of_forall fun x => by
    change polyCombination P (fun n => t^n*(anchorValue f μ x)^n) = _
    simp_rw [← mul_pow,polyCombination_pow]))

theorem nearIntegral_expand (h f g : LocalTest) (P Q : Polynomial ℝ) (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    nearIntegral h f g P Q t μ = polyCombination P (fun n => polyCombination Q (fun m =>
      t^(n+m)*testIntegral (joinedTest h.continuous h.hasCompactSupport f.continuous f.hasCompactSupport
        g.continuous g.hasCompactSupport n m) μ)) := by
  symm
  apply Eq.trans _ (polynomial_mixed_integral ((μ : Measure ℝ).prod μ) P Q (distanceTest h)
    (leftAnchor f t μ) (rightAnchor g t μ))
  congr 1; funext n; congr 1; funext m
  let X := leftAnchor f 1 μ
  let Y := rightAnchor g 1 μ
  let K := distanceTest h
  have hI := (K*X^n*Y^m).integrable ((μ : Measure ℝ).prod μ)
  have he := integral_prod (fun z : ℝ × ℝ => h (z.1-z.2)*anchorValue f μ z.1^n*anchorValue g μ z.2^m)
    (μ := (μ : Measure ℝ)) (ν := (μ : Measure ℝ)) (by
      convert hI using 1; funext z
      change _ = h (z.1-z.2)*(1*anchorValue f μ z.1)^n*(1*anchorValue g μ z.2)^m
      simp)
  rw [joinedTest_integral]
  apply (congrArg (t^(n+m)*·) he.symm).trans
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change _ = h (z.1-z.2)*(t*anchorValue f μ z.1)^n*(t*anchorValue g μ z.2)^m
  simp only [pow_add,mul_pow]; ring

theorem marginalTest_actual (f : LocalTest) (P : Polynomial ℝ) (μ : ProbabilityMeasure ℝ) :
    marginalTest f P (occupationPoint μ) = marginalIntegral f P 1 μ := by
  simp only [marginalIntegral_expand,one_pow,one_mul,marginalTest]

theorem nearTest_actual (h f g : LocalTest) (P Q : Polynomial ℝ) (μ : ProbabilityMeasure ℝ) :
    nearTest h f g P Q (occupationPoint μ) = nearIntegral h f g P Q 1 μ := by
  simp only [nearIntegral_expand,one_pow,one_mul]; rfl

theorem integrable_marginal (f : LocalTest) (P : Polynomial ℝ) (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    Integrable (fun x => P.eval (t*anchorValue f μ x)) (μ : Measure ℝ) := by
  change Integrable (fun x => P.eval ((t • anchorFunction f μ) x)) _
  simpa only [funext (polynomialBCF_apply P (t • anchorFunction f μ))] using
    (polynomialBCF P (t • anchorFunction f μ)).integrable (μ : Measure ℝ)

theorem integrable_near (h f g : LocalTest) (P Q : Polynomial ℝ) (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    Integrable (fun z : ℝ × ℝ => h (z.1-z.2)*P.eval (t*anchorValue f μ z.1)*Q.eval (t*anchorValue g μ z.2))
      ((μ : Measure ℝ).prod μ) := by
  have hh := (distanceTest h * polynomialBCF P (leftAnchor f t μ) * polynomialBCF Q (rightAnchor g t μ)).integrable
    ((μ : Measure ℝ).prod μ)
  change Integrable (fun z => distanceTest h z * P.eval (leftAnchor f t μ z) * Q.eval (rightAnchor g t μ z)) _
  simpa only [BoundedContinuousFunction.coe_mul,Pi.mul_def,funext (polynomialBCF_apply P _),funext (polynomialBCF_apply Q _)] using hh

theorem integrable_product_anchors (f g : LocalTest) (P Q : Polynomial ℝ) (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    Integrable (fun z : ℝ × ℝ => P.eval (t*anchorValue f μ z.1)*Q.eval (t*anchorValue g μ z.2))
      ((μ : Measure ℝ).prod μ) := by
  change Integrable (fun z => P.eval (leftAnchor f t μ z) * Q.eval (rightAnchor g t μ z)) _
  simpa only [BoundedContinuousFunction.coe_mul,Pi.mul_def,funext (polynomialBCF_apply P _),funext (polynomialBCF_apply Q _)] using
    (polynomialBCF P (leftAnchor f t μ)*polynomialBCF Q (rightAnchor g t μ)).integrable ((μ : Measure ℝ).prod μ)

end WXZ.Occupation
