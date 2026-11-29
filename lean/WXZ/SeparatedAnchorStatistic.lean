import WXZ.TwoAnchorFamily

/-! An open statistic for detecting two centers on different components. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation

def farTest (h f g : LocalTest) (P Q : Polynomial ℝ) (p : CoordinateClosure) :=
  marginalTest f P p * marginalTest g Q p - nearTest h f g P Q p

theorem continuous_farTest (h f g : LocalTest) (P Q : Polynomial ℝ) :
    Continuous (farTest h f g P Q) :=
  ((continuous_marginalTest f P).mul (continuous_marginalTest g Q)).sub (continuous_nearTest h f g P Q)

theorem farTest_actual (h f g : LocalTest) (P Q : Polynomial ℝ) (μ : ProbabilityMeasure ℝ) :
    farTest h f g P Q (occupationPoint μ) = ∫ z : ℝ × ℝ,
      (1-h (z.1-z.2))*P.eval (anchorValue f μ z.1)*Q.eval (anchorValue g μ z.2)
      ∂(μ : Measure ℝ).prod μ := by
  simp only [farTest,marginalTest_actual,nearTest_actual,marginalIntegral,nearIntegral,one_mul]
  rw [← integral_prod_mul,← integral_sub]
  · exact integral_congr_ae (.of_forall fun z => by dsimp; ring)
  · simpa only [one_mul] using integrable_product_anchors f g P Q 1 μ
  · simpa using integrable_near h f g P Q 1 μ

private theorem off_diagonal_le {ι : Type*} {A B D : ι → ℝ} (hA : Summable A) (hB : Summable B)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (hd : ∀ i, 0 ≤ D i) (hdiag : ∀ i, D i ≤ A i*B i) {j k : ι} (hne : j ≠ k) :
    A j*B k + ∑' i, D i ≤ (∑' i, A i)*(∑' i, B i) := by
  classical
  let E := fun i => if i = j then A j * B k else 0
  have hE : Summable E := summable_of_ne_finset_zero (s := {j}) (fun i hi => ite_eq_right (by simpa using hi))
  have htB (i) := hB.le_tsum i (fun i _ => hb i)
  have hsumD := Summable.of_nonneg_of_le hd (fun i => (hdiag i).trans
    (mul_le_mul_of_nonneg_left (htB i) (ha i))) (hA.mul_right (∑' i, B i))
  have hpair : B k + B j ≤ ∑' i, B i := by
    simpa [hne,add_comm] using hB.sum_le_tsum ({j,k} : Finset ι) (fun i _ => hb i)
  have hx (i) : E i + D i ≤ A i*(∑' i, B i) := by
    by_cases he : i = j
    · subst i
      simp only [E,ite_true]
      calc
        _ ≤ A j*B k + A j*B j := add_le_add_right (hdiag j) _
        _ = A j*(B k+B j) := (mul_add ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hpair (ha j)
    · simpa only [E,ite_eq_right he,zero_add] using (hdiag i).trans (mul_le_mul_of_nonneg_left (htB i) (ha i))
  have h := (hE.add hsumD).tsum_le_tsum hx (hA.mul_right _)
  simpa only [hE.tsum_add hsumD,E,tsum_ite_eq,tsum_mul_right] using h

/-- The distinct-index lower bound remains valid for equal normalized profiles
carried by separate indices. It is uniform in the cutoff as long as 0 ≤ h ≤ 1. -/
theorem farTest_dominates_pair {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j:ℝ))) (h1 : ∑' j, (m j:ℝ) ≤ 1)
    (h f g : LocalTest) (hh : ∀ s, h s ∈ Icc (0:ℝ) 1) (P Q : Polynomial ℝ)
    (hp0 : 0 ≤ P.eval 0) (hq0 : 0 ≤ Q.eval 0)
    (hp : ∀ i x, P.eval ((m i:ℝ)*anchorValue f (μ i) x) ∈ Icc (0:ℝ) 1)
    (hq : ∀ i x, Q.eval ((m i:ℝ)*anchorValue g (μ i) x) ∈ Icc (0:ℝ) 1)
    {j k : ι} (hne : j ≠ k) :
    ((m j:ℝ)*marginalIntegral f P (m j) (μ j))*((m k:ℝ)*marginalIntegral g Q (m k) (μ k)) ≤
      farTest h f g P Q p := by
  let A := fun i => (m i:ℝ)*marginalIntegral f P (m i) (μ i)
  let B := fun i => (m i:ℝ)*marginalIntegral g Q (m i) (μ i)
  let D := fun i => (m i:ℝ)^2*nearIntegral h f g P Q (m i) (μ i)
  have bounds (v : LocalTest) (R : Polynomial ℝ)
      (hb : ∀ i x, R.eval ((m i:ℝ)*anchorValue v (μ i) x) ∈ Icc (0:ℝ) 1) (i) :
      (m i:ℝ)*marginalIntegral v R (m i) (μ i) ∈ Icc (0:ℝ) (m i:ℝ) := by
    refine ⟨mul_nonneg (m i).coe_nonneg (integral_nonneg (fun x => (hb i x).1)),?_⟩
    have hu : marginalIntegral v R (m i) (μ i) ≤ 1 := by
      simpa [marginalIntegral] using integral_mono (integrable_marginal v R (m i) (μ i)) (integrable_const (1:ℝ)) (fun x => (hb i x).2)
    simpa using mul_le_mul_of_nonneg_left hu (m i).coe_nonneg
  have hA := bounds f P hp
  have hB := bounds g Q hq
  have hD (i) : 0 ≤ D i := mul_nonneg (sq_nonneg _) (integral_nonneg
    (fun z => mul_nonneg (mul_nonneg (hh _).1 (hp i _).1) (hq i _).1))
  have hdiag (i) : D i ≤ A i*B i := by
    have hi : nearIntegral h f g P Q (m i) (μ i) ≤
        marginalIntegral f P (m i) (μ i)*marginalIntegral g Q (m i) (μ i) := by
      unfold marginalIntegral
      rw [← integral_prod_mul]
      apply integral_mono (integrable_near ..) (integrable_product_anchors f g P Q (m i) (μ i))
      intro z
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hh _).2 (hp i _).1).trans_eq (one_mul _)) (hq i _).1
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (by dsimp [A,B]; ring)
  have hu := off_diagonal_le (Summable.of_nonneg_of_le (fun i => (hA i).1) (fun i => (hA i).2) hm)
    (Summable.of_nonneg_of_le (fun i => (hB i).1) (fun i => (hB i).2) hm)
    (fun i => (hA i).1) (fun i => (hB i).1) hD hdiag hne
  rw [farTest,marginal_family hr hm h1,marginal_family hr hm h1,near_family hr hm h1]
  apply le_sub_iff_add_le.mpr
  apply hu.trans
  exact mul_le_mul (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h1) hp0))
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h1) hq0)) (tsum_nonneg (fun i => (hB i).1))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr h1) hp0) (tsum_nonneg (fun i => (hA i).1)))

end WXZ.Occupation
