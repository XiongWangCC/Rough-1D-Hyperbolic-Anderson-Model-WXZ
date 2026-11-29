import WXZ.PolynomialAnchorTests

/-! In a represented family the joined term sees only pairs from the same
orbit. The product of the marginal statistics also sees distinct copies. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation

private theorem combination_tsum {ι : Type*} (P : Polynomial ℝ) {v : ℕ → ι → ℝ}
    (hs : ∀ n, Summable (v n)) :
    polyCombination P (fun n => ∑' j, v n j) = ∑' j, polyCombination P (fun n => v n j) := by
  unfold polyCombination
  rw [Summable.tsum_finsetSum (fun i _ => (hs i).mul_left (P.coeff i))]
  simp only [tsum_mul_left]

private theorem summable_combination {ι : Type*} (P : Polynomial ℝ) {v : ℕ → ι → ℝ}
    (hs : ∀ n, Summable (v n)) : Summable (fun j => polyCombination P (fun n => v n j)) :=
  summable_sum (fun i _ => (hs i).mul_left (P.coeff i))

private theorem component_summable {ι : Type*} (m : ι → ℝ≥0) (μ : ι → ProbabilityMeasure ℝ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1) (q : RelativeTest) :
    Summable (fun j => testIntegral q (m j • (μ j : Measure ℝ))) := by
  have he (j) : (m j • (μ j : Measure ℝ)).real univ = (m j:ℝ) := by simp [Measure.real,Measure.smul_apply]
  exact (family_test_bound _ (by simpa only [he] using hm) (by simpa only [he] using h1) q).1

theorem marginal_family {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1) (f : LocalTest) (P : Polynomial ℝ) :
    marginalTest f P p = (1-∑' j, (m j:ℝ))*P.eval 0 +
      ∑' j, (m j:ℝ)*marginalIntegral f P (m j) (μ j) := by
  let C := fun n j => (m j:ℝ) * ((m j:ℝ)^n * powerCoordinate f.continuous f.hasCompactSupport n (occupationPoint (μ j)))
  have hC (k : ℕ) (j) : C (k+1) j = testIntegral (anchoredPowerTest f.continuous f.hasCompactSupport k)
      (m j • (μ j : Measure ℝ)) := by
    rw [testIntegral_smul]; let t := testIntegral (anchoredPowerTest f.continuous f.hasCompactSupport k) (μ j)
    change (m j:ℝ)*((m j:ℝ)^(k+1)*t) = (m j:ℝ)^((k+1)+1)*t
    rw [pow_succ]; ring
  have hs (n) : Summable (C n) := by
    cases n with
    | zero => simpa [C,powerCoordinate] using hm
    | succ k => simpa only [funext (hC k)] using component_summable m μ hm h1 (anchoredPowerTest f.continuous f.hasCompactSupport k)
  let d := 1-∑' j, (m j:ℝ)
  have he (n) : powerCoordinate f.continuous f.hasCompactSupport n p = d*(0:ℝ)^n + ∑' j, C n j := by
    cases n with
    | zero => simp [powerCoordinate,d,C]
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k),mul_zero,zero_add,hC]
      exact hr _
  unfold marginalTest
  simp_rw [he]
  rw [show polyCombination P (fun n => d*0^n+∑' j, C n j) =
      polyCombination P (fun n => d*0^n) + polyCombination P (fun n => ∑' j, C n j) by
    simp [polyCombination,mul_add,Finset.sum_add_distrib],polyCombination_scale,polyCombination_pow,combination_tsum P hs]
  congr 1
  exact tsum_congr fun j => by dsimp only [C]; rw [polyCombination_scale,marginalIntegral_expand]

theorem near_family {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1)
    (h f g : LocalTest) (P Q : Polynomial ℝ) :
    nearTest h f g P Q p = ∑' j, (m j:ℝ)^2*nearIntegral h f g P Q (m j) (μ j) := by
  let q := joinedTest h.continuous h.hasCompactSupport f.continuous f.hasCompactSupport g.continuous g.hasCompactSupport
  let C := fun n k j => testIntegral (q n k) (m j • (μ j : Measure ℝ))
  have hs (n k) : Summable (C n k) := component_summable m μ hm h1 _
  change polyCombination P (fun n => polyCombination Q (fun k => (p.val (q n k)).val)) = _
  have hv (n k) := hr (q n k)
  simp_rw [hv]
  change polyCombination P (fun n => polyCombination Q (fun k => ∑' j, C n k j)) = _
  simp_rw [combination_tsum Q (hs _)]
  rw [combination_tsum P (fun n => summable_combination Q (hs n))]
  apply tsum_congr
  intro j
  have he (n k) : C n k j = (m j:ℝ)^2*((m j:ℝ)^(n+k)*testIntegral (q n k) (μ j)) := by
    dsimp only [C]; rw [testIntegral_smul]; change (m j:ℝ)^((n+k)+2)*_ = _
    rw [pow_add (m j:ℝ) (n+k) 2]; ring
  simp_rw [he,polyCombination_scale]
  rw [nearIntegral_expand]

end WXZ.Occupation
