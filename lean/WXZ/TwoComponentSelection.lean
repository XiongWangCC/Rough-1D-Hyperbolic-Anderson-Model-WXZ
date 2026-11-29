import WXZ.SeparatedAnchorStatistic

/-! Simultaneous detection of two distinct positive-mass components. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WXZ.Occupation

/-- A quadratic polynomial equal to one at the specified local value and
uniformly below one for the entire rejected half interval. -/
private theorem peak_polynomial {M v z : ℝ} (hv : |v| ≤ M) (hz : z < v) :
    ∃ (P : Polynomial ℝ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ P.eval v = 1 ∧
      (∀ x : ℝ, |x| ≤ M → P.eval x ∈ Icc (0:ℝ) 1) ∧
      ∀ x : ℝ, x ≤ z → P.eval x ≤ r := by
  let D := 2*M+1
  have hM : 0 ≤ M := (abs_nonneg _).trans hv
  have hD : 0 < D := by dsimp [D]; linarith
  let P : Polynomial ℝ := 1 - ((Polynomial.X - Polynomial.C v)*Polynomial.C D⁻¹)^2
  have he (x : ℝ) : P.eval x = 1-((x-v)/D)^2 := by simp [P,div_eq_mul_inv]
  let e := min (1/2:ℝ) ((v-z)/D)
  have hepos : 0 < e := lt_min (by norm_num) (div_pos (sub_pos.mpr hz) hD)
  have he1 : e ≤ 1/2 := min_le_left ..
  refine ⟨P,1-e^2,by nlinarith [mul_nonneg hepos.le (show 0 ≤ 1-e by linarith)],
    by nlinarith [sq_pos_of_pos hepos],by simp [he],?_,?_⟩
  · intro x hx
    rw [he]
    have hh := (abs_sub_le x 0 v).trans (by simpa using add_le_add hx hv : |x-0| + |0-v| ≤ M+M)
    have hd : |(x-v)/D| ≤ 1 := by
      rw [abs_div,abs_of_pos hD,div_le_one hD]; dsimp [D]; linarith
    exact ⟨by nlinarith [sq_abs ((x-v)/D),mul_nonneg (abs_nonneg ((x-v)/D)) (sub_nonneg.mpr hd)],by nlinarith [sq_nonneg ((x-v)/D)]⟩
  · intro x hx
    rw [he]
    have hb : e ≤ (v-x)/D := (min_le_right ..).trans (div_le_div_of_nonneg_right (by linarith) hD.le)
    have hh := pow_le_pow_left₀ hepos.le hb 2
    rw [show (x-v)/D = -((v-x)/D) by ring,neg_sq]; linarith

private theorem peak_integral_lower (f : LocalTest) (P : Polynomial ℝ) (μ : ProbabilityMeasure ℝ)
    (m : ℝ) {y θ : ℝ} (hy : y ∈ (μ : Measure ℝ).support)
    (hpeak : P.eval (m*anchorValue f μ y) = 1) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ x, 0 ≤ P.eval (m*anchorValue f μ x)) :
    ∃ c > (0:ℝ), ∀ n : ℕ, c*θ^n ≤ marginalIntegral f (P^n) m μ := by
  let S := {a | θ < P.eval (m*anchorValue f μ a)}
  have hs : IsOpen S := isOpen_lt continuous_const (P.continuous.comp
    ((anchorValue_continuous f.continuous f.hasCompactSupport μ).const_mul _))
  have hm : 0 < (μ : Measure ℝ).real S := ENNReal.toReal_pos
    (ne_of_gt ((Measure.mem_support_iff_forall _).mp hy S (hs.mem_nhds (show y ∈ S by change θ < _; rw [hpeak]; exact hθ1)))) (measure_ne_top _ _)
  refine ⟨_,hm,fun n => ?_⟩
  have hle := integral_mono ((integrable_const (θ^n)).indicator hs.measurableSet)
    (integrable_marginal f (P^n) m μ) (fun a => by
      rw [Polynomial.eval_pow]
      by_cases ha : a ∈ S
      · rw [indicator_of_mem ha]; exact pow_le_pow_left₀ hθ.le (le_of_lt ha) _
      · rw [indicator_of_notMem ha]; exact pow_nonneg (hp a) _)
  simpa only [integral_indicator_const _ hs.measurableSet,smul_eq_mul,marginalIntegral] using hle

private theorem cutoff_for_distance (R : ℝ) : ∃ h : LocalTest,
    (∀ s, h s ∈ Icc (0:ℝ) 1) ∧ ∀ s, |s| ≤ R → h s = 1 := by
  let B : ContDiffBump (0:ℝ) := ⟨max R 0+1,max R 0+2,by positivity,by linarith⟩
  refine ⟨⟨⟨B,B.continuous⟩,B.hasCompactSupport⟩,fun x => ⟨B.nonneg,B.le_one⟩,fun s hs => ?_⟩
  apply B.one_of_mem_closedBall
  change dist s 0 ≤ max R 0+1
  rw [Real.dist_eq,sub_zero]
  linarith [le_max_left R 0]

private theorem pow_mem_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    x^n ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩

/-- Two different indices of the represented family force simultaneous tests at
arbitrarily separated centers on every actual occupation in one open neighborhood. -/
theorem two_component_anchors {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {j k : ι} (hne : j ≠ k) (hj : 0 < m j) (hk : 0 < m k)
    (f g : LocalTest) {y w z b : ℝ} (hy : y ∈ (μ j : Measure ℝ).support)
    (hw : w ∈ (μ k : Measure ℝ).support) (hz : z < (m j:ℝ)*anchorValue f (μ j) y)
    (hb : b < (m k:ℝ)*anchorValue g (μ k) w) (R : ℝ) :
    ∃ U : Set CoordinateClosure, IsOpen U ∧ p ∈ U ∧
      ∀ ν : ProbabilityMeasure ℝ, occupationPoint ν ∈ U →
        ∃ a c, R < |a-c| ∧ z < anchorValue f ν a ∧ b < anchorValue g ν c := by
  let M := fun v : LocalTest => ‖v.toBoundedContinuousFunction‖
  have hM (v : LocalTest) (x : ℝ) : ‖v x‖ ≤ M v := v.toBoundedContinuousFunction.norm_coe_le_norm x
  have hm1 (i) : m i ≤ 1 := (hm.le_tsum i fun i _ => (m i).coe_nonneg).trans h1
  have hmB (v : LocalTest) (i a) := weighted_anchor_bound (hM v) (μ i) (hm1 i) a
  obtain ⟨P,r,hr0,hr1,hPy,hP,hrP⟩ := peak_polynomial (hmB f j y) hz
  obtain ⟨Q,s,hs0,hs1,hQw,hQ,hsQ⟩ := peak_polynomial (hmB g k w) hb
  let ρ := max r s
  let θ := (3+ρ)/4
  have hρ : 0 ≤ ρ := hr0.trans (le_max_left ..)
  have hρ1 : ρ < 1 := max_lt hr1 hs1
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hgap : ρ < θ^2 := by dsimp [θ]; nlinarith [sq_nonneg (ρ-1)]
  obtain ⟨e,he,hpe⟩ := peak_integral_lower f P (μ j) (m j) hy hPy hθ hθ1 (fun a => (hP _ (hmB f j a)).1)
  obtain ⟨d,hd,hqd⟩ := peak_integral_lower g Q (μ k) (m k) hw hQw hθ hθ1 (fun a => (hQ _ (hmB g k a)).1)
  let K := ((m j:ℝ)*e)*((m k:ℝ)*d)
  have hK : 0 < K := mul_pos (mul_pos (NNReal.coe_pos.mpr hj) he) (mul_pos (NNReal.coe_pos.mpr hk) hd)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ (sq_nonneg θ))
    ((div_lt_one (sq_pos_of_pos hθ)).mpr hgap)).eventually_lt_const hK).exists
  rw [div_pow,div_lt_iff₀ (pow_pos (sq_pos_of_pos hθ) n)] at hn
  obtain ⟨h,hh,hnear⟩ := cutoff_for_distance R
  have hlow := farTest_dominates_pair hr hm h1 h f g hh (P^n) (Q^n)
    (by rw [Polynomial.eval_pow]; exact pow_nonneg (hP 0 (by simp [M])).1 n)
    (by rw [Polynomial.eval_pow]; exact pow_nonneg (hQ 0 (by simp [M])).1 n)
    (fun i a => by rw [Polynomial.eval_pow]; exact pow_mem_unit (hP _ (hmB f i a)) n)
    (fun i a => by rw [Polynomial.eval_pow]; exact pow_mem_unit (hQ _ (hmB g i a)) n) hne
  have hstrict : ρ^n < farTest h f g (P^n) (Q^n) p := by
    apply hn.trans_le (le_trans _ hlow)
    have hscale : (θ^2)^n = θ^n*θ^n := by rw [sq,mul_pow]
    rw [hscale]
    calc
      _ = ((m j:ℝ)*(e*θ^n))*((m k:ℝ)*(d*θ^n)) := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hpe n) (m j).coe_nonneg)
        (mul_le_mul_of_nonneg_left (hqd n) (m k).coe_nonneg) (by positivity)
        (mul_nonneg (m j).coe_nonneg ((mul_nonneg he.le (pow_nonneg hθ.le n)).trans (hpe n)))
  refine ⟨_,isOpen_lt continuous_const (continuous_farTest h f g (P^n) (Q^n)),hstrict,fun ν hν => ?_⟩
  change ρ^n < farTest h f g (P^n) (Q^n) (occupationPoint ν) at hν
  rw [farTest_actual] at hν
  simp only [Polynomial.eval_pow] at hν
  by_contra! hbad
  apply (not_lt_of_ge _ hν)
  have hpoint (u : ℝ × ℝ) :
      (1-h (u.1-u.2))*P.eval (anchorValue f ν u.1)^n*Q.eval (anchorValue g ν u.2)^n ≤ ρ^n := by
    have hp := hP _ (anchorValue_bound (hM f) ν u.1)
    have hq := hQ _ (anchorValue_bound (hM g) ν u.2)
    by_cases hu : R < |u.1-u.2|
    · have hprod : P.eval (anchorValue f ν u.1)*Q.eval (anchorValue g ν u.2) ≤ ρ := by
        by_cases ha : z < anchorValue f ν u.1
        · exact (mul_le_of_le_one_left hq.1 hp.2).trans ((hsQ _ (hbad _ _ hu ha)).trans (le_max_right ..))
        · exact (mul_le_of_le_one_right hp.1 hq.2).trans ((hrP _ (le_of_not_gt ha)).trans (le_max_left ..))
      rw [mul_assoc,← mul_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (mul_nonneg hp.1 hq.1) n)
        (by linarith [(hh (u.1-u.2)).1])).trans (pow_le_pow_left₀ (mul_nonneg hp.1 hq.1) hprod n)
    · simpa [hnear _ (le_of_not_gt hu)] using pow_nonneg hρ n
  have hbound := integral_mono_of_nonneg (μ := (ν : Measure ℝ).prod ν)
    (.of_forall fun u => mul_nonneg (mul_nonneg (sub_nonneg.mpr (hh (u.1-u.2)).2)
      (pow_nonneg (hP _ (anchorValue_bound (hM f) ν u.1)).1 n))
      (pow_nonneg (hQ _ (anchorValue_bound (hM g) ν u.2)).1 n))
    (integrable_const (ρ^n)) (.of_forall hpoint)
  simpa using hbound

end WXZ.Occupation
