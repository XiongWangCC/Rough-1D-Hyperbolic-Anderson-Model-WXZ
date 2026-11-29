import WXZ.SingleOrbitGenerator

/-! Moment coordinates and local generator witnesses of individual components in
a represented orbit family, including configurations with escaped mass. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WXZ.Occupation

theorem testIntegral_smul (q : RelativeTest) (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℝ≥0) :
    testIntegral q (m • μ) = (m:ℝ)^(q.1+2)*testIntegral q μ := by
  have hπ : Measure.pi (fun _ : Fin (q.1+2) => m • μ) =
      m^(q.1+2) • Measure.pi (fun _ : Fin (q.1+2) => μ) := by
    apply Measure.pi_eq
    intro s hs
    simp [Measure.smul_apply,Measure.pi_pi,Finset.prod_mul_distrib]
    change ((m ^ (q.1+2) : ℝ≥0) : ℝ≥0∞) * _ = _
    rw [ENNReal.coe_pow]
  simp only [testIntegral,hπ,integral_smul_nnreal_measure]
  change ((m ^ (q.1+2) : ℝ≥0) : ℝ) * _ = _
  rw [NNReal.coe_pow]

/-- All relative-coordinate values of a countable mass-weighted orbit family.
This predicate is meaningful before proving that every closure point has such a representation. -/
def RepresentsOrbitFamily {ι : Type*} (p : CoordinateClosure) (m : ι → ℝ≥0)
    (μ : ι → ProbabilityMeasure ℝ) : Prop :=
  ∀ q : RelativeTest, (p.val q).val = ∑' j, testIntegral q (m j • (μ j : Measure ℝ))

theorem shiftedPower_family {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (L : ℝ) (n : ℕ) :
    shiftedPowerCoordinate hf hs L n p = (1-∑' j, (m j:ℝ))*L^n +
      ∑' j, (m j:ℝ)*∫ y, ((m j:ℝ)*anchorValue f (μ j) y+L)^n ∂(μ j : Measure ℝ) := by
  classical
  let Q := fun k j => (m j:ℝ)^(k+1)*powerCoordinate hf hs k (occupationPoint (μ j))
  have hsum (k) : Summable (Q k) := by
    cases k with
    | zero => simpa [Q,powerCoordinate] using hm
    | succ k =>
      let q := anchoredPowerTest hf hs k
      have hmass (j) : (m j • (μ j : Measure ℝ)).real univ = (m j:ℝ) := by
        simp [Measure.real,Measure.smul_apply]
      have hS := (family_test_bound (fun j => m j • (μ j : Measure ℝ))
        (by simpa only [hmass] using hm) (by simpa only [hmass] using h1) q).1
      change Summable (fun j => (m j:ℝ)^(q.1+2)*testIntegral q (μ j : Measure ℝ))
      simpa only [testIntegral_smul] using hS
  have hpow (k) : powerCoordinate hf hs k p =
      (if k = 0 then 1-∑' j, (m j:ℝ) else 0) + ∑' j, Q k j := by
    cases k with
    | zero => simp [Q,powerCoordinate]
    | succ k =>
      simp only [Nat.succ_ne_zero,ite_false,zero_add,powerCoordinate]
      let q := anchoredPowerTest hf hs k
      change _ = ∑' j, (m j:ℝ)^(q.1+2)*testIntegral q (μ j : Measure ℝ)
      simpa only [testIntegral_smul] using hr q
  have hexpand (j) : (m j:ℝ)*∫ y, ((m j:ℝ)*anchorValue f (μ j) y+L)^n ∂(μ j : Measure ℝ) =
      ∑ k ∈ Finset.range (n+1), Q k j * L^(n-k) * (n.choose k : ℝ) := by
    obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
    have hi (k : ℕ) : Integrable (fun y => ((m j:ℝ)*anchorValue f (μ j) y)^k) (μ j : Measure ℝ) := by
      simp_rw [mul_pow]
      apply Integrable.const_mul
      apply (integrable_const (M^k)).mono' ((anchorValue_continuous hf hs (μ j)).pow k).aestronglyMeasurable
      exact .of_forall fun y => by rw [Real.norm_eq_abs,Pi.pow_apply,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (anchorValue_bound hM _ y) k
    simp_rw [add_pow ((m j:ℝ)*anchorValue f (μ j) _) L n]
    rw [integral_finsetSum _ (fun k _ => ((hi k).mul_const _).mul_const _)]
    simp only [integral_mul_const,mul_pow,integral_const_mul,← powerCoordinate_eq hf hs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [Q]; rw [pow_succ]; ring
  simp_rw [hexpand]
  rw [Summable.tsum_finsetSum (fun k _ => ((hsum k).mul_right _).mul_right _)]
  unfold shiftedPowerCoordinate
  simp only [hpow,add_mul,Finset.sum_add_distrib,tsum_mul_right]
  congr 1
  simp [ite_mul]

/-- In a represented configuration, positive shifted moments dominate the
contribution of any single component, with both anchor and test masses. -/
theorem shiftedPower_dominates_component {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) {M L : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (hL : M ≤ L) (n : ℕ) (j : ι) :
    (m j:ℝ)*∫ a, ((m j:ℝ)*anchorValue f (μ j) a+L)^n ∂(μ j : Measure ℝ) ≤
      shiftedPowerCoordinate hf hs L n p := by
  have hm1 (k) : m k ≤ 1 := (hm.le_tsum k fun k _ => (m k).coe_nonneg).trans h1
  let X := fun k a => ((m k:ℝ)*anchorValue f (μ k) a + L)^n
  have hX (k a) : 0 ≤ X k a := pow_nonneg (by linarith [(abs_le.mp (weighted_anchor_bound hM (μ k) (hm1 k) a)).1]) _
  have hB (k a) : X k a ≤ (M+L)^n := by
    have hh := abs_le.mp (weighted_anchor_bound hM (μ k) (hm1 k) a)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  let t := fun k => (m k:ℝ)*∫ a, X k a ∂(μ k : Measure ℝ)
  have ht (k) : 0 ≤ t k := mul_nonneg (m k).coe_nonneg (integral_nonneg (hX k))
  have hsum : Summable t := Summable.of_nonneg_of_le ht (fun k => mul_le_mul_of_nonneg_left
    (show (∫ a, X k a ∂(μ k : Measure ℝ)) ≤ (M+L)^n by
      simpa using integral_mono (weighted_anchor_integrable hf hs (μ k) (hm1 k) hM hL n)
        (integrable_const _) (hB k)) (m k).coe_nonneg) (hm.mul_right ((M+L)^n))
  rw [shiftedPower_family hr hm h1]
  apply (hsum.le_tsum j (fun k _ => ht k)).trans
  apply le_add_of_nonneg_left
  exact mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg ((norm_nonneg _).trans ((hM 0).trans hL)) _)

/-- Detect a single positive-mass component of any represented family on an open
neighborhood, allowing the center to vary with the approximating probability. -/
theorem component_anchor_neighborhood {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1)
    (j : ι) (hj : 0 < m j) {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {y z : ℝ} (hy : y ∈ (μ j : Measure ℝ).support) (hz : z < (m j:ℝ)*anchorValue f (μ j) y) :
    ∃ U : Set CoordinateClosure, IsOpen U ∧ p ∈ U ∧
      ∀ ν : ProbabilityMeasure ℝ, occupationPoint ν ∈ U → ∃ a, z < anchorValue f ν a := by
  exact anchor_neighborhood_of_moment_bound hf hs p (μ j) hj ((hm.le_tsum j fun k _ =>
    (m k).coe_nonneg).trans h1) (fun hM hL n => shiftedPower_dominates_component hr hm h1 hf hs hM hL n j) hy hz

/-- A witness on a normalized component contributes its mass times its threshold,
up to an arbitrary strict slack, to the full configuration. -/
theorem component_localGenerator {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1)
    (j : ι) (hj : 0 < m j) {b z : ℝ} (hw : HasLocalGenerator (occupationPoint (μ j)) b)
    (hz : z < (m j:ℝ)*b) : HasLocalGenerator p z := by
  obtain ⟨U,_,hU,k,v,hv,hs,hp,hall⟩ := hw
  obtain ⟨a,ha⟩ := hall (μ j) hU
  apply localGenerator_of_component_integral (BrownianModel.translatedProfile_smooth hv a)
    (BrownianModel.translatedProfile_compact hs a) (fun x => Finset.sum_nonneg (fun k _ => hp k _))
    p (μ j) (m j) (fun _ hf hc _ hy h => component_anchor_neighborhood hr hm h1 j hj hf hc hy h)
  exact hz.trans_le (mul_le_mul_of_nonneg_left ha (m j).coe_nonneg)

/-- One component with a positive atom already yields arbitrarily high witnesses
in the presence of other components and lost mass. -/
theorem family_localGenerator_of_atom {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1)
    (j : ι) (hj : 0 < m j) (u : ℝ) (hatom : 0 < (μ j : Measure ℝ).real {u}) (z : ℝ) :
    HasLocalGenerator p z := by
  let b := (z+1)/(m j:ℝ)
  apply component_localGenerator hr hm h1 j hj (localGenerator_of_atom (μ j) u hatom b)
  dsimp [b]
  rw [mul_comm,div_mul_cancel₀ _ (NNReal.coe_pos.mpr hj).ne']
  linarith

/-- Within any represented family a positive-mass smooth square density
supplies every strict level below its mass-weighted half-Dirichlet cost. -/
theorem family_localGenerator_smooth_component {ι : Type*} {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun j => (m j : ℝ))) (h1 : ∑' j, (m j : ℝ) ≤ 1)
    (j : ι) (hj : 0 < m j) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hs : HasCompactSupport g) (hp : ∀ x, 0 ≤ g x)
    (hμ : (μ j : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (g x ^ 2)))
    {z : ℝ} (hz : z < (m j:ℝ)*((∫ x, (deriv g x)^2)/2)) : HasLocalGenerator p z := by
  have hj' := NNReal.coe_pos.mpr hj
  have hlt : z/(m j:ℝ) < (∫ x, (deriv g x)^2)/2 := (div_lt_iff₀ hj').mpr (by linarith only [hz])
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  exact component_localGenerator hr hm h1 j hj (localGenerator_smooth_square hg hs hp (μ j) hμ hb')
    (by simpa only [mul_comm] using (div_lt_iff₀ hj').mp hb)

end WXZ.Occupation
