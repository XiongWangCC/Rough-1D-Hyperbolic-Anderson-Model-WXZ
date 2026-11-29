import WXZ.FiniteSeparationStatistic
/-! Simultaneous open-neighborhood selection for any finite subfamily, with
arbitrary prescribed separation, including any number of copies of one profile. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WXZ.Occupation

private theorem pow_near_one (k : ℕ) {r : ℝ} (hr : r < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r < θ^k := by
  have h := (continuousAt_pow (1:ℝ) k).tendsto.eventually_const_lt (by simpa using hr : r < (1:ℝ)^k)
  have hI : ∀ᶠ θ : ℝ in 𝓝[<] 1, θ ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨θ,hθ,hpow⟩ := (hI.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨θ,hθ.1,hθ.2,hpow⟩

private theorem product_le_factor {V : Type*} [Fintype V] {b : V → ℝ}
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (i : V) : ∏ j, b j ≤ b i := by
  classical
  simpa using Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ ({i} : Finset V))
    (fun j _ => (hb j).1) (fun j _ _ => (hb j).2)

theorem finite_component_anchors {ι : Type*} [Countable ι] {p : CoordinateClosure} {m : ι → ℝ≥0}
    {μ : ι → ProbabilityMeasure ℝ} (hr : RepresentsOrbitFamily p m μ)
    (hm : Summable (fun i => (m i:ℝ))) (h1 : ∑' i, (m i:ℝ) ≤ 1)
    {V : Type} [Fintype V] (l : V ↪ ι) (hl : ∀ i, 0 < m (l i))
    (f : V → LocalTest) (y z : V → ℝ) (hy : ∀ i, y i ∈ (μ (l i) : Measure ℝ).support)
    (hz : ∀ i, z i < (m (l i):ℝ)*anchorValue (f i) (μ (l i)) (y i)) (R : ℝ) :
    ∃ U : Set CoordinateClosure, IsOpen U ∧ p ∈ U ∧ ∀ ν : ProbabilityMeasure ℝ, occupationPoint ν ∈ U →
      ∃ a : V → ℝ, (∀ i j, i ≠ j → R < |a i-a j|) ∧ ∀ i, z i < anchorValue (f i) ν (a i) := by
  classical
  let B := fun i => ‖(f i).toBoundedContinuousFunction‖
  have hB (i x) : ‖f i x‖ ≤ B i := (f i).toBoundedContinuousFunction.norm_coe_le_norm x
  have hm1 (i) : m i ≤ 1 := (hm.le_tsum i fun j _ => (m j).coe_nonneg).trans h1
  choose P r hr0 hr1 hpeak hp hbad using fun i =>
    peak_polynomial (weighted_anchor_bound (hB i) (μ (l i)) (hm1 _) (y i)) (hz i)
  let T := insert 0 (Finset.univ.image r)
  have hT : (0:ℝ) ∈ T := Finset.mem_insert_self ..
  let ρ := T.max' ⟨0,hT⟩
  have hρ : 0 ≤ ρ := T.le_max' _ hT
  have hri (i) : r i ≤ ρ := T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hρ1 : ρ < 1 := by
    apply (T.max'_lt_iff _).mpr
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · norm_num
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; exact hr1 i
  obtain ⟨θ,hθ,hθ1,hgap⟩ := pow_near_one (Fintype.card V) hρ1
  choose c hc hlow using fun i => peak_integral_lower (f i) (P i) (μ (l i)) (m (l i))
    (hy i) (hpeak i) hθ hθ1 (fun a => (hp i _ (weighted_anchor_bound (hB i) _ (hm1 _) a)).1)
  let C := ∏ i, ((m (l i):ℝ)*c i)
  have hC : 0 < C := Finset.prod_pos fun i _ => mul_pos (NNReal.coe_pos.mpr (hl i)) (hc i)
  have hpow := pow_pos hθ (Fintype.card V)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ hpow.le)
    ((div_lt_one hpow).mpr hgap)).eventually_lt_const hC).exists
  rw [div_pow,div_lt_iff₀ (pow_pos hpow n)] at hn
  obtain ⟨h,hh,hnear⟩ := cutoff_for_distance R
  have hunit (i t) (ht : |t| ≤ B i) : ((P i)^n).eval t ∈ Icc (0:ℝ) 1 := by
    rw [Polynomial.eval_pow]
    exact ⟨pow_nonneg (hp i t ht).1 _,pow_le_one₀ (hp i t ht).1 (hp i t ht).2⟩
  have := orbitSample_probability m μ hm h1
  obtain ⟨F,hF,hFp⟩ := finite_separation_coordinate hr hm h1 h f (fun i => (P i)^n)
  have hbase : ρ^n < F p := by
    rw [hFp]
    apply hn.trans_le (le_trans _ (finite_separation_lower m μ hm h1 l h f _ hh (fun i a => hunit i _ ((familyKernel ι).bound_anchor _ (f i) a))))
    have hmul : C*(θ^Fintype.card V)^n = ∏ i, ((m (l i):ℝ)*(c i*θ^n)) := by
      simp only [← mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,C]
      rw [← pow_mul,← pow_mul,Nat.mul_comm (Fintype.card V) n]
    rw [hmul]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (m _).coe_nonneg
      (mul_nonneg (hc i).le (pow_nonneg hθ.le _))) (fun i _ => mul_le_mul_of_nonneg_left (hlow i n) (m _).coe_nonneg)
  refine ⟨_,isOpen_lt continuous_const F.continuous,hbase,fun ν hν => ?_⟩
  change ρ^n < F (occupationPoint ν) at hν
  rw [hF] at hν
  by_contra! hnogo
  have hK (a b : ℝ) : realKernel.edge h a b ∈ Icc (0:ℝ) 1 := hh _
  have hreal (i a) := hunit i _ (realKernel.bound_anchor (ν : Measure ℝ) (f i) a)
  let Z := markedProduct realKernel (ν : Measure ℝ) h f (fun i => (P i)^n)
  have hZ := markedProduct_unit realKernel (ν : Measure ℝ) h f _ hK hreal
  have hub (a : V → ℝ) : Z a ≤ ρ^n := by
    by_cases hsep : ∀ i j, i ≠ j → R < |a i-a j|
    · obtain ⟨i,hi⟩ := hnogo a hsep
      have hle := product_le_factor (fun j => hreal j (a j)) i
      apply (mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => (hreal j (a j)).1)
        (separationProduct_unit realKernel h hK a).2).trans (hle.trans _)
      rw [Polynomial.eval_pow]
      exact pow_le_pow_left₀ (hp i _ (anchorValue_bound (hB i) ν (a i))).1 ((hbad i _ hi).trans (hri i)) n
    · push Not at hsep
      obtain ⟨i,j,hij,hd⟩ := hsep
      have hzero : separationProduct realKernel h a = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨(i,j),hij⟩ : CenterPair V))
        change 1-h (a i-a j) = 0; rw [hnear _ hd,sub_self]
      simpa [Z,markedProduct,hzero] using pow_nonneg hρ n
  have hd := integral_mono_of_nonneg (μ := Measure.pi (fun _ : V => (ν : Measure ℝ)))
    (.of_forall fun x => (hZ x).1) (integrable_const (ρ^n)) (.of_forall hub)
  exact (not_lt_of_ge (by simpa [Z] using hd) hν)

end WXZ.Occupation
