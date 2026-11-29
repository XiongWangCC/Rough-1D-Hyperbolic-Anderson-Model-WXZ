import WXZ.BrownianResolventTail
import WXZ.KernelWeight
import WXZ.BrownianCutoffMoments
import WXZ.OrderedSpectralEnergy

/-! At least half of the cumulative frequencies are large in the annular moment
integral. Weighting the scalar factors on those coordinates gives the sharp decay. -/
noncomputable section
open MeasureTheory Finset Set
open scoped ENNReal
namespace WXZ.BrownianTail

private theorem large_frequency_count {n : ℕ} {r : ℝ} (hr : 0 < r) (η : Fin n → ℝ)
    (hg : ∀ j, 2*r ≤ |η j - previousFrequency η j|) :
    n ≤ 2 * (univ.filter fun j => r ≤ |η j|).card := by
  classical
  let s := univ.filter fun j => r ≤ |η j|
  have hd (j : Fin n) : FrequencySheets.destination s j ∈ s := by
    by_cases h : j ∈ s
    · simp [FrequencySheets.destination, h]
    · have hj : |η j| < r := by simpa [s, not_le] using h
      have ht := hg j
      have hb := abs_sub_le (η j) 0 (previousFrequency η j)
      simp only [sub_zero, zero_sub, abs_neg] at hb
      have hy : r ≤ |previousFrequency η j| := by linarith
      by_cases hz : j.val = 0
      · simp [previousFrequency, hz] at hy
        linarith
      · simpa [s, FrequencySheets.destination, h, previousFrequency, hz] using hy
  calc
    n = ∑ k ∈ s, FrequencySheets.multiplicity s k := by
      simpa [FrequencySheets.multiplicity] using
        (Finset.card_eq_sum_card_fiberwise (f := FrequencySheets.destination s) (s := univ) (t := s)
          (fun j _ => hd j))
    _ ≤ ∑ _ ∈ s, 2 := sum_le_sum fun k _ => FrequencySheets.multiplicity_le_two s k
    _ = _ := by simp [s, mul_comm]

private theorem sheet_bound {n : ℕ} {r a : ℝ} (hr : 1 ≤ r) (α η : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ α j) (hsum : ∑ j, α j = a*n)
    (hg : ∀ j, 2*r ≤ |η j - previousFrequency η j|) :
    (∏ j, q (α j) (η j)) ≤ r ^ ((a-3/2)*(n:ℝ)) * ∏ j, weightedQ r (α j) (η j) := by
  classical
  let s := univ.filter fun j => r ≤ |η j|
  let e := fun j => if j ∈ s then 3-α j else 0
  have hcount : (n:ℝ) ≤ 2 * (s.card:ℝ) := by
    exact_mod_cast large_frequency_count (by linarith : 0 < r) η hg
  have hpow : (3/2-a)*(n:ℝ) ≤ ∑ j, e j := by
    have he : ∑ j, e j = (s.card:ℝ)*3 - ∑ j ∈ s, α j := by
      simp [e, Finset.sum_ite_mem, Finset.sum_sub_distrib]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => hp j)
    rw [he]
    linarith [hsum, hle]
  have hj (j : Fin n) : r^(e j) * q (α j) (η j) ≤ weightedQ r (α j) (η j) := by
    by_cases h : r ≤ |η j|
    · simpa [weightedQ,e,s,h,Set.indicator] using
        (le_add_of_nonneg_left (q_nonneg (α j) (η j)) :
          r^(3-α j) * q (α j) (η j) ≤ _)
    · simp [weightedQ,e,s,h,Set.indicator]
  have hr0 : 0 < r := by linarith
  have hc := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr hpow)
    (Finset.prod_nonneg (s := univ) (fun j _ => q_nonneg (α j) (η j)))
  rw [Real.rpow_sum_of_pos hr0 e univ, ← Finset.prod_mul_distrib] at hc
  have ht := hc.trans (Finset.prod_le_prod₀ (fun j _ => mul_nonneg (Real.rpow_nonneg hr0.le _) (q_nonneg ..))
    (fun j _ => hj j))
  have hh := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hr0.le ((a-3/2)*(n:ℝ)))
  rwa [← mul_assoc, ← Real.rpow_add hr0, show (a-3/2)*(n:ℝ)+(3/2-a)*n = 0 by ring,
    Real.rpow_zero, one_mul] at hh

private def majorant (a r : ℝ) {n : ℕ} (η : Fin n → ℝ) :=
  ∑ s : Finset (Fin n), ∏ k, weightedQ r (sheetPower a s k) (η k)

private theorem majorant_nonneg (a : ℝ) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (η : Fin n → ℝ) :
    0 ≤ majorant a r η := sum_nonneg fun _ _ => prod_nonneg fun _ _ => weightedQ_nonneg hr _ _

private theorem majorant_bound {a : ℝ} (ha : 0 < a) (h3 : 2*a < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ n : ℕ,
    Integrable (majorant a r (n := n)) ∧
    (∫ η : Fin n → ℝ, majorant a r η) ≤ C^n := by
  let K := fun α : ℝ => (∫ x, q α x) + 8 / (3-α)
  let C := max 1 (max (K 0) (max (K a) (K (2*a))))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨2*C, by linarith, ?_⟩
  intro r hr n
  have hB (s : Finset (Fin n)) (j : Fin n) :
      Integrable (weightedQ r (sheetPower a s j)) ∧ (∫ x, weightedQ r (sheetPower a s j) x) ≤ C := by
    have hm := FrequencySheets.multiplicity_le_two s j
    let k := FrequencySheets.multiplicity s j
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by dsimp [k]; omega
    have hpow : sheetPower a s j = 0 ∨ sheetPower a s j = a ∨ sheetPower a s j = 2*a := by
      change a*(k:ℝ) = 0 ∨ a*(k:ℝ) = a ∨ a*(k:ℝ) = 2*a
      rcases hk with h|h|h <;> simp [h,mul_comm]
    have hα : 0 ≤ sheetPower a s j ∧ sheetPower a s j < 3 := by
      rcases hpow with h|h|h <;> rw [h] <;> constructor <;> linarith
    obtain ⟨hi,hb⟩ := weightedQ_bound hα.1 hα.2 (by linarith : 0 < r)
    refine ⟨hi,hb.trans ?_⟩
    change K (sheetPower a s j) ≤ C
    rcases hpow with h|h|h <;> rw [h] <;> dsimp only [C] <;> apply le_max_of_le_right
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  let F := fun (s : Finset (Fin n)) (η : Fin n → ℝ) => ∏ j, weightedQ r (sheetPower a s j) (η j)
  have hi (s) : Integrable (F s) := Integrable.fintype_prod fun j => (hB s j).1
  refine ⟨integrable_finsetSum _ fun s _ => hi s, ?_⟩
  change (∫ η, ∑ s, F s η) ≤ _
  rw [integral_finsetSum _ (fun s _ => hi s)]
  calc
    _ ≤ ∑ _ : Finset (Fin n), C^n := by
      apply sum_le_sum
      intro s _
      change (∫ η : Fin n → ℝ, ∏ j, weightedQ r (sheetPower a s j) (η j)) ≤ _
      rw [integral_fintype_prod_volume_eq_prod]
      convert prod_le_prod₀ (s := univ) (fun j _ => integral_nonneg (weightedQ_nonneg (by linarith : 0 ≤ r) (sheetPower a s j)))
        (fun j _ => (hB s j).2) using 1
      simp
    _ = _ := by simp [Fintype.card_finset, mul_pow, nsmul_eq_mul]

private theorem weighted_kernel_le {n : ℕ} {r a : ℝ} (hr : 1 ≤ r) (ha : 0 < a) (η : Fin n → ℝ)
    (hg : r = 1 ∨ ∀ j, 2*r ≤ |η j - previousFrequency η j|) :
    kernelWeight a η * (∏ j, (2:ℝ)/(2+(η j)^2))^2 ≤
      ((2:ℝ)^a)^n * r^((a-3/2)*(n:ℝ)) * majorant a r η := by
  let D := ∏ j, (2:ℝ)/(2+(η j)^2)
  calc
    _ ≤ (((2:ℝ)^a)^n * ∑ s : Finset (Fin n), ∏ j, |η j|^sheetPower a s j) * D^2 :=
      mul_le_mul_of_nonneg_right (kernelWeight_le a ha η) (sq_nonneg _)
    _ = ((2:ℝ)^a)^n * ∑ s : Finset (Fin n), ∏ j, q (sheetPower a s j) (η j) := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply sum_congr rfl
      intro s _
      simp only [D, ← Finset.prod_pow, ← Finset.prod_mul_distrib, q]
    _ ≤ _ := by
      rw [mul_assoc, majorant]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro s _
      rcases hg with rfl | hg
      · simp only [Real.one_rpow, one_mul]
        apply prod_le_prod₀ (fun j _ => q_nonneg ..)
        intro j _
        unfold weightedQ
        exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg zero_le_one _)
          (indicator_nonneg (fun _ _ => q_nonneg ..) _))
      apply sheet_bound hr _ η (fun j => mul_nonneg ha.le (Nat.cast_nonneg _)) _ hg
      simp [← Finset.mul_sum, ← Nat.cast_sum, FrequencySheets.multiplicity_sum]

/-- The ordered annular frequency integral in the even-moment estimate. -/
theorem ordered_annular_bound {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R S : ℝ), 1 ≤ R → R ≤ S →
      (∫ ξ : Fin n → ℝ, (∏ j, (2:ℝ)/(2+(cumulativeFrequency ξ j)^2))^2
        ∂Measure.pi (fun _ => (spectralMeasure H).restrict (Ioc (-S) S \ Ioc (-R) R))) ≤
          C^n * R^(-(2*H+1/2)*(n:ℝ)) := by
  let a := 1-2*H
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨C,hC,hB⟩ := majorant_bound ha (by dsimp [a]; linarith)
  let N := (2*Real.pi)⁻¹
  let b := 2*H+1/2
  refine ⟨N*(2:ℝ)^a*C*(2:ℝ)^b, by dsimp [N]; positivity, ?_⟩
  intro n R S hR _
  let B := Ioc (-S) S \ Ioc (-R) R
  let T : Set (Fin n → ℝ) := Set.univ.pi fun _ => B
  have hmT : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_Ioc.diff measurableSet_Ioc
  let r := max 1 (R/2)
  have hr : 1 ≤ r := le_max_left _ _
  let g := fun ξ : Fin n → ℝ => majorant a r (cumulativeFrequency ξ)
  have hg : Integrable g := (cumulativeFrequency_measurePreserving n).integrable_comp_of_integrable (hB hr n).1
  have hgn (ξ) : 0 ≤ g ξ := majorant_nonneg a (by linarith) _
  let A := N^n * ((2:ℝ)^a)^n * r^((a-3/2)*(n:ℝ))
  have hA : 0 ≤ A := by dsimp [A,N]; positivity
  have hden (ξ : Fin n → ℝ) : (∏ j, ENNReal.ofReal (spectralDensity H (ξ j))).toReal =
      N^n * kernelWeight a (cumulativeFrequency ξ) := by
    simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (spectralDensity_nonneg _ _)]
    simp [spectralDensity,
      div_eq_inv_mul, N, kernelWeight, difference_cumulativeFrequency, a, Finset.prod_mul_distrib]
  have hm : Measurable fun ξ : Fin n → ℝ => ∏ j, ENNReal.ofReal (spectralDensity H (ξ j)) :=
    Finset.measurable_prod _ fun j _ => ((continuous_spectralDensity hhi).measurable.comp (measurable_pi_apply j)).ennreal_ofReal
  have hf (ξ : Fin n → ℝ) : (∏ j, ENNReal.ofReal (spectralDensity H (ξ j))) < ⊤ :=
    ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
  change (∫ ξ : Fin n → ℝ, _ ∂Measure.pi (fun _ => (spectralMeasure H).restrict B)) ≤ _
  rw [← Measure.restrict_pi_pi, pi_spectralMeasure_eq_withDensity hhi, restrict_withDensity hmT,
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall hf)]
  simp_rw [hden, smul_eq_mul]
  calc
    _ ≤ ∫ ξ in T, A*g ξ := by
      apply integral_mono_of_nonneg (.of_forall fun ξ => by
        exact mul_nonneg (mul_nonneg (by dsimp [N]; positivity) (prod_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))) (sq_nonneg _))
        ((hg.const_mul A).integrableOn)
      filter_upwards [ae_restrict_mem hmT] with ξ hξ
      have hgap : r = 1 ∨ ∀ j : Fin n, 2*r ≤ |cumulativeFrequency ξ j - previousFrequency (cumulativeFrequency ξ) j| := by
        rcases le_total (R/2) 1 with hh | hh
        · exact Or.inl (max_eq_left hh)
        right
        intro j
        rw [show r = R/2 from max_eq_right hh, difference_cumulativeFrequency]
        have hb := (hξ j (Set.mem_univ j)).2
        change ¬(-R < ξ j ∧ ξ j ≤ R) at hb
        rcases le_total (ξ j) 0 with h|h
        · rw [abs_of_nonpos h]; by_contra! hh; exact hb ⟨by linarith, by linarith⟩
        · rw [abs_of_nonneg h]; by_contra! hh; exact hb ⟨by linarith, by linarith⟩
      simpa only [A,g,mul_assoc] using mul_le_mul_of_nonneg_left
        (weighted_kernel_le hr ha (cumulativeFrequency ξ) hgap) (by dsimp [N]; positivity : 0 ≤ N^n)
    _ ≤ ∫ ξ, A*g ξ := setIntegral_le_integral (hg.const_mul A) (.of_forall fun ξ => mul_nonneg hA (hgn ξ))
    _ = A * ∫ η, majorant a r (n := n) η := by
      rw [integral_const_mul]
      congr 1
      have h := integral_map (cumulativeFrequency_measurePreserving n).measurable.aemeasurable
        (f := majorant a r (n := n)) (by rw [(cumulativeFrequency_measurePreserving n).map_eq]; exact (hB hr n).1.aestronglyMeasurable)
      rw [(cumulativeFrequency_measurePreserving n).map_eq] at h
      exact h.symm
    _ ≤ A * C^n := mul_le_mul_of_nonneg_left (hB hr n).2 hA
    _ ≤ N^n * ((2:ℝ)^a)^n * (R/2)^((a-3/2)*(n:ℝ)) * C^n := by
      have hs : (a-3/2)*(n:ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by dsimp [a]; linarith) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hC.le _)
      apply mul_le_mul_of_nonneg_left _ (by dsimp [N]; positivity)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_right 1 (R/2)) hs
    _ = _ := by
      have hb : a-3/2 = -b := by dsimp [a,b]; ring
      have hpos : 0 < R := by linarith
      have ht : (R/2)^((-b)*(n:ℝ)) = ((2:ℝ)^b)^n * R^((-b)*(n:ℝ)) := by
        rw [Real.div_rpow hpos.le (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        simp [div_eq_mul_inv, mul_comm]
      simp only [hb,ht,mul_pow,b]
      ring

/-- On an annulus of inner radius R ≥ 1 the H-density is bounded by
R^(-2H) times the H=0 density. The n factors recover the full tail exponent. -/
theorem ordered_annular_bound_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R S : ℝ), 1 ≤ R → R ≤ S →
      (∫ ξ : Fin n → ℝ, (∏ j, (2:ℝ)/(2+(cumulativeFrequency ξ j)^2))^2
        ∂Measure.pi (fun _ => (spectralMeasure H).restrict (Ioc (-S) S \ Ioc (-R) R))) ≤
          C^n * R^(-(2*H+1/2)*(n:ℝ)) := by
  rcases lt_or_ge H (1/2) with h | h
  · exact ordered_annular_bound hl h
  obtain ⟨C,hC,hb⟩ := ordered_annular_bound (H := 0) (by norm_num) (by norm_num)
  refine ⟨C,hC,fun n R S hR hRS => ?_⟩
  let B := Ioc (-S) S \ Ioc (-R) R
  let T := univ.pi fun _ : Fin n => B
  let F (ξ : Fin n → ℝ) := (∏ j, (2:ℝ)/(2+(cumulativeFrequency ξ j)^2))^2
  let w (J : ℝ) (ξ : Fin n → ℝ) := ∏ j, spectralDensity J (ξ j)
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_Ioc.diff measurableSet_Ioc
  have hm (J : ℝ) : Measurable (fun ξ : Fin n → ℝ => ∏ j, ENNReal.ofReal (spectralDensity J (ξ j))) :=
    Finset.measurable_prod _ fun j _ => ((spectralDensity_measurable J).comp (measurable_pi_apply j)).ennreal_ofReal
  have hμ (J : ℝ) (hJ : J<1) : (∫ ξ, F ξ ∂Measure.pi (fun _ => (spectralMeasure J).restrict B)) =
      ∫ ξ in T, w J ξ * F ξ := by
    rw [← Measure.restrict_pi_pi,pi_spectralMeasure_eq_withDensity hJ,restrict_withDensity hT,
      integral_withDensity_eq_integral_toReal_smul
        (hm J)
        (.of_forall fun _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)]
    simp only [w,ENNReal.toReal_prod,ENNReal.toReal_ofReal (spectralDensity_nonneg _ _),smul_eq_mul]
  have hp : 0 < R := zero_lt_one.trans_le hR
  have point (ξ : Fin n → ℝ) (hξ : ξ ∈ T) : w H ξ ≤ (R^(-2*H))^n * w 0 ξ := by
    have hj (j : Fin n) : R ≤ |ξ j| := by
      have hn := (hξ j (Set.mem_univ j)).2
      by_contra! hx
      exact hn ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩
    change (∏ j, spectralDensity H (ξ j)) ≤ _
    rw [show (R^(-2*H))^n * w 0 ξ = ∏ j, R^(-2*H)*spectralDensity 0 (ξ j) by
      simp [w,Finset.prod_mul_distrib]]
    apply prod_le_prod₀ (fun _ _ => spectralDensity_nonneg _ _)
    intro j _
    have hpos := hp.trans_le (hj j)
    have hz := Real.rpow_le_rpow_of_nonpos hp (hj j) (show -2*H ≤ 0 by linarith)
    unfold spectralDensity
    rw [show 1-2*H = 1+(-2*H) by ring,Real.rpow_add hpos,Real.rpow_one]
    norm_num only [mul_zero,sub_zero,Real.rpow_one]
    calc
      _ ≤ (|ξ j| * R^(-2*H))/(2*Real.pi) := by gcongr
      _ = _ := by ring
  have hF (ξ : Fin n → ℝ) : 0 ≤ F ξ := sq_nonneg _
  have hbounded (ξ : Fin n → ℝ) : F ξ ≤ 1 := by
    dsimp [F]
    apply pow_le_one₀ (prod_nonneg fun j _ => by positivity) _
    calc
      _ ≤ ∏ _j : Fin n, (1:ℝ) := prod_le_prod₀ (fun j _ => by positivity)
        (fun j _ => (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (cumulativeFrequency ξ j)]))
      _ = _ := by simp
  have hfmeas : Measurable F := by
    apply Measurable.pow_const
    exact Finset.measurable_prod _ fun j _ => measurable_const.div
      (measurable_const.add (((measurable_pi_apply j).comp
        (cumulativeFrequency (n := n)).continuous_of_finiteDimensional.measurable).pow_const 2))
  have hfin : IsFiniteMeasure ((spectralMeasure 0).restrict B) :=
    BrownianModel.finite_spectral_restriction (H := 0) (cap := 1) (by norm_num)
      (measurableSet_Ioc.diff measurableSet_Ioc) (diff_subset.trans Ioc_subset_Icc_self)
  have hf₀ : Integrable F (Measure.pi fun _ => (spectralMeasure 0).restrict B) :=
    (integrable_const 1).mono_nonneg hfmeas.aestronglyMeasurable (.of_forall hF) (.of_forall hbounded)
  have hint : IntegrableOn (fun ξ => w 0 ξ * F ξ) T := by
    rw [← Measure.restrict_pi_pi,pi_spectralMeasure_eq_withDensity (H := 0) (cap := 1) (by norm_num),
      restrict_withDensity hT,integrable_withDensity_iff_integrable_smul₀'
        (hm 0).aemeasurable
        (.of_forall fun _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)] at hf₀
    simpa only [IntegrableOn,w,ENNReal.toReal_prod,ENNReal.toReal_ofReal (spectralDensity_nonneg _ _),smul_eq_mul] using hf₀
  have hb' := hb n R S hR hRS
  change (∫ ξ, F ξ ∂Measure.pi (fun _ => (spectralMeasure 0).restrict B)) ≤ _ at hb'
  rw [hμ 0 (by norm_num)] at hb'
  change (∫ ξ, F ξ ∂Measure.pi (fun _ => (spectralMeasure H).restrict B)) ≤ _
  rw [hμ H hu]
  calc
    _ ≤ ∫ ξ in T, (R^(-2*H))^n * (w 0 ξ * F ξ) := by
      refine integral_mono_of_nonneg (.of_forall fun ξ => mul_nonneg
        (prod_nonneg fun _ _ => spectralDensity_nonneg _ _) (hF ξ)) (hint.const_mul _) ?_
      filter_upwards [ae_restrict_mem hT] with ξ hξ
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (point ξ hξ) (hF ξ)
    _ = (R^(-2*H))^n * (∫ ξ in T, w 0 ξ * F ξ) := integral_const_mul ..
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ (R^(-2*H))^n)).trans_eq
      rw [mul_left_comm,← Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
      congr 2; ring

/-- Uniform sharp tail decay at the actual independent exponential clocks. -/
theorem killedCutoff_even_tail_bound {H cap : ℝ} [Fact (cap ≤ 1)] (hlo : -(1/4:ℝ) < H) (hhi : H < cap) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], Even n → ∀ R S : ℝ, 1 ≤ R → R ≤ S →
      (∫ ω, |BrownianModel.killedCutoff H S ω - BrownianModel.killedCutoff H R ω|^n ∂BrownianModel.law) ≤
        C^n * (n.factorial:ℝ)^2 * R^(-(2*H+1/2)*(n:ℝ)) := by
  obtain ⟨C,hC,h⟩ := ordered_annular_bound_lt_one hlo (hhi.trans_le Fact.out)
  refine ⟨C,hC,?_⟩
  intro n _ hn R S hR hRS
  exact (BrownianModel.killedCutoff_sub_abs_moment_le hhi (by linarith) hRS n hn).trans
    ((mul_le_mul_of_nonneg_left (h n R S hR hRS) (sq_nonneg _)).trans_eq (by ring))

end WXZ.BrownianTail
