import WXZ.BrownianModel
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.OptionalStopping

/-! Exponential localization of the Brownian path range in the occupation upper bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal Topology
namespace WXZ.BrownianModel

private theorem exponential_grid_crossing (i : Fin 2) (c b : ℝ) (d : ℝ≥0) (n : ℕ) :
    law {ω | ∃ k ≤ n, b < c * path i ((k:ℝ≥0)*d) ω} ≤
      ENNReal.ofReal (Real.exp (((n:ℝ)*d)*c^2/2-b)) := by
  let t := fun k : ℕ => (k:ℝ≥0)*d
  have ht : Monotone t := fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) bot_le
  have hp (s) : Measurable (path i s) := (measurable_path i).comp (measurable_const.prodMk measurable_id)
  let ℱ := Filtration.natural (path i) (fun s => (hp s).stronglyMeasurable)
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Sample) :=
    ⟨fun k => ℱ (t k), fun _ _ h => ℱ.mono (ht h), fun k => ℱ.le _⟩
  have : IsFilteredPreBrownian (path i) ℱ law := (path_isBrownian i).isFilteredPreBrownian hp
  have hmart := (IsPreBrownianReal.isMartingale (path i) ℱ law).smul c
  let F := fun k ω => Real.exp (c*path i (t k) ω)
  have hint (k) : Integrable (F k) law := ((path_isBrownian i).hasLaw_eval (t k)).integrable_comp
    (integrable_exp_mul_gaussianReal c)
  have hsub : Submartingale F 𝒢 law := by
    refine ⟨fun k => Real.continuous_exp.comp_stronglyMeasurable (hmart.1 (t k)),?_,hint⟩
    intro k l hkl
    have hj := convexOn_exp.map_condExp_le_univ (ℱ.le (t k)) Real.continuous_exp.lowerSemicontinuous
      (hmart.integrable (t l)) (hint l)
    filter_upwards [hmart.2 _ _ (ht hkl),hj] with ω he h
    exact (congrArg Real.exp he).ge.trans h
  let ε := (Real.exp b).toNNReal
  have he : (ε:ℝ) = Real.exp b := Real.coe_toNNReal _ (Real.exp_pos _).le
  let E := {ω | (ε:ℝ) ≤ (range (n+1)).sup' nonempty_range_add_one (fun k => F k ω)}
  have hsubE : {ω | ∃ k ≤ n, b < c*path i ((k:ℝ≥0)*d) ω} ⊆ E := by
    rintro ω ⟨k,hk,hh⟩
    exact (he.le.trans (Real.exp_le_exp.mpr hh.le)).trans
      (le_sup' (fun k => F k ω) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hmax := maximal_ineq hsub (show 0 ≤ F from fun k ω => (Real.exp_pos _).le) (ε := ε) n
  have hm : ∫ ω in E, F n ω ∂law ≤ ∫ ω, F n ω ∂law := integral_mono_measure Measure.restrict_le_self
    (.of_forall fun _ => (Real.exp_pos _).le) (hint n)
  have hgauss : (∫ ω, F n ω ∂law) = Real.exp (((n:ℝ)*d)*c^2/2) := by
    change mgf (path i (t n)) law c = _
    rw [mgf_gaussianReal ((path_isBrownian i).hasLaw_eval _)]
    simp [t]
  have hbnd := hmax.trans (ENNReal.ofReal_le_ofReal hm)
  rw [hgauss] at hbnd
  apply (measure_mono hsubE).trans
  have hε : (ε:ℝ≥0∞) ≠ 0 := by simp [ε,Real.exp_pos]
  rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos b)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inl ENNReal.coe_ne_top)).mpr
  simpa only [mul_comm (law E), ← he,ENNReal.ofReal_coe_nnreal] using hbnd

/-- A one-sided range bound on the whole continuous-time path. -/
theorem path_crossing_bound (i : Fin 2) (c b : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    law {ω | ∃ s ≤ T, b < c * path i s ω} ≤ ENNReal.ofReal (Real.exp ((T:ℝ)*c^2/2-b)) := by
  let d := fun n : ℕ => T / (n:ℝ≥0)
  let E := fun n : ℕ => {ω | ∃ k ≤ n, b < c * path i ((k:ℝ≥0)*d n) ω}
  let A := fun j : ℕ => ⋂ n ≥ j, E n
  have ha : Monotone A := fun _ _ hj ω hw => by
    simp only [A,mem_iInter] at hw ⊢
    exact fun n hn => hw n (hj.trans hn)
  have ht : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
  have hin : {ω | ∃ s ≤ T, b < c*path i s ω} ⊆ ⋃ j, A j := by
    rintro ω ⟨s,hs,hb⟩
    let a := (s:ℝ)/(T:ℝ)
    let k := fun n : ℕ => ⌊a*(n:ℝ)⌋₊
    have ha0 : 0 ≤ a := div_nonneg s.coe_nonneg ht.le
    have ha1 : a ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast hs)
    have hk (n) : k n ≤ n := by
      apply (Nat.floor_mono (show a*(n:ℝ) ≤ (n:ℝ) by
        simpa using mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg n))).trans
      simp
    have htime : Tendsto (fun n => ((k n : ℝ≥0)*d n)) atTop (𝓝 s) := by
      apply NNReal.tendsto_coe.mp
      have hh := ((tendsto_nat_floor_mul_div_atTop ha0).comp tendsto_natCast_atTop_atTop).mul_const (T:ℝ)
      convert hh using 1
      · funext n
        simp [k,d,div_eq_mul_inv,mul_comm,mul_assoc]
      · rw [div_mul_cancel₀ (s:ℝ) ht.ne']
    have hc := ((continuous_brownian (ω (.inl i))).continuousAt.tendsto.comp htime).const_mul c
    have hev : ∀ᶠ n in atTop, ω ∈ E n :=
      (hc.eventually_const_lt hb).mono (fun n hn => ⟨k n,hk n,hn⟩)
    obtain ⟨j,hj⟩ := eventually_atTop.mp hev
    exact mem_iUnion.mpr ⟨j,by simpa only [A,mem_iInter] using hj⟩
  apply (measure_mono hin).trans
  rw [ha.measure_iUnion]
  apply iSup_le
  intro j
  let n := j+1
  have he : A j ⊆ E n := iInter_subset_of_subset n (iInter_subset _ (Nat.le_succ j))
  apply (measure_mono he).trans
  have hn : (n:ℝ) ≠ 0 := by dsimp [n]; positivity
  simpa [E,d,NNReal.coe_div, show (n:ℝ)*((T:ℝ)/n) = T by field_simp] using exponential_grid_crossing i c b (d n) n

/-- Superexponential confinement at the radius T² used to discretize translations. -/
theorem path_range_quadratic (i : Fin 2) {T : ℝ≥0} (hT : 0 < T) :
    law {ω | ∃ s ≤ T, (T:ℝ)^2 < |path i s ω|} ≤
      ENNReal.ofReal (2*Real.exp (-(T:ℝ)^3/2)) := by
  have ht : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
  let E := fun c : ℝ => {ω | ∃ s ≤ T, (T:ℝ)^3 < c*path i s ω}
  have he : {ω | ∃ s ≤ T, (T:ℝ)^2 < |path i s ω|} ⊆ E T ∪ E (-(T:ℝ)) := by
    rintro ω ⟨s,hs,hb⟩
    rcases lt_abs.mp hb with h|h
    · exact Or.inl ⟨s,hs,by nlinarith only [mul_lt_mul_of_pos_left h ht]⟩
    · exact Or.inr ⟨s,hs,by nlinarith only [mul_lt_mul_of_pos_left h ht]⟩
  apply (measure_mono he).trans ((measure_union_le _ _).trans _)
  apply (add_le_add (path_crossing_bound i (T:ℝ) ((T:ℝ)^3) hT)
    (path_crossing_bound i (-(T:ℝ)) ((T:ℝ)^3) hT)).trans_eq
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1
  ring_nf

end WXZ.BrownianModel
