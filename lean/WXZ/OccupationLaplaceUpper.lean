import WXZ.SmoothVariational
import WXZ.BandConfiguration
import WXZ.FixedBandClock

/-! The upper half of the bounded Laplace principle, applied to the actual
Brownian occupation measure. Only probabilities of closed superlevels are needed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- A finite mesh of the range converts superlevel probability bounds to a
Laplace bound. All estimates use real time and the same underlying law. -/
theorem bounded_laplace_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → Ω → ℝ) {K c : ℝ} (hm : ∀ t > 0, Measurable (Z t))
    (hlo : ∀ t > 0, ∀ ω, 0 ≤ Z t ω) (hhi : ∀ t > 0, ∀ ω, Z t ω ≤ K)
    (htail : ∀ x : ℝ, 0 ≤ x → ∀ δ > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      P.real {ω | x ≤ Z t ω} ≤ Real.exp ((c-x+δ)*t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, Real.log (∫ ω, Real.exp (t*Z t ω) ∂P) / t ≤ c+ε := by
  classical
  let d := ε/3
  have hd : 0 < d := by dsimp [d]; positivity
  let n := ⌊K/d⌋₊ + 1
  let J := Finset.range n
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hbins := (eventually_all_finset J).2 (fun j _ => htail ((j:ℝ)*d) (by positivity) d hd)
  filter_upwards [hbins,eventually_gt_atTop (0:ℝ), eventually_ge_atTop (Real.log n / d)] with t hb ht hlarge
  let A := fun j : ℕ => {ω | (j:ℝ)*d ≤ Z t ω}
  let w := fun j : ℕ => Real.exp ((((j:ℝ)+1)*d)*t)
  have hA (j) : MeasurableSet (A j) := measurableSet_le measurable_const (hm t ht)
  have hI (j) : Integrable ((A j).indicator (fun _ => w j)) P :=
    (integrable_const _).indicator (hA j)
  have hpos (j : ℕ) (ω : Ω) : 0 ≤ (A j).indicator (fun _ => w j) ω :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hpoint (ω : Ω) : Real.exp (t * Z t ω) ≤ ∑ j ∈ J, (A j).indicator (fun _ => w j) ω := by
    let j := ⌊Z t ω / d⌋₊
    have hj : j ∈ J := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (hhi t ht ω) hd.le)))
    have hmj : ω ∈ A j := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hlo t ht ω) hd.le))
    have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (Z t ω / d))
    apply le_trans _ (Finset.single_le_sum (fun k _ => hpos k ω) hj)
    rw [indicator_of_mem hmj]
    exact Real.exp_le_exp.mpr (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_right hu.le ht.le)
  have hint : Integrable (fun ω => Real.exp (t * Z t ω)) P := by
    apply (integrable_const (Real.exp (t*K))).mono_nonneg ((hm t ht).const_mul t).exp.aestronglyMeasurable
      (.of_forall fun _ => (Real.exp_pos _).le)
    exact .of_forall fun ω => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hhi t ht ω) ht.le)
  have hprob (j) (hj : j ∈ J) :
      (∫ ω, (A j).indicator (fun _ => w j) ω ∂P) ≤ Real.exp ((c+2*d)*t) := by
    rw [integral_indicator_const _ (hA j), smul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (hb j hj) (Real.exp_pos _).le).trans_eq
    change Real.exp _ * Real.exp ((((j:ℝ)+1)*d)*t) = _
    rw [← Real.exp_add]
    congr 1
    ring
  have htot := integral_mono hint (integrable_finsetSum J (fun j _ => hI j)) hpoint
  rw [integral_finsetSum J (fun j _ => hI j)] at htot
  have hu : (∫ ω, Real.exp (t * Z t ω) ∂P) ≤ (n : ℝ) * Real.exp ((c+2*d)*t) :=
    htot.trans ((Finset.sum_le_sum hprob).trans_eq (by simp [J]))
  have hn' : (n : ℝ) ≤ Real.exp (d*t) := (Real.log_le_iff_le_exp hn).mp (by
    rw [mul_comm]; exact (div_le_iff₀ hd).mp hlarge)
  have hx : 0 < ∫ ω, Real.exp (t * Z t ω) ∂P := by
    apply lt_of_lt_of_le zero_lt_one
    simpa using integral_mono (integrable_const (1:ℝ)) hint
      (fun ω => Real.one_le_exp (mul_nonneg ht.le (hlo t ht ω)))
  apply (div_le_iff₀ ht).mpr
  apply (Real.log_le_iff_le_exp hx).2
  refine hu.trans ((mul_le_mul_of_nonneg_right hn' (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  dsimp [d]
  ring

namespace BrownianModel

def pathBandFunctional (H R t : ℝ) (i : Fin 2) (ω : Sample) : ℝ :=
  Real.sqrt (bandEnergy H R (Occupation.normalizedMeasure (realPath i ω) t))

/-- The closed-superlevel upper estimate required from the Brownian occupation
LDP. Its test for a lower bound on the Dirichlet cost ranges over countable
families of mass-weighted unit Sobolev profiles, including the empty family. -/
def OccupationSuperlevelUpper (H R : ℝ) (i : Fin 2) : Prop :=
  ∀ a > (0:ℝ), ∀ x ≥ (0:ℝ), ∀ r : ℝ,
    (∀ (ι : Type) [Countable ι] (m : ι → ℝ) (g : ι → UnitProfile),
      (∀ j, 0 ≤ m j) → Summable m → (∑' j, m j) ≤ 1 →
      Summable (fun j => m j * ‖(g j).dg‖ ^ 2) →
      x ≤ a * configurationFunctional H R (fun j => profileMeasure (m j) (g j)) →
      r ≤ (∑' j, m j * ‖(g j).dg‖ ^ 2)/2) →
    ∀ δ > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      law.real {ω | x ≤ a * pathBandFunctional H R t i ω} ≤ Real.exp ((-r+δ)*t)

theorem fixed_band_laplace_of_superlevel {H R a : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hR : 0 < R) (ha : 0 < a) (i : Fin 2) (hld : OccupationSuperlevelUpper H R i)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop,
      Real.log (∫ ω, Real.exp (a*Real.sqrt (selfCutoff H R t i ω)) ∂law) / t ≤
      (2:ℝ)^((1-H)/(1+H))*a^(2/(1+H))*variationalSupremum H 1 + ε := by
  let c := (2:ℝ)^((1-H)/(1+H))*a^(2/(1+H))*variationalSupremum H 1
  let Z := fun t ω => a * pathBandFunctional H R t i ω
  have he {t : ℝ} (ht : 0 < t) (ω) : Z t ω = a*(t⁻¹ * Real.sqrt (selfCutoff H R t i ω)) :=
    congrArg (a * ·) (normalizedOccupation_sqrt_energy hhi hR.le ht i ω)
  have hm (t : ℝ) (ht : 0 < t) : Measurable (Z t) := by
    simp_rw [funext (he ht)]
    exact (((measurable_selfCutoff measurable_id measurable_const measurable_const i).sqrt.const_mul _).const_mul _)
  have hK (t : ℝ) (ht : 0 < t) (ω) :
      Z t ω ≤ a * Real.sqrt (((spectralMeasure H).restrict (Ioc (-R) R)).real univ) := by
    have hp : Measurable (realPath i ω) :=
      ((ProbabilityTheory.continuous_brownian (ω (.inl i))).comp continuous_real_toNNReal).measurable
    have := Occupation.normalizedMeasure_probability hp ht
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) ha.le
    simpa using bandEnergy_le_mass_sq hhi R (Occupation.normalizedMeasure (realPath i ω) t)
  have htail (x : ℝ) (hx : 0 ≤ x) (δ : ℝ) (hδ : 0 < δ) := hld a ha x hx (x-c)
    (by
      intro ι _ m g hm hs hM hd hlevel
      have hv := configuration_variational_bound hlo hhi ha R m g hm hs hM hd
      dsimp [c]
      linarith only [hv,hlevel]) δ hδ
  have h := bounded_laplace_upper law Z hm (fun t ht ω => mul_nonneg ha.le (Real.sqrt_nonneg _)) hK
    (fun x hx δ hδ => by simpa only [neg_sub] using htail x hx δ hδ) hε
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hu ht
  convert hu using 1
  congr 2
  apply integral_congr_ae
  filter_upwards with ω
  change Real.exp _ = Real.exp (t * Z t ω)
  rw [he ht]
  congr 1
  field_simp

/-- The second assertion of Lemma 3.4 from the same occupation probability bound. -/
theorem band_kill_of_superlevel {H R a : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hR : 0 < R) (ha : 0 < a) (i : Fin 2) (hld : OccupationSuperlevelUpper H R i)
    (hcrit : a < (2/variationalSupremum H 1)^((1+H)/2)/2) :
    Integrable (fun ω => Real.exp (a*Real.sqrt (selfCutoff H R (clock i ω) i ω))) law :=
  stopped_self_integrable_of_band_laplace hlo hhi hR ha i hcrit
    (fun _ hε => fixed_band_laplace_of_superlevel hlo hhi hR ha i hld hε)

/-- Theorem 1.2 on the given noise from the closed-superlevel Brownian estimate. -/
theorem momentTheoremFor_of_occupation_superlevel {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hld : -(1/4:ℝ) < H → H < 1/2 → ∀ R > (0:ℝ), ∀ i, OccupationSuperlevelUpper H R i) :
    MomentTheoremFor W := by
  apply momentTheoremFor_of_fixed_band_laplace W
  intro hlo hhi R a hR ha i ε hε
  exact fixed_band_laplace_of_superlevel hlo hhi hR ha i (hld hlo hhi R hR i) hε

end BrownianModel
end WXZ
