import WXZ.WickMehler

/-! Reduction of Mehler integrals over an arbitrary spatial Gaussian field to a
finite product of standard Gaussian laws on the span of its test directions. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace WXZ

/-- The product standard Gaussian law in dimension `d`, including dimension zero. -/
abbrev standardCoordinateLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

/-- Mehler averaging on finite-dimensional standard Gaussian coordinates. -/
def standardCoordinateMehler (d : ℕ) (ρ : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ y, f (fun i => ρ*x i + Real.sqrt (1-ρ^2)*y i) ∂standardCoordinateLaw d

theorem measurable_standardCoordinateMehler (d : ℕ) (ρ : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) : Measurable (standardCoordinateMehler d ρ f) := by
  let k := fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
    f (fun i => ρ*xy.1 i + Real.sqrt (1-ρ^2)*xy.2 i)
  have hk : Measurable k := hf.comp <| Measurable.of_eval fun _ => by fun_prop
  exact hk.stronglyMeasurable.integral_prod_right'.measurable

variable {H : ℝ}

/-- Choose coordinates on the span of a finite family, including degenerate families. -/
theorem exists_orthonormal_coordinates {ι : Type*} [Fintype ι] (h : ι → spectralSpace H) :
    ∃ (d : ℕ) (e : Fin d → spectralSpace H) (a : ι → Fin d → ℝ),
      Orthonormal ℝ e ∧ ∀ i, ∑ j, a i j • e j = h i := by
  let S := Submodule.span ℝ (Set.range h)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range h)
  let b := stdOrthonormalBasis ℝ S
  let v (i : ι) : S := ⟨h i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨_, fun j => (b j).val, fun i j => b.repr (v i) j,
    b.orthonormal.comp_linearIsometry S.subtypeₗᵢ, fun i => ?_⟩
  exact (map_sum S.subtype (fun j => b.repr (v i) j • b j) Finset.univ).symm.trans
    (congrArg S.subtype (b.sum_repr (v i)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : SpatialGaussianField H P)

/-- The noise samples on any finite orthonormal family have product standard Gaussian law. -/
theorem orthonormal_samples_measurePreserving {d : ℕ} {e : Fin d → spectralSpace H}
    (he : Orthonormal ℝ e) :
    MeasurePreserving (fun ω i => W.sample (e i) ω) P (standardCoordinateLaw d) := by
  refine ⟨Measurable.of_eval fun _ => W.measurable _, ?_⟩
  rw [(independent_orthonormal_samples W he).map_fun_eq_pi_map
    (fun i => (W.measurable (e i)).aemeasurable)]
  simp only [standardCoordinateLaw, (W.hasLaw_component _).map_eq, he.nnnorm_eq_one, one_pow]

omit [IsProbabilityMeasure P] in
/-- Identify the original coordinate map with its linear representation almost everywhere. -/
private theorem sample_coordinate_matrix_ae {ι : Type*} [Fintype ι] {d : ℕ}
    (h : ι → spectralSpace H) (e : Fin d → spectralSpace H) (a : ι → Fin d → ℝ)
    (ha : ∀ i, ∑ j, a i j • e j = h i) :
    ∀ᵐ ω ∂P, ∀ i, W.sample (h i) ω = ∑ j, a i j * W.sample (e j) ω := by
  apply ae_all_iff.mpr
  intro i
  have hh := W.realizes (∑ j, a i j • e j)
  rw [map_sum] at hh
  simp only [map_smul] at hh
  rw [ha] at hh
  refine hh.trans ((Lp.coeFn_fun_finsetSum _ _).trans ?_)
  have hs (j : Fin d) : ⇑(a i j • W.isometry (e j)) =ᵐ[P]
      fun ω => a i j * W.sample (e j) ω := by
    filter_upwards [Lp.coeFn_smul (a i j) (W.isometry (e j)), W.realizes (e j)] with ω hω heω
    rw [hω, heω, Pi.smul_apply, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hs] with ω hj
  exact Finset.sum_congr rfl fun j _ => hj j

/-- A cylindrical observable and its Mehler average are simultaneously realized on the same
finite product of standard Gaussian coordinates, with a common coordinate map. -/
theorem cylindricalMehler_standard_realization {ι : Type*} [Fintype ι] (h : ι → spectralSpace H)
    (ρ : ℝ) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∃ (d : ℕ) (F : (Fin d → ℝ) → ℝ) (X : Ω → Fin d → ℝ),
      Measurable F ∧ MeasurePreserving X P (standardCoordinateLaw d) ∧
      (fun ω => g (fun i => W.sample (h i) ω)) =ᵐ[P] F ∘ X ∧
      cylindricalMehler W ρ h g =ᵐ[P] standardCoordinateMehler d ρ F ∘ X := by
  classical
  obtain ⟨d, e, a, he, ha⟩ := exists_orthonormal_coordinates h
  let A (x : Fin d → ℝ) (i : ι) := ∑ j, a i j * x j
  let X (ω : Ω) (j : Fin d) := W.sample (e j) ω
  let F := g ∘ A
  have hmF : Measurable F := hg.comp <| Measurable.of_eval fun _ => by dsimp [A]; fun_prop
  have hmX : MeasurePreserving X P (standardCoordinateLaw d) := orthonormal_samples_measurePreserving W he
  have hcoord := sample_coordinate_matrix_ae W h e a ha
  refine ⟨d, F, X, hmF, hmX, ?_, ?_⟩
  · filter_upwards [hcoord] with ω hω
    exact congrArg g (funext hω)
  · filter_upwards [hcoord] with ω hω
    let b := Real.sqrt (1-ρ^2)
    let k (y : Fin d → ℝ) := F (fun j => ρ*X ω j + b*y j)
    calc
      cylindricalMehler W ρ h g ω = ∫ ω', k (X ω') ∂P := by
        apply integral_congr_ae
        filter_upwards [hcoord] with ω' hω'
        apply congrArg g
        funext i
        change b * W.sample (h i) ω' + ρ * W.sample (h i) ω =
          ∑ j, a i j * (ρ * W.sample (e j) ω + b * W.sample (e j) ω')
        rw [hω', hω, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        have hk : Measurable k := hmF.comp <| Measurable.of_eval fun _ => by fun_prop
        change (∫ ω', (k ∘ X) ω' ∂P) = ∫ y, k y ∂standardCoordinateLaw d
        exact (show HasLaw X (standardCoordinateLaw d) P from ⟨hmX.aemeasurable, hmX.map_eq⟩).integral_comp
          hk.aestronglyMeasurable

/-- The dimension-uniform `L² → Lᵠ` contraction of the standard Gaussian Mehler integral. -/
def StandardMehlerL2Bound (ρ : ℝ) (q : ℝ≥0∞) : Prop :=
  ∀ (d : ℕ) (F : (Fin d → ℝ) → ℝ), Measurable F →
    MemLp F 2 (standardCoordinateLaw d) →
    eLpNorm (standardCoordinateMehler d ρ F) q (standardCoordinateLaw d) ≤
      eLpNorm F 2 (standardCoordinateLaw d)

/-- Any dimension-uniform Gaussian Mehler inequality for square-integrable functions transfers
with identical exponents and constant to every measurable finite cylinder of the field. -/
theorem cylindricalMehler_le_of_standard {q : ℝ≥0∞} {ρ : ℝ}
    (hstandard : StandardMehlerL2Bound ρ q)
    {ι : Type*} [Fintype ι] (h : ι → spectralSpace H) {g : (ι → ℝ) → ℝ}
    (hg : Measurable g) (hL : MemLp (fun ω => g (fun i => W.sample (h i) ω)) 2 P) :
    eLpNorm (cylindricalMehler W ρ h g) q P ≤
      eLpNorm (fun ω => g (fun i => W.sample (h i) ω)) 2 P := by
  obtain ⟨d, F, X, hmF, hmX, hin, hout⟩ := cylindricalMehler_standard_realization W h ρ hg
  have hFin : MemLp F 2 (standardCoordinateLaw d) := by
    rw [← hmX.map_eq, memLp_map_measure_iff hmF.aestronglyMeasurable hmX.aemeasurable]
    exact (memLp_congr_ae hin).mp hL
  rw [eLpNorm_congr_ae hout, eLpNorm_congr_ae hin,
    eLpNorm_comp_measurePreserving (measurable_standardCoordinateMehler d ρ hmF).aestronglyMeasurable hmX,
    eLpNorm_comp_measurePreserving hmF.aestronglyMeasurable hmX]
  exact hstandard d F hmF hFin

/-- The finite homogeneous-chaos estimate follows with the exact Mehler multiplier. -/
theorem finiteWick_eLpNorm_le_of_standard {q : ℝ≥0∞} {ρ : ℝ} (hρ : ρ^2 ≤ 1)
    (hstandard : StandardMehlerL2Bound ρ q) {ι : Type*} [Fintype ι]
    (s : Finset ι) (h : ι → spectralSpace H) (c : ι → ℝ) (n : ℕ) :
    ‖ρ^n‖ₑ * eLpNorm (fun ω => ∑ i ∈ s, c i * wickPower W (h i) n ω) q P ≤
      eLpNorm (fun ω => ∑ i ∈ s, c i * wickPower W (h i) n ω) 2 P := by
  let g (z : ι → ℝ) := ∑ i ∈ s, c i * (Hermite.varianceHermite (‖h i‖^2) n).eval (z i)
  let Z (ω : Ω) := ∑ i ∈ s, c i * wickPower W (h i) n ω
  have hm : Measurable g := by dsimp [g]; fun_prop
  have hL : MemLp Z 2 P := memLp_finsetSum s fun i _ => (wickPower_memLp W (h i) n).const_mul (c i)
  have he : cylindricalMehler W ρ h g = ρ^n • Z :=
    funext (cylindricalMehler_homogeneousWick W s h c n hρ)
  have hb := cylindricalMehler_le_of_standard W hstandard h hm hL
  rw [he, eLpNorm_const_smul] at hb
  exact hb

end WXZ
