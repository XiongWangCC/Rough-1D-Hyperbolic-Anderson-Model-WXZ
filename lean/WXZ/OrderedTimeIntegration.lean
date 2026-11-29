import WXZ.CumulativeFrequency
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A positive time cube decomposed into permuted, ordered chambers, parametrized by
positive successive time gaps. The diagonals have Lebesgue measure zero. -/
noncomputable section
open MeasureTheory Set
namespace WXZ.OrderedTime

def positive (n : ℕ) : Set (Fin n → ℝ) := univ.pi fun _ => Ioi 0

def chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {t | t ∈ positive n ∧ StrictMono (t ∘ σ)}

theorem measurableSet_chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurableSet (chamber σ) := by
  have he : chamber σ = (positive n) ∩ ⋂ a : Fin n, ⋂ b : Fin n, ⋂ (_ : a < b),
      {t : Fin n → ℝ | t (σ a) < t (σ b)} := by ext; simp [chamber, StrictMono]
  rw [he]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioi).inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

private theorem ae_injective (n : ℕ) :
    ∀ᵐ t : Fin n → ℝ ∂volume, Function.Injective t := by
  have hp (a b : Fin n) (hab : a ≠ b) : ∀ᵐ t : Fin n → ℝ ∂volume, t a ≠ t b := by
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a) - LinearMap.proj b
    have hker : LinearMap.ker L ≠ ⊤ := by
      intro he
      have hm : Pi.single a (1:ℝ) ∈ LinearMap.ker L := by rw [he]; trivial
      simp [LinearMap.mem_ker, L, Pi.single_eq_of_ne hab.symm] at hm
    rw [ae_iff]
    convert Measure.addHaar_submodule volume _ hker using 2
    ext t
    simp [LinearMap.mem_ker, L, sub_eq_zero]
  have forallPairs : ∀ᵐ t : Fin n → ℝ ∂volume, ∀ a b, a ≠ b → t a ≠ t b :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => by
      by_cases h : a = b
      · exact .of_forall fun _ hn => (hn h).elim
      · exact (hp a b h).mono fun _ hx _ => hx
  filter_upwards [forallPairs] with t ht
  exact fun a b h => Classical.byContradiction fun hn => ht a b hn h

private theorem chamber_disjoint (n : ℕ) :
    Pairwise fun σ τ : Equiv.Perm (Fin n) => Disjoint (chamber σ) (chamber τ) := by
  intro σ τ hne
  refine Set.disjoint_left.2 fun t ht hu => hne ?_
  have htinj : Function.Injective t := by
    intro a b he
    apply σ.symm.injective
    apply ht.2.injective
    simpa using he
  have he := Tuple.unique_monotone ht.2.monotone hu.2.monotone
  exact Equiv.ext fun j => htinj (congrFun he j)

theorem cons_castSucc_eq_previous {n : ℕ} (t : Fin n → ℝ) (j : Fin n) :
    (Fin.cons 0 t : Fin (n+1) → ℝ) j.castSucc = previousFrequency t j := by
  unfold previousFrequency
  split_ifs with h
  · rw [show j.castSucc = 0 from Fin.ext h]; rfl
  · let k : Fin n := FrequencySheets.predecessor j
    have he : j.castSucc = k.succ := by
      apply Fin.ext
      change j.val = j.val - 1 + 1
      omega
    rw [he, Fin.cons_succ]

theorem ordered_cumulative_iff {n : ℕ} (u : Fin n → ℝ) :
    StrictMono (Fin.cons 0 (cumulativeFrequency u)) ↔ u ∈ positive n := by
  rw [Fin.strictMono_iff_lt_succ]
  simp only [Fin.cons_succ, cons_castSucc_eq_previous]
  have he (j : Fin n) : previousFrequency (cumulativeFrequency u) j < cumulativeFrequency u j ↔ 0 < u j := by
    rw [← sub_pos, difference_cumulativeFrequency]
  simp [he, positive, Set.mem_pi]

/-- Each permutation contributes a volume-preserving positive-gap integral. -/
theorem integral_by_permutation {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : Measurable f) (hi : IntegrableOn f (positive n)) :
    (∫ t in positive n, f t) =
      ∑ σ : Equiv.Perm (Fin n), ∫ u in positive n, f (cumulativeFrequency u ∘ σ.symm) := by
  classical
  have hunion : positive n =ᵐ[volume] ⋃ σ : Equiv.Perm (Fin n), chamber σ := by
    filter_upwards [ae_injective n] with t ht
    apply propext
    constructor
    · intro hp
      exact mem_iUnion.2 ⟨Tuple.sort t, hp,
        (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)⟩
    · intro h
      obtain ⟨σ,hσ⟩ := mem_iUnion.1 h
      exact hσ.1
  conv_lhs => rw [Measure.restrict_congr_set hunion]
  rw [integral_iUnion_fintype measurableSet_chamber
    (chamber_disjoint n) (fun _ => hi.mono_set fun _ h => h.1)]
  apply Finset.sum_congr rfl
  intro σ _
  let g := fun u : Fin n → ℝ => cumulativeFrequency u ∘ σ.symm
  have hg : MeasurePreserving g volume volume := by
    convert (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).comp
      (cumulativeFrequency_measurePreserving n) using 1
    funext u j
    obtain ⟨a,rfl⟩ := σ.surjective j
    simp [g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hpre : g ⁻¹' chamber σ = positive n := by
    ext u
    change ((∀ j ∈ (univ : Set (Fin n)), 0 < cumulativeFrequency u (σ.symm j)) ∧
      StrictMono ((cumulativeFrequency u ∘ σ.symm) ∘ σ)) ↔ _
    rw [← ordered_cumulative_iff, Fin.strictMono_cons]
    simp only [mem_univ, forall_const, Function.comp_def, Equiv.symm_apply_apply]
    exact and_congr_left' ⟨fun h j => by simpa using h (σ j), fun h j => h _⟩
  calc
    _ = ∫ t in chamber σ, f t ∂Measure.map g volume := by rw [hg.map_eq]
    _ = ∫ u in g ⁻¹' chamber σ, f (g u) :=
      setIntegral_map (measurableSet_chamber σ) hf.aestronglyMeasurable hg.measurable.aemeasurable
    _ = _ := by rw [hpre]

end WXZ.OrderedTime
