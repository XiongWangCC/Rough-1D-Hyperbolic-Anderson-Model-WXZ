import WXZ.OrderedSpectralKernel
import WXZ.KernelPlancherel
import WXZ.ResolventProduct

/-! Joint Borel measurability for integrating the time Plancherel identity in space. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WXZ

private theorem measurable_orderedWave_family {A : Type*} [MeasurableSpace A]
    (v : List (A → ℝ)) (hv : ∀ g ∈ v, Measurable g) :
    Measurable (fun p : A × ℝ => orderedWave (v.map (fun g => g p.1)) p.2) := by
  induction v with
  | nil => simp [orderedWave]
  | cons g v ih =>
    have hprev := ih (fun h hh => hv h (List.mem_cons_of_mem _ hh))
    have hg := hv g (List.mem_cons_self ..)
    let F := fun (q : (A × ℝ) × ℝ) =>
      orderedWave (v.map (fun h => h q.1.1)) q.2 *
      (((q.1.2-q.2) * Real.sinc ((q.1.2-q.2) * g q.1.1) : ℝ) : ℂ)
    have hm : Measurable F := by
      apply (hprev.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      fun_prop
    let D := {q : (A × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.2}
    have hd : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
    have hInt := ((hm.indicator hd).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    convert hInt using 1
    ext p
    change orderedWave (g p.1 :: _) p.2 = ∫ s : ℝ, D.indicator F (p,s)
    have hfun : (fun s => D.indicator F (p,s)) = (Ioc 0 p.2).indicator (fun s => F (p,s)) := rfl
    rw [hfun, integral_indicator measurableSet_Ioc, orderedWave, posConvolution]
    by_cases ht : 0 < p.2
    · rw [indicator_of_mem (show p.2 ∈ Ioi 0 from ht), intervalIntegral.integral_of_le ht.le]
      rfl
    · rw [indicator_of_notMem (show p.2 ∉ Ioi 0 from ht), Ioc_eq_empty_of_le (le_of_not_gt ht), setIntegral_empty]

theorem measurable_orderedSpectralKernel (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => orderedSpectralKernel n p.1 p.2) := by
  let v := (List.ofFn (fun j : Fin n => fun ξ : Fin n → ℝ => cumulativeFrequency ξ j)).reverse
  have h : ∀ g ∈ v, Measurable g := by
    simp only [v, List.mem_reverse, List.mem_ofFn]
    rintro g ⟨j,rfl⟩
    exact (measurable_pi_apply j).comp (cumulativeFrequency (n := n)).continuous_of_finiteDimensional.measurable
  have he := (measurable_orderedWave_family v h).comp (measurable_swap (α := ℝ) (β := Fin n → ℝ))
  simpa only [v, List.map_reverse, List.map_ofFn, Function.comp_def, Prod.swap, orderedSpectralKernel] using he

end WXZ
