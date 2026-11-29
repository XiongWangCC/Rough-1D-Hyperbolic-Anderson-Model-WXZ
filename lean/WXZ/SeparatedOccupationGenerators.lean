import WXZ.OccupationFamilyWitness

/-! Additivity of simultaneous generator tests at separated centers.
Choosing centers throughout an open neighborhood is the remaining topological step. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace WXZ.Occupation
open BrownianModel

private theorem generator_germ {v w : ℝ → ℝ} {x : ℝ} (h : v =ᶠ[𝓝 x] w) :
    generatorPotential (fun y => 1+v y) x = generatorPotential (fun y => 1+w y) x := by
  simp only [generatorPotential,iteratedDeriv_const_add (by decide : 0 < 2),h.iteratedDeriv_eq 2,h.eq_of_nhds]

/-- With pairwise disjoint closed supports, at each point at most one perturbation
contributes to the logarithmic generator of the positive test. -/
theorem generator_sum_of_disjoint {m : ℕ} (f : Fin m → ℝ → ℝ)
    (hd : ∀ j k, j ≠ k → Disjoint (tsupport (f j)) (tsupport (f k))) (x : ℝ) :
    generatorPotential (fun y => 1+∑ j, f j y) x =
      ∑ j, generatorPotential (fun y => 1+f j y) x := by
  classical
  have hzero {g : ℝ → ℝ} (h : x ∉ tsupport g) :
      generatorPotential (fun y => 1+g y) x = 0 := by
    apply (generator_germ (notMem_tsupport_iff_eventuallyEq.mp h)).trans
    simp [generatorPotential,iteratedDeriv_succ,iteratedDeriv_zero]
  by_cases h : ∃ j, x ∈ tsupport (f j)
  · obtain ⟨j,hj⟩ := h
    have hout (k) (hk : k ≠ j) : x ∉ tsupport (f k) :=
      fun hx => (Set.disjoint_left.mp (hd k j hk)) hx hj
    have he := (eventually_all_finset (Finset.univ.erase j)).2 (fun k hk =>
      notMem_tsupport_iff_eventuallyEq.mp (hout k (Finset.mem_erase.mp hk).1))
    have hg : (fun y => ∑ k, f k y) =ᶠ[𝓝 x] f j := he.mono (fun y hy =>
      Finset.sum_eq_single j (fun k _ hk => hy k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩))
        (fun hj => (hj (Finset.mem_univ _)).elim))
    rw [generator_germ hg,Finset.sum_eq_single j (fun k _ hk => hzero (hout k hk))
      (fun h => (h (Finset.mem_univ _)).elim)]
  · push Not at h
    have he := (eventually_all_finset (Finset.univ : Finset (Fin m))).2
      (fun k _ => notMem_tsupport_iff_eventuallyEq.mp (h k))
    have hg : (fun y => ∑ k, f k y) =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
      he.mono (fun y hy => Finset.sum_eq_zero (fun k hk => hy k hk))
    rw [generator_germ hg,Finset.sum_eq_zero (fun k _ => hzero (h k))]
    simp [generatorPotential,iteratedDeriv_succ,iteratedDeriv_zero]

/-- A single tuple of disjoint translated tests with the desired individual
integrals supplies their sum as the local threshold throughout the neighborhood. -/
theorem localGenerator_of_joint_centers {p : CoordinateClosure} {U : Set CoordinateClosure}
    (hU : IsOpen U) (hpU : p ∈ U) {m : ℕ} {v : Fin m → ℝ → ℝ}
    (hv : ∀ j, ContDiff ℝ 3 (v j)) (hs : ∀ j, HasCompactSupport (v j))
    (hp : ∀ j x, 0 ≤ v j x) (b : Fin m → ℝ)
    (hc : ∀ μ : ProbabilityMeasure ℝ, occupationPoint μ ∈ U → ∃ a : Fin m → ℝ,
      (∀ j k, j ≠ k → Disjoint (tsupport (fun x => v j (x-a j))) (tsupport (fun x => v k (x-a k)))) ∧
      ∀ j, b j ≤ ∫ x, generatorPotential (fun y => 1+v j (y-a j)) x ∂(μ : Measure ℝ)) :
    HasLocalGenerator p (∑ j, b j) := by
  refine ⟨U,hU,hpU,m,v,hv,hs,hp,fun μ hμ => ?_⟩
  obtain ⟨a,hd,ha⟩ := hc μ hμ
  refine ⟨a,(Finset.sum_le_sum (fun j _ => ha j)).trans_eq ?_⟩
  let f := fun j x => v j (x-a j)
  have hI (j) : Integrable (generatorPotential (fun y => 1+f j y)) (μ : Measure ℝ) := by
    have hfj : ContDiff ℝ 3 (f j) := (hv j).comp (contDiff_id.sub contDiff_const)
    have he : f j = v j ∘ Homeomorph.addRight (-a j) := by
      funext x; change v j (x-a j) = v j (x + -a j); rw [sub_eq_add_neg]
    have hsj : HasCompactSupport (f j) := he ▸ (hs j).comp_homeomorph _
    exact (generatorPairFunction hfj hsj (fun x => hp j _)).continuous.integrable_of_hasCompactSupport
      (generator_compact hsj)
  have he (x) := generator_sum_of_disjoint f hd x
  change _ = ∫ x, generatorPotential (fun y => 1+∑ j, f j y) x ∂(μ : Measure ℝ)
  simp_rw [he]
  exact (integral_finsetSum _ (fun j _ => hI j)).symm

end WXZ.Occupation
