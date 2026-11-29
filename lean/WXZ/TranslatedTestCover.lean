import WXZ.OccupationTestProbability
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Polynomial covers for translations of a fixed finite list of compactly supported
tests on a bounded spatial window. -/
noncomputable section
open MeasureTheory Set Finset
namespace WXZ.BrownianModel

private theorem translate_cover {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) (hs : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ B : ℝ, 0 ≤ B → ∃ J : Finset ℝ, (J.card:ℝ) ≤ D*(1+B) ∧
      ∀ a : ℝ, ∃ b ∈ J, ∀ x : ℝ, |x| ≤ B → dist (g (x-a)) (g (x-b)) ≤ ε := by
  classical
  obtain ⟨R,hR,hbound⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hg) ε hε
  let D := 2*(1+R)/δ+2
  refine ⟨D,by dsimp [D]; positivity,fun B hB => ?_⟩
  let L := B+R
  let N := ⌊2*L/δ⌋₊+1
  let grid := (range N).image (fun k : ℕ => -L+(k:ℝ)*δ)
  let J := insert (L+1) grid
  refine ⟨J,?_,fun a => ?_⟩
  · have hc : J.card ≤ N+1 := (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_image_le).trans_eq (card_range N)) 1)
    have hfloor := Nat.floor_le (show 0 ≤ 2*L/δ by dsimp [L]; positivity)
    have hcast : (J.card:ℝ) ≤ (⌊2*L/δ⌋₊:ℝ)+1+1 := by exact_mod_cast hc
    apply hcast.trans
    dsimp [D,L] at *
    have hh : 2*(B+R)/δ ≤ 2*(1+R)/δ*(1+B) := by
      field_simp
      nlinarith [mul_nonneg hR.le hB]
    linarith
  · by_cases ha : |a| ≤ L
    · let k := ⌊(a+L)/δ⌋₊
      have h0 : 0 ≤ (a+L)/δ := div_nonneg (by linarith [(abs_le.mp ha).1]) hδ.le
      have hk : k < N := Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith [(abs_le.mp ha).2]) hδ.le))
      refine ⟨-L+k*δ,mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hk)),fun x _ => ?_⟩
      apply (huc ?_).le
      have hl := (le_div_iff₀ hδ).mp (Nat.floor_le h0)
      have hu := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((a+L)/δ))
      rw [Real.dist_eq, abs_lt]
      dsimp [k]
      constructor <;> linarith
    · refine ⟨L+1,mem_insert_self ..,fun x hx => ?_⟩
      have hz (y : ℝ) (hy : L < |y|) : g (x-y) = 0 := by
        by_contra h
        have hb := hbound (x-y) (subset_tsupport g h)
        rw [Real.norm_eq_abs] at hb
        rcases lt_abs.mp hy with hy|hy <;> dsimp [L] at * <;>
          linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hx).1,(abs_le.mp hx).2]
      rw [hz a (lt_of_not_ge ha),hz (L+1) (by dsimp [L]; rw [abs_of_nonneg (by linarith)]; linarith),dist_self]
      exact hε.le

/-- A finite sum of nonnegative localized test profiles at arbitrary centers. -/
def translatedProfile {m : ℕ} (v : Fin m → ℝ → ℝ) (a : Fin m → ℝ) (x : ℝ) :=
  ∑ j, v j (x-a j)

theorem translatedProfile_smooth {m : ℕ} {v : Fin m → ℝ → ℝ}
    (hv : ∀ j, ContDiff ℝ 3 (v j)) (a : Fin m → ℝ) : ContDiff ℝ 3 (translatedProfile v a) :=
  ContDiff.sum fun j _ => (hv j).comp (contDiff_id.sub contDiff_const)

theorem translatedProfile_compact {m : ℕ} {v : Fin m → ℝ → ℝ}
    (hs : ∀ j, HasCompactSupport (v j)) (a : Fin m → ℝ) : HasCompactSupport (translatedProfile v a) := by
  have hj (j : Fin m) : HasCompactSupport (fun x => v j (x-a j)) := by
    rw [show (fun x => v j (x-a j)) = v j ∘ Homeomorph.addRight (-a j) by
      funext x; change v j (x-a j) = v j (x + -a j); rw [sub_eq_add_neg]]
    exact (hs j).comp_homeomorph _
  unfold translatedProfile
  simpa only [Finset.sum_fn] using
    (HasCompactSupport.finset_sum (s := univ) (f := fun j x => v j (x-a j)) (fun j _ => hj j))

theorem translatedProfile_second {m : ℕ} {v : Fin m → ℝ → ℝ}
    (hv : ∀ j, ContDiff ℝ 3 (v j)) (a : Fin m → ℝ) (x : ℝ) :
    iteratedDeriv 2 (translatedProfile v a) x = ∑ j, iteratedDeriv 2 (v j) (x-a j) := by
  unfold translatedProfile
  have hd (j : Fin m) : ContDiffAt ℝ 2 (fun x => v j (x-a j)) x :=
    ((hv j).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by norm_num)
  rw [iteratedDeriv_fun_sum (fun j _ => hd j)]
  simp only [iteratedDeriv_comp_sub_const]

private theorem quotient_error {p q u w B e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : |w| ≤ B) (h1 : |p-q| ≤ e) (h2 : |u-w| ≤ e) :
    |-u/(2*(1+p)) - -w/(2*(1+q))| ≤ e*(1+B) := by
  have hp' : 0 < 1+p := by linarith
  have hq' : 0 < 1+q := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  have hB : 0 ≤ B := (abs_nonneg _).trans hw
  have hden : 1 ≤ (1+p)*(1+q) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hfirst : |u-w|/(2*(1+p)) ≤ e := (div_le_iff₀ (by positivity)).mpr
    (h2.trans (by nlinarith [mul_nonneg he hp]))
  have hsecond : |w| * |p-q|/(2*((1+p)*(1+q))) ≤ B*e := (div_le_iff₀ (by positivity)).mpr
    ((mul_le_mul hw h1 (abs_nonneg _) hB).trans (by
      have h := mul_le_mul_of_nonneg_left hden (mul_nonneg hB he); nlinarith only [h,mul_nonneg hB he]))
  rw [show -u/(2*(1+p)) - -w/(2*(1+q)) =
    -(u-w)/(2*(1+p)) + w*(p-q)/(2*((1+p)*(1+q))) by field_simp; ring]
  apply (abs_add_le ..).trans
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2*(1+p)),abs_div,abs_mul,
    abs_of_pos (by positivity : 0 < 2*((1+p)*(1+q)))]
  linarith

/-- For every tolerance the number of translated generators needed on [-B,B]
grows at most polynomially in B, uniformly in all center positions. -/
theorem translated_generator_cover {m : ℕ} {v : Fin m → ℝ → ℝ} (hv : ∀ j, ContDiff ℝ 3 (v j))
    (hs : ∀ j, HasCompactSupport (v j)) (hp : ∀ j x, 0 ≤ v j x) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ B : ℝ, 0 ≤ B → ∃ J : Finset (Fin m → ℝ),
      (J.card:ℝ) ≤ D*(1+B)^m ∧ ∀ a : Fin m → ℝ, ∃ b ∈ J, ∀ x : ℝ, |x| ≤ B →
        |generatorPotential (fun y => 1+translatedProfile v a y) x -
         generatorPotential (fun y => 1+translatedProfile v b y) x| ≤ ε := by
  classical
  let g := fun j x => (v j x, iteratedDeriv 2 (v j) x)
  have h2 (j) : HasCompactSupport (iteratedDeriv 2 (v j)) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (hs j).deriv.deriv
  have hc (j) : Continuous (g j) := (hv j).continuous.prodMk ((hv j).continuous_iteratedDeriv 2 (by norm_num))
  have hk (j) : HasCompactSupport (g j) := by
    simpa only [HasCompactSupport,tsupport,g,Function.support_prodMk,closure_union] using (hs j).union (h2 j)
  choose M hM using fun j => (h2 j).exists_bound_of_continuous ((hv j).continuous_iteratedDeriv 2 (by norm_num))
  let K := ∑ j, M j
  have hK : 0 ≤ K := sum_nonneg fun j _ => (norm_nonneg _).trans (hM j 0)
  let η := ε/((m+1:ℝ)*(1+K))
  have hη : 0 < η := by dsimp [η]; positivity
  choose D hD hnet using fun j => translate_cover (hc j) (hk j) hη
  refine ⟨∏ j, D j,prod_nonneg (fun j _ => hD j),fun B hB => ?_⟩
  choose J hcard hcov using fun j => hnet j B hB
  refine ⟨Fintype.piFinset J,?_,fun a => ?_⟩
  · rw [Fintype.card_piFinset,Nat.cast_prod]
    exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hcard j)).trans_eq (by simp [prod_mul_distrib])
  · choose b hb hclose using fun j => hcov j (a j)
    refine ⟨b,Fintype.mem_piFinset.mpr hb,fun x hx => ?_⟩
    have hpair (j) := max_le_iff.mp (show max |v j (x-a j) - v j (x-b j)|
        |iteratedDeriv 2 (v j) (x-a j) - iteratedDeriv 2 (v j) (x-b j)| ≤ η by
      simpa only [g,Prod.dist_eq,Real.dist_eq] using hclose j x hx)
    have hsum {f l : Fin m → ℝ} (h : ∀ j, |f j - l j| ≤ η) :
        |∑ j, f j - ∑ j, l j| ≤ m*η := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => h j)).trans_eq (by simp [nsmul_eq_mul]))
    simp only [generatorPotential,iteratedDeriv_const_add (by decide : 0 < 2),translatedProfile_second hv]
    apply (quotient_error (sum_nonneg (fun j _ => hp j _)) (sum_nonneg (fun j _ => hp j _))
      ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => hM j (x-b j))))
      (hsum (fun j => (hpair j).1)) (hsum (fun j => (hpair j).2))).trans
    change (m:ℝ)*η*(1+K) ≤ ε
    have hid : ((m:ℝ)+1)*η*(1+K) = ε := by dsimp [η]; field_simp
    nlinarith [mul_nonneg hη.le (by linarith : 0 ≤ 1+K)]

end WXZ.BrownianModel
