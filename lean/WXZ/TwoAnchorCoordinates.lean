import WXZ.OccupationFamilyWitness

/-! Mixed moments of two local tests with a compact cutoff on anchor separation.
The zeroth powers retain the two independently sampled anchors. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ZeroAtInfty NNReal ENNReal
namespace WXZ.Occupation

def joinedKernel (h f g : ℝ → ℝ) (n m : ℕ) (z : Fin (n+m+1) → ℝ) : ℝ :=
  h (z 0) * (∏ j : Fin n, f (z (j.castAdd m).succ)) *
    ∏ j : Fin m, g (z (j.natAdd n).succ - z 0)

theorem joinedKernel_continuous {h f g : ℝ → ℝ} (hh : Continuous h) (hf : Continuous f)
    (hg : Continuous g) (n m : ℕ) : Continuous (joinedKernel h f g n m) :=
  ((hh.comp (continuous_apply 0)).mul (continuous_finsetProd _ (fun _ _ => hf.comp
    (continuous_apply _)))).mul (continuous_finsetProd _ fun _ _ =>
      hg.comp ((continuous_apply _).sub (continuous_apply 0)))

theorem joinedKernel_compact {h f g : ℝ → ℝ} (hh : HasCompactSupport h) (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (n m : ℕ) : HasCompactSupport (joinedKernel h f g n m) := by
  classical
  obtain ⟨A,hA,ha⟩ := hh.isBounded.exists_pos_norm_le
  obtain ⟨B,hB,hb⟩ := hf.isBounded.exists_pos_norm_le
  obtain ⟨C,hC,hc⟩ := hg.isBounded.exists_pos_norm_le
  let R := A+B+C
  apply HasCompactSupport.intro (isCompact_univ_pi (fun _ : Fin (n+m+1) => isCompact_Icc (a := -R) (b := R)))
  intro z hz
  by_contra hn
  have hn' := mul_ne_zero_iff.mp (show h (z 0) * (∏ j : Fin n, f (z (j.castAdd m).succ)) *
    (∏ j : Fin m, g (z (j.natAdd n).succ - z 0)) ≠ 0 from hn)
  have h0 := ha _ (subset_tsupport _ (mul_ne_zero_iff.mp hn'.1).1)
  rw [Real.norm_eq_abs,abs_le] at h0
  apply hz
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · dsimp [R]; exact ⟨by linarith [h0.1],by linarith [h0.2]⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · have hk := hb _ (subset_tsupport _ (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn'.1).2 k (Finset.mem_univ _)))
      rw [Real.norm_eq_abs,abs_le] at hk
      dsimp [R]; exact ⟨by linarith [hk.1],by linarith [hk.2]⟩
    · have hk := hc _ (subset_tsupport _ (Finset.prod_ne_zero_iff.mp hn'.2 k (Finset.mem_univ _)))
      rw [Real.norm_eq_abs,abs_le] at hk
      dsimp [R]; exact ⟨by linarith [hk.1,h0.1],by linarith [hk.2,h0.2]⟩

def joinedTest {h f g : ℝ → ℝ} (hh : Continuous h) (hs : HasCompactSupport h)
    (hf : Continuous f) (fs : HasCompactSupport f) (hg : Continuous g) (gs : HasCompactSupport g)
    (n m : ℕ) : RelativeTest :=
  ⟨n+m,⟨⟨_,joinedKernel_continuous hh hf hg n m⟩,(joinedKernel_compact hs fs gs n m).is_zero_at_infty⟩⟩

/-- Extract the first variable of a bounded continuous finite product integral. -/
private theorem split_first {k : ℕ} (μ : ProbabilityMeasure ℝ) {F : (Fin (k+1) → ℝ) → ℝ}
    (hc : Continuous F) {M : ℝ} (hb : ∀ x, ‖F x‖ ≤ M) :
    (∫ x, F x ∂Measure.pi (fun _ => (μ : Measure ℝ))) =
      ∫ a, ∫ t : Fin k → ℝ, F (Fin.cons a t) ∂Measure.pi (fun _ => (μ : Measure ℝ)) ∂(μ : Measure ℝ) := by
  let G := fun z : ℝ × (Fin k → ℝ) => F (Fin.cons z.1 z.2)
  have hG : Continuous G := hc.comp (continuous_pi fun i => Fin.cases continuous_fst
    (fun j => (continuous_apply j).comp continuous_snd) i)
  have hi : Integrable G ((μ : Measure ℝ).prod (Measure.pi (fun _ => (μ : Measure ℝ)))) :=
    (integrable_const M).mono' hG.aestronglyMeasurable (.of_forall fun z => hb _)
  calc
    _ = ∫ z, G z ∂(μ : Measure ℝ).prod (Measure.pi (fun _ => (μ : Measure ℝ))) := by
      convert (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => (μ : Measure ℝ)) 0).integral_comp' G using 2
      funext x
      change F x = F (Fin.cons (x 0) (fun j => x (Fin.succAbove 0 j)))
      simp [Fin.zero_succAbove]
      congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
    _ = _ := integral_prod G hi

/-- The joined coordinate is the cutoff mixed moment of the two anchored values
under a pair of independently sampled centers. -/
theorem joinedTest_integral {h f g : ℝ → ℝ} (hh : Continuous h) (hs : HasCompactSupport h)
    (hf : Continuous f) (fs : HasCompactSupport f) (hg : Continuous g) (gs : HasCompactSupport g)
    (n m : ℕ) (μ : ProbabilityMeasure ℝ) :
    testIntegral (joinedTest hh hs hf fs hg gs n m) μ =
      ∫ a, ∫ b, h (a-b)*anchorValue f μ a ^ n * anchorValue g μ b ^ m
        ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) := by
  let q := joinedTest hh hs hf fs hg gs n m
  let F := fun x : Fin (n+m+2) → ℝ => joinedKernel h f g n m (fun j => x 0 - x j.succ)
  have hF : Continuous F := (joinedKernel_continuous hh hf hg n m).comp (continuous_pi
    (fun j => (continuous_apply 0).sub (continuous_apply j.succ)))
  have hb (x) : ‖F x‖ ≤ ‖q.2.toBCF‖ := q.2.toBCF.norm_coe_le_norm (fun j => x 0 - x j.succ)
  change (∫ x, F x ∂Measure.pi (fun _ => (μ : Measure ℝ))) = _
  rw [split_first μ hF hb]
  apply integral_congr_ae
  filter_upwards with a
  have hc : Continuous (fun t : Fin (n+m+1) → ℝ => F (Fin.cons a t)) :=
    hF.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i)
  rw [split_first μ hc (fun t => hb _)]
  apply integral_congr_ae
  filter_upwards with b
  let v := fun j : Fin (n+m) => Fin.addCases (motive := fun _ => ℝ → ℝ)
    (fun _ x => f (a-x)) (fun _ x => g (b-x)) j
  have he (x : Fin (n+m) → ℝ) : F (Fin.cons a (Fin.cons b x)) = h (a-b) * ∏ j, v j (x j) := by
    simp [F,joinedKernel,Fin.prod_univ_add,v,Fin.cons_zero,Fin.cons_succ,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,integral_fin_nat_prod_eq_prod v,Fin.prod_univ_add]
  simp [v,anchorValue,mul_assoc]

end WXZ.Occupation
