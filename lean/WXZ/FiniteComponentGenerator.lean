import WXZ.FiniteComponentSelection
import WXZ.FiniteDirichletRecovery
import WXZ.TwoComponentGenerator

/-! Unconditional transfer of local tests for every finite positive-mass
subfamily in a represented orbit decomposition. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WXZ.Occupation
open BrownianModel

theorem HasLocalGenerator.mono {p : CoordinateClosure} {b c : ℝ}
    (h : HasLocalGenerator p b) (hc : c ≤ b) : HasLocalGenerator p c := by
  obtain ⟨U,ho,hu,k,v,hv,hs,hp,hall⟩ := h
  refine ⟨U,ho,hu,k,v,hv,hs,hp,fun ν hν => ?_⟩
  obtain ⟨a,ha⟩ := hall ν hν
  exact ⟨a,hc.trans ha⟩

private theorem disjoint_center_supports {n : ℕ} {v : Fin n → ℝ → ℝ} (B y : Fin n → ℝ)
    (hB : ∀ i c x, x ∈ tsupport (fun t => v i (t-c)) → |x-c| ≤ B i)
    {a : Fin n → ℝ} (hsep : ∀ i j, i ≠ j → 2*(∑ k, (|B k|+|y k|)) < |a i-a j|) :
    ∀ i j, i ≠ j → Disjoint (tsupport (fun x => v i (x-(a i-y i)))) (tsupport (fun x => v j (x-(a j-y j)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hb (k) (hx : x ∈ tsupport (fun t => v k (t-(a k-y k)))) :
      |a k-x| ≤ ∑ t, (|B t|+|y t|) := by
    calc
      _ = |-(x-(a k-y k))+y k| := by congr 1; ring
      _ ≤ |-(x-(a k-y k))|+|y k| := abs_add_le ..
      _ ≤ |B k|+|y k| := by rw [abs_neg]; exact add_le_add_left ((hB _ _ _ hx).trans (le_abs_self _)) _
      _ ≤ _ := Finset.single_le_sum (fun t _ => add_nonneg (abs_nonneg (B t)) (abs_nonneg (y t))) (Finset.mem_univ k)
  have h := abs_sub_le (a i) x (a j)
  rw [abs_sub_comm x (a j)] at h
  linarith [hb i hi,hb j hj,hsep i j hij]

theorem finite_component_transfer : FiniteComponentTransfer := by
  classical
  intro ι _ p m μ hm h1 hr J b hpos hgen z hz
  let e : Fin J.card ≃ J := J.equivFin.symm
  let l : Fin J.card ↪ ι := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hl (i) : 0 < m (l i) := hpos _ (e i).property
  choose v hv hs hp hint using fun i => single_test_of_witness (hgen (l i) (e i).property)
  choose y hy using fun i : Fin J.card => (show ∃ a, a ∈ (μ (l i) : Measure ℝ).support by
    obtain ⟨a,_,ha⟩ := (μ (l i) : Measure ℝ).nonempty_inter_support_of_pos (s := univ) (by simp)
    exact ⟨a,ha⟩)
  choose f hf using fun i => generator_anchor (hv i) (hs i) (hp i) (y i)
  choose B hB using fun i => support_radius (hs i)
  let total := ∑ j ∈ J, (m j:ℝ)*b j
  let δ := (total-z)/((J.card:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hz) (by positivity)
  let level := fun i => (m (l i):ℝ)*b (l i)-δ
  have hlevel (i) : level i < (m (l i):ℝ)*anchorValue (f i) (μ (l i)) (y i) := by
    rw [hf]; simp only [sub_self,sub_zero]
    exact (sub_lt_self _ hδ).trans_le (mul_le_mul_of_nonneg_left (hint i) (m _).coe_nonneg)
  obtain ⟨U,ho,hu,hall⟩ := finite_component_anchors hr hm h1 l hl f y level hy hlevel (2*∑ i, (|B i|+|y i|))
  have H : HasLocalGenerator p (∑ i, level i) := by
    apply localGenerator_of_joint_centers ho hu hv hs hp level
    intro ν hν
    obtain ⟨a,hsep,ha⟩ := hall ν hν
    exact ⟨fun i => a i-y i,disjoint_center_supports B y hB hsep,fun i => (ha i).le.trans_eq (hf i ν (a i))⟩
  have he : (∑ i, (m (l i):ℝ)*b (l i)) = total := by
    exact (e.sum_comp (fun j : J => (m j.val:ℝ)*b j.val)).trans (Finset.sum_coe_sort J (fun j => (m j:ℝ)*b j))
  have hδeq : δ*((J.card:ℝ)+1) = total-z := div_mul_cancel₀ _ (by positivity)
  apply H.mono
  simp only [level,Finset.sum_sub_distrib,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem joint_recovery_of_single (hs : SingleOrbitDirichletRecovery) : JointFamilyDirichletRecovery :=
  joint_recovery_of_finite hs finite_component_transfer

end WXZ.Occupation

namespace WXZ.BrownianModel
/-- Finite selection and countable summation have been discharged. The two
remaining deterministic inputs concern decomposition and single-orbit cost. -/
theorem momentTheoremFor_of_single_recovery {H : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : SpatialGaussianField H P)
    (hr : Occupation.HasOrbitDecompositions) (hs : Occupation.SingleOrbitDirichletRecovery) : MomentTheoremFor W :=
  momentTheoremFor_of_finite_recovery W hr hs Occupation.finite_component_transfer
end WXZ.BrownianModel
