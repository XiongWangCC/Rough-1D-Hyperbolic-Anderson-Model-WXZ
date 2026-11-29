import WXZ.OccupationRankLimits

/-! Partition the ranks by finite translated limits. A tuple in no common
component escapes every compact set of relative coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace WXZ.Occupation.RankLimits
variable {Q : ℕ → Rank → ℝ} (L : RankLimits Q)

def regular (u : Rank) : Prop := ∀ i,
  Tendsto (fun n => ((Q n u-Q n (L.anchor i) : ℝ) : EReal)) atTop (𝓝 (L.limit i u))

def finiteRanks (i : ℕ) : Set Rank := L.limit i ⁻¹' range ((↑) : ℝ → EReal)
def component (i : ℕ) : Set Rank := disjointed L.finiteRanks i
def position (i : ℕ) (u : Rank) : ℝ := (L.limit i u).toReal

theorem measurableSet_component (i : ℕ) : MeasurableSet (L.component i) :=
  MeasurableSet.disjointed (fun j => (L.monotone_limit j).measurable EReal.isOpenEmbedding_coe.isOpen_range.measurableSet) i

theorem measurable_position (i : ℕ) : Measurable (L.position i) :=
  measurable_ereal_toReal.comp (L.monotone_limit i).measurable

theorem disjoint_components : Pairwise (fun i j => Disjoint (L.component i) (L.component j)) :=
  disjoint_disjointed _

theorem tendsto_position {u i} (hu : L.regular u) (hi : u ∈ L.finiteRanks i) :
    Tendsto (fun n => Q n u-Q n (L.anchor i)) atTop (𝓝 (L.position i u)) := by
  obtain ⟨z,hz⟩ := hi
  have ht := hu i
  rw [← hz] at ht
  simpa only [position,← hz,EReal.toReal_coe] using EReal.tendsto_coe.mp ht

private theorem mem_of_tendsto {u i z} (hu : L.regular u)
    (ht : Tendsto (fun n => Q n u-Q n (L.anchor i)) atTop (𝓝 z)) : u ∈ L.finiteRanks i :=
  ⟨z,tendsto_nhds_unique (EReal.tendsto_coe.mpr ht) (hu i)⟩

private theorem transfer_finite {u v i j} (hu : L.regular u) (hv : L.regular v)
    (hui : u ∈ L.finiteRanks i) (hvi : v ∈ L.finiteRanks i) (huj : u ∈ L.finiteRanks j) :
    v ∈ L.finiteRanks j := by
  apply L.mem_of_tendsto hv
  exact (((L.tendsto_position hv hvi).sub (L.tendsto_position hu hui)).add
    (L.tendsto_position hu huj)).congr (fun n => by ring)

private theorem common_component {k : ℕ} (u : Fin (k+2) → Rank)
    (hu : ∀ l, L.regular (u l)) {j} (hj : ∀ l, u l ∈ L.finiteRanks j) :
    ∃ i, ∀ l, u l ∈ L.component i := by
  classical
  have hex : ∃ i, u 0 ∈ L.finiteRanks i := ⟨j,hj 0⟩
  refine ⟨Nat.find hex,fun l => ?_⟩
  rw [component,disjointed_eq_inter_compl]
  refine ⟨L.transfer_finite (hu 0) (hu l) (hj 0) (hj l) (Nat.find_spec hex),?_⟩
  simp only [mem_iInter,mem_compl_iff]
  intro i hi hh
  exact Nat.find_min hex hi (L.transfer_finite (hu l) (hu 0) (hj l) (hj 0) hh)

def relative {k : ℕ} (n : ℕ) (u : Fin (k+2) → Rank) (j : Fin (k+1)) : ℝ :=
  Q n (u 0)-Q n (u j.succ)

private theorem anchor_between {u v : Rank} (hne : u ≠ v) :
    ∃ j, (u ≤ L.anchor j ∧ L.anchor j ≤ v) ∨ (v ≤ L.anchor j ∧ L.anchor j ≤ u) := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨j,hj⟩ := L.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)
    exact ⟨j,.inl ⟨hj.1.le,hj.2.le⟩⟩
  · obtain ⟨j,hj⟩ := L.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)
    exact ⟨j,.inr ⟨hj.1.le,hj.2.le⟩⟩

private theorem finite_of_frequent_bound {u i} (hu : L.regular u) (B : ℝ)
    (hb : ∃ᶠ n in atTop, |Q n u-Q n (L.anchor i)| ≤ B) : u ∈ L.finiteRanks i := by
  have h : L.limit i u ∈ Icc ((-B : ℝ) : EReal) (B : EReal) :=
    isClosed_Icc.mem_of_frequently_of_tendsto (hb.mono fun n hn =>
      ⟨EReal.coe_le_coe_iff.mpr (abs_le.mp hn).1,EReal.coe_le_coe_iff.mpr (abs_le.mp hn).2⟩) (hu i)
  exact ⟨_,EReal.coe_toReal (h.2.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le h.1).ne'⟩

theorem escape_of_no_common_component (hm : ∀ n, Monotone (Q n)) {k : ℕ}
    (u : Fin (k+2) → Rank) (hu : ∀ l, L.regular (u l)) (hne : u 0 ≠ u (0 : Fin (k+1)).succ)
    (hoff : ¬∃ i, ∀ l, u l ∈ L.component i) :
    Tendsto (fun n => relative (Q := Q) n u) atTop (cocompact _) := by
  obtain ⟨i,hi⟩ := L.anchor_between hne
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  by_contra hh
  have hf : ∃ᶠ n in atTop, relative (Q := Q) n u ∈ K := hh
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  apply hoff (L.common_component u hu (j := i) (fun l => ?_))
  apply L.finite_of_frequent_bound (hu l) (2*R)
  refine hf.mono fun n hn => ?_
  have hr (j : Fin (k+1)) : |Q n (u 0)-Q n (u j.succ)| ≤ R :=
    (norm_le_pi_norm (relative (Q := Q) n u) j).trans (hbound _ hn)
  have hall : ∀ l : Fin (k+2), |Q n (u 0)-Q n (u l)| ≤ R :=
    Fin.cases (by simpa using hR.le) hr
  obtain ⟨hl,hl'⟩ := abs_le.mp (hall l)
  obtain ⟨h0,h0'⟩ := abs_le.mp (hr 0)
  rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact abs_le.mpr
    ⟨by linarith [hm n h₁,hm n h₂],by linarith [hm n h₁,hm n h₂]⟩

end WXZ.Occupation.RankLimits
