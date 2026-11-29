import WXZ.OccupationQuantiles
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Simultaneous Helly selection for translated quantiles. The same subsequence
gives almost-everywhere limits for all countably many rank anchors. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
namespace WXZ.Occupation

instance rankNullSingletons : NullSingletonClass (volume : Measure Rank) := by
  constructor
  intro u
  rw [← volume_image_subtype_coe measurableSet_Ioo,image_singleton,measure_singleton]

private theorem right_anchor {d : ℕ → Rank} (hd : DenseRange d) (u : Rank)
    {U : Set Rank} (hU : U ∈ 𝓝 u) : ∃ j, u < d j ∧ d j ∈ U := by
  obtain ⟨V,hVU,hV,hu⟩ := mem_nhds_iff.mp hU
  have hne : (V ∩ Ioi u).Nonempty := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hu)) self_mem_nhdsWithin :
      V ∩ Ioi u ∈ 𝓝[>] u)
  obtain ⟨j,hj⟩ := hd.exists_mem_open (hV.inter isOpen_Ioi) hne
  exact ⟨j,hj.2,hVU hj.1⟩

private theorem helly_of_dense_limits {d : ℕ → Rank} (hd : DenseRange d)
    (v : ℕ → Rank → EReal) (hm : ∀ n, Monotone (v n))
    (hv : ∀ j, ∃ c, Tendsto (fun n => v n (d j)) atTop (𝓝 c)) :
    ∃ F : Rank → EReal, Monotone F ∧ ∀ᵐ u, Tendsto (fun n => v n u) atTop (𝓝 (F u)) := by
  let F := fun u => liminf (fun n => v n u) atTop
  have hF : Monotone F := fun _ _ h => liminf_le_liminf (.of_forall fun n => hm n h)
  refine ⟨F,hF,?_⟩
  filter_upwards [hF.countable_not_continuousAt.ae_notMem (volume : Measure Rank)] with u hu
  have hc : ContinuousAt F u := not_not.mp hu
  apply tendsto_order.mpr
  constructor
  · intro a ha; exact eventually_lt_of_lt_liminf ha
  · intro b hb
    obtain ⟨j,huj,hjb⟩ := right_anchor hd u (hc (Iio_mem_nhds hb))
    obtain ⟨c,hc'⟩ := hv j
    have he : F (d j) = c := hc'.liminf_eq
    exact (hc'.eventually_lt_const (show c < b from he ▸ hjb)).mono
      (fun n hn => (hm n huj.le).trans_lt hn)

structure RankLimits (Q : ℕ → Rank → ℝ) where
  anchor : ℕ → Rank
  dense : DenseRange anchor
  limit : ℕ → Rank → EReal
  monotone_limit : ∀ j, Monotone (limit j)
  convergence : ∀ᵐ u, ∀ j,
    Tendsto (fun n => ((Q n u-Q n (anchor j) : ℝ) : EReal)) atTop (𝓝 (limit j u))

theorem exists_rankLimits (Q : ℕ → Rank → ℝ) (hm : ∀ n, Monotone (Q n)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Nonempty (RankLimits (fun n => Q (k n))) := by
  let : Nonempty Rank := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  let d := denseSeq Rank
  have hd : DenseRange d := denseRange_denseSeq _
  let v := fun n (i : ℕ × ℕ) => ((Q n (d i.2)-Q n (d i.1) : ℝ) : EReal)
  obtain ⟨c,k,hk,ht⟩ := CompactSpace.tendsto_subseq v
  have h (i j : ℕ) := (tendsto_pi_nhds.mp ht) (i,j)
  have hrow (i : ℕ) := helly_of_dense_limits hd
    (fun n u => ((Q (k n) u-Q (k n) (d i) : ℝ) : EReal))
    (fun n _ _ huv => EReal.coe_le_coe_iff.mpr (sub_le_sub_right (hm _ huv) _))
    (fun j => ⟨c (i,j),h i j⟩)
  choose F hF hconv using hrow
  exact ⟨k,hk,⟨⟨d,hd,F,hF,ae_all_iff.mpr hconv⟩⟩⟩

end WXZ.Occupation
