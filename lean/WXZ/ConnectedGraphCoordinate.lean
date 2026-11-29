import WXZ.PolynomialAnchorTests

/-! Products of compact tests on edges of a finite graph. Connectivity bounds
every sample relative to a root, making the product a single relative coordinate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ZeroAtInfty
namespace WXZ.Occupation

/-- Edges are indexed so that repeated tests and their orientations are retained. -/
structure TestGraph (V E : Type*) where
  src : E → V
  dst : E → V
  test : E → LocalTest

namespace TestGraph
variable {V E : Type*} (G : TestGraph V E)

def Linked (i j : V) := Relation.EqvGen (fun a b => ∃ e, G.src e = a ∧ G.dst e = b) i j

theorem linked_edge (e : E) : G.Linked (G.src e) (G.dst e) :=
  .rel _ _ ⟨e,rfl,rfl⟩

def value [Fintype E] (x : V → ℝ) : ℝ := ∏ e, G.test e (x (G.src e)-x (G.dst e))

theorem continuous_value [Fintype E] : Continuous G.value :=
  continuous_finsetProd _ fun e _ => (G.test e).continuous.comp ((continuous_apply _).sub (continuous_apply _))

theorem value_translate [Fintype E] (x : V → ℝ) (t : ℝ) :
    G.value (fun i => x i-t) = G.value x := by
  unfold value
  congr 1; funext e; congr 1; ring

/-- The bound depends on the graph and its edge tests, uniformly over every
configuration on which the product is nonzero. -/
theorem linked_distance_bound [Fintype E] {i j : V} (hij : G.Linked i j) :
    ∃ B : ℝ, ∀ x : V → ℝ, G.value x ≠ 0 → |x i-x j| ≤ B := by
  induction hij with
  | rel a b h =>
    obtain ⟨e,rfl,rfl⟩ := h
    obtain ⟨B,_,hB⟩ := (G.test e).hasCompactSupport.isBounded.exists_pos_norm_le
    exact ⟨B,fun x hx => hB _ (subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx e (Finset.mem_univ _)))⟩
  | refl i => exact ⟨0,by simp⟩
  | symm a b _ ih =>
    obtain ⟨B,hB⟩ := ih
    exact ⟨B,fun x hx => (abs_sub_comm ..).trans_le (hB x hx)⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := ih'
    exact ⟨B+C,fun x hx => (abs_sub_le _ (x b) _).trans (add_le_add (hB x hx) (hC x hx))⟩

private def rooted {n : ℕ} (e : Fin (n+2) ≃ V) (z : Fin (n+1) → ℝ) : V → ℝ :=
  fun i => Fin.cases 0 (fun k => -z k) (e.symm i)

private theorem rooted_continuous {n : ℕ} (e : Fin (n+2) ≃ V) : Continuous (rooted e) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : Fin (n+1) → ℝ => Fin.cases (motive := fun _ => ℝ) 0 (fun k => -z k) (e.symm i))
  generalize e.symm i = t
  exact Fin.cases continuous_const (fun j => (continuous_apply j).neg) t

theorem rooted_compact [Fintype E] {n : ℕ} (e : Fin (n+2) ≃ V)
    (hc : ∀ i, G.Linked (e 0) i) : HasCompactSupport (fun z => G.value (rooted e z)) := by
  choose B hB using fun j : Fin (n+1) => G.linked_distance_bound (hc (e j.succ))
  apply HasCompactSupport.intro (isCompact_univ_pi (fun j => isCompact_Icc (a := -B j) (b := B j)))
  intro z hz
  by_contra hn
  apply hz
  intro j _
  simpa [rooted] using abs_le.mp (hB j (rooted e z) hn)

def coordinate [Fintype E] {n : ℕ} (e : Fin (n+2) ≃ V) (hc : ∀ i, G.Linked (e 0) i) : RelativeTest :=
  ⟨n,⟨⟨_,G.continuous_value.comp (rooted_continuous e)⟩,(G.rooted_compact e hc).is_zero_at_infty⟩⟩

theorem coordinate_integral [Fintype V] [Fintype E] {n : ℕ} (e : Fin (n+2) ≃ V)
    (hc : ∀ i, G.Linked (e 0) i) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    testIntegral (G.coordinate e hc) μ = ∫ x, G.value x ∂Measure.pi (fun _ : V => μ) := by
  let T := MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) e
  change (∫ x : Fin (n+2) → ℝ, G.value (rooted e (fun k => x 0-x k.succ)) ∂Measure.pi (fun _ => μ)) = _
  rw [← (measurePreserving_piCongrLeft (fun _ : V => μ) e).integral_comp' G.value]
  apply integral_congr_ae (.of_forall fun x => ?_)
  change G.value (rooted e (fun k => x 0-x k.succ)) = G.value (T x)
  rw [← G.value_translate (T x) (x 0)]
  congr 1; funext i
  obtain ⟨t,rfl⟩ := e.surjective i
  change Fin.cases 0 (fun k => -(x 0-x k.succ)) (e.symm (e t)) = _ - x 0
  simp only [Equiv.symm_apply_apply]
  have he : (T x) (e t) = x t := by change Equiv.piCongrLeft (fun _ : V => ℝ) e x (e t) = x t; rw [Equiv.piCongrLeft_apply_apply]
  rw [he]
  exact Fin.cases (by change 0 = x 0-x 0; ring) (fun k => by change -(x 0-x k.succ) = x k.succ-x 0; ring) t

end TestGraph
end WXZ.Occupation
