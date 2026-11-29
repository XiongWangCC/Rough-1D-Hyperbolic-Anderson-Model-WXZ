import WXZ.ConnectedGraphCoordinate
/-! Disconnected graph moments factor over cuts. Agreement on connected
relative coordinates thus controls every finite collection of edge tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace WXZ.Occupation.TestGraph

variable {V E X : Type*}

def edgeProduct [Fintype E] (G : TestGraph V E) (K : LocalTest → X → X → ℝ) (x : V → X) : ℝ :=
  ∏ e, K (G.test e) (x (G.src e)) (x (G.dst e))

def moment [Fintype V] [Fintype E] [MeasurableSpace X] (G : TestGraph V E)
    (K : LocalTest → X → X → ℝ) (η : Measure X) :=
  ∫ x, G.edgeProduct K x ∂Measure.pi (fun _ : V => η)

def realEdge (f : LocalTest) (a b : ℝ) := f (a-b)

def restrict (G : TestGraph V E) (S : V → Prop) (hs : ∀ e, S (G.src e) ↔ S (G.dst e)) :
    TestGraph (Subtype S) {e // S (G.src e)} where
  src e := ⟨_,e.property⟩
  dst e := ⟨_,(hs _).mp e.property⟩
  test e := G.test e

theorem moment_split [Fintype V] [Fintype E] [MeasurableSpace X] (G : TestGraph V E)
    (S : V → Prop) [DecidablePred S] (hs : ∀ e, S (G.src e) ↔ S (G.dst e))
    (K : LocalTest → X → X → ℝ) (η : Measure X) [IsFiniteMeasure η] :
    G.moment K η = (G.restrict S hs).moment K η *
      (G.restrict (fun i => ¬ S i) (fun e => (hs e).not)).moment K η := by
  unfold moment
  rw [← integral_prod_mul,← (measurePreserving_piEquivPiSubtypeProd (fun _ : V => η) S).integral_comp']
  apply integral_congr_ae (.of_forall fun x => ?_)
  exact (Fintype.prod_subtype_mul_prod_subtype (fun e => S (G.src e))
    (fun e => K (G.test e) (x (G.src e)) (x (G.dst e)))).symm

/-- A statistic simultaneously has the correct value for each real probability
and for the comparison law at the represented point. -/
def HasMomentCoordinate {X : Type*} [MeasurableSpace X] (p : CoordinateClosure)
    (K : LocalTest → X → X → ℝ) (η : Measure X) {V E : Type} [Fintype V] [Fintype E]
    (G : TestGraph V E) := ∃ F : C(CoordinateClosure,ℝ),
      (∀ ν : ProbabilityMeasure ℝ, F (occupationPoint ν) = G.moment realEdge ν) ∧ F p = G.moment K η

/-- For a comparison law it suffices to evaluate connected graphs containing
at least two vertices. Isolated vertices integrate to one under both laws. -/
theorem all_graph_moments_of_connected {X : Type*} [MeasurableSpace X] (p : CoordinateClosure)
    (K : LocalTest → X → X → ℝ) (η : Measure X) [IsProbabilityMeasure η]
    (hconnected : ∀ {V E : Type} [Fintype V] [Fintype E] (G : TestGraph V E),
      (∀ e, G.src e ≠ G.dst e) → 2 ≤ Fintype.card V → (∀ i j, G.Linked i j) →
      HasMomentCoordinate p K η G)
    {V E : Type} [Fintype V] [Fintype E] (G : TestGraph V E) (hloop : ∀ e, G.src e ≠ G.dst e) :
    HasMomentCoordinate p K η G := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    by_cases h2 : 2 ≤ Fintype.card V
    · by_cases hc : ∀ i j, G.Linked i j
      · exact hconnected G hloop h2 hc
      push Not at hc
      obtain ⟨i,j,hij⟩ := hc
      let S := G.Linked i
      have hs (e) : S (G.src e) ↔ S (G.dst e) :=
        ⟨fun h => .trans _ _ _ h (G.linked_edge e),fun h => .trans _ _ _ h (.symm _ _ (G.linked_edge e))⟩
      have hL := ih _ ((Fintype.card_subtype_lt (p := S) hij).trans_eq hn)
        (G.restrict S hs) (fun e h => hloop e.val (congrArg Subtype.val h)) rfl
      have hR := ih _ ((Fintype.card_subtype_lt (p := fun a => ¬S a) (x := i)
        (not_not.mpr (.refl i))).trans_eq hn)
        (G.restrict (fun a => ¬S a) (fun e => (hs e).not)) (fun e h => hloop e.val (congrArg Subtype.val h)) rfl
      obtain ⟨L,hL,hpL⟩ := hL
      obtain ⟨R,hR,hpR⟩ := hR
      exact ⟨L*R,fun ν => by rw [ContinuousMap.mul_apply,hL,hR,G.moment_split S hs],
        by rw [ContinuousMap.mul_apply,hpL,hpR,G.moment_split S hs]⟩
    · have hss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let : IsEmpty E := ⟨fun e => hloop e (hss.elim ..)⟩
      exact ⟨1,fun ν => by simp [moment,edgeProduct],by simp [moment,edgeProduct]⟩

end WXZ.Occupation.TestGraph
