import Std

/-! Integer multiplicities in the adjacent-frequency expansion in WXZ,
eq. (def_A-n) and the proof following (inner1). The first factor has to
use the first vertex since the zero-th frequency is zero. Each remaining
edge contributes a unit to exactly one of its two ends. -/

namespace WXZ.FrequencyPowers

/-- At the current vertex, `incoming` counts the previous edge's contribution.
A true choice assigns the next edge to the current vertex, a false one to the next. -/
def counts (incoming : Nat) : List Bool → List Nat
  | [] => [incoming]
  | true :: rest => (incoming + 1) :: counts 0 rest
  | false :: rest => incoming :: counts 1 rest

theorem counts_length (incoming : Nat) (choices : List Bool) :
    (counts incoming choices).length = choices.length + 1 := by
  induction choices generalizing incoming with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [counts, ih]

theorem counts_sum (incoming : Nat) (choices : List Bool) :
    (counts incoming choices).sum = incoming + choices.length := by
  induction choices generalizing incoming with
  | nil => simp [counts]
  | cons b rest ih => cases b <;> simp [counts, ih] <;> omega

theorem count_le_two (incoming : Nat) (hin : incoming ≤ 1) (choices : List Bool) :
    ∀ k ∈ counts incoming choices, k ≤ 2 := by
  induction choices generalizing incoming with
  | nil => simp [counts]; omega
  | cons b rest ih =>
    cases b <;> intro k hk <;> simp only [counts, List.mem_cons] at hk
    · rcases hk with rfl | h
      · omega
      · exact ih 1 (by decide) k h
    · rcases hk with rfl | h
      · omega
      · exact ih 0 (by decide) k h

/-- Every surviving monomial of order n has n units of frequency power,
with multiplicity at most two at every frequency. Here n = 1 + choices.length. -/
theorem admissible_counts (choices : List Bool) :
    (counts 1 choices).length = choices.length + 1 ∧
    (counts 1 choices).sum = choices.length + 1 ∧
    ∀ k ∈ counts 1 choices, k ≤ 2 := by
  exact ⟨counts_length .., (counts_sum ..).trans (Nat.add_comm ..),
    count_le_two 1 (by decide) choices⟩

end WXZ.FrequencyPowers
