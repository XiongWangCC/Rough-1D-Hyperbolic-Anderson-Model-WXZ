import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-! Group the adjacent pairs in an expanded product by their chosen endpoint.
The missing coordinate preceding the first vertex can be bounded by a second
copy of the first vertex when applying the inequality for nonnegative weights. -/

open Finset
open scoped BigOperators

namespace WXZ.FrequencySheets

def predecessor {n : ℕ} (j : Fin n) : Fin n :=
  ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩

def destination {n : ℕ} (s : Finset (Fin n)) (j : Fin n) : Fin n :=
  if j ∈ s then j else predecessor j

def multiplicity {n : ℕ} (s : Finset (Fin n)) (k : Fin n) : ℕ :=
  (univ.filter (fun j => destination s j = k)).card

theorem multiplicity_le_two {n : ℕ} (s : Finset (Fin n)) (k : Fin n) :
    multiplicity s k ≤ 2 := by
  apply le_trans _ (Finset.card_le_two (a := k.val) (b := k.val + 1))
  apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  change j.val ∈ ({k.val, k.val + 1} : Finset ℕ)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hsel : j ∈ s
  · exact Or.inl (congrArg Fin.val (by simpa [destination, hsel] using h : j = k))
  · have hv := congrArg Fin.val h
    simp [destination, hsel, predecessor] at hv
    omega

theorem multiplicity_sum {n : ℕ} (s : Finset (Fin n)) : ∑ k, multiplicity s k = n := by
  simpa only [multiplicity, card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (f := destination s) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)).symm

/-- Algebraic expansion before applying the scalar resolvent bound. -/
theorem expand {R : Type*} [CommSemiring R] {n : ℕ} (v : Fin n → R) :
    ∏ j, (v j + v (predecessor j)) =
      ∑ s : Finset (Fin n), ∏ k, v k ^ multiplicity s k := by
  classical
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  have grouped := Finset.prod_fiberwise' (univ : Finset (Fin n)) (destination s) v
  simp only [Finset.prod_const] at grouped
  change _ = ∏ k, v k ^ (univ.filter (fun j => destination s j = k)).card
  rw [grouped]
  simp only [destination, apply_ite v]
  rw [Finset.prod_ite]
  congr 1 <;> apply Finset.prod_congr _ (fun _ _ => rfl) <;> ext <;> simp

end WXZ.FrequencySheets
