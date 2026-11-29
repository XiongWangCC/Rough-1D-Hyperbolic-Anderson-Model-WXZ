import WXZ.PotentialSpectralValue

/-! Maximizing sequences on the normalized weak Sobolev domain of the potential. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace WXZ

/-- An essentially bounded measurable potential admits a maximizing sequence of unit profiles
with a common bound on the norms of their derivatives. -/
theorem exists_potential_maximizing_sequence {V : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable V volume) (hM : ∀ᵐ x ∂volume, |V x| ≤ M) :
    ∃ (u : ℕ → UnitProfile) (C : ℝ), (∀ n, ‖(u n).dg‖ ≤ C) ∧
      Monotone (fun n => potentialProfileValue V (u n)) ∧
      Tendsto (fun n => potentialProfileValue V (u n)) atTop (𝓝 (potentialSpectralValue V)) := by
  have hn : (range (potentialProfileValue V)).Nonempty := ⟨_, mem_range_self unitProfile_nonempty.some⟩
  obtain ⟨a, ha, ht, hv⟩ := exists_seq_tendsto_sSup hn
    ⟨_, (potentialSpectralValue_isLUB hm hM).1⟩
  choose u hu using hv
  refine ⟨u, M - a 0 + 1, ?_, ?_, ?_⟩
  · intro n
    have h := integral_mono_ae ((u n).integrable_potential_sq hm hM)
      (((Lp.memLp (u n).g).integrable_sq).const_mul M) (by
        filter_upwards [hM] with x hx
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (sq_nonneg _))
    rw [integral_const_mul, (u n).integral_sq_eq_one, mul_one] at h
    have hb := ha (Nat.zero_le n)
    rw [←hu n] at hb
    unfold potentialProfileValue at hb
    nlinarith [sq_nonneg (‖(u n).dg‖ - 1)]
  · simpa only [hu] using ha
  · simpa only [hu, potentialSpectralValue] using ht

end WXZ
