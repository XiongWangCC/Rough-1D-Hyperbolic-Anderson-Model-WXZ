import WXZ.SmoothVariational
import WXZ.StoppedMomentReduction
import WXZ.BrownianStoppedExponential

/-! From finite-band exponential integrability to Proposition 3.2 for the
physical interaction, using the uniform high-frequency estimate (exp33). -/
noncomputable section
open MeasureTheory Filter
namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]
open BrownianModel

/-- The high-frequency error can absorb any prescribed exponential coefficient
by choosing a sufficiently large cutoff. The finite band keeps a strictly
subcritical coefficient. -/
theorem stoppedSubcriticalIntegrability_of_cutoffs {H : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (hband : ∀ {R : ℝ}, 1 ≤ R → ∀ {a : ℝ}, 0 < a → a < (2/variationalSupremum H 1)^((1+H)/2) →
      Integrable (fun ω => Real.exp (a * Real.sqrt |killedCutoff H R ω|)) law) :
    StoppedSubcriticalIntegrability hlo hhi := by
  intro lam hlam hcrit
  obtain ⟨a,hla,hac⟩ := exists_between hcrit
  have ha := hlam.trans hla
  let b := lam*a/(a-lam)
  have he : b*(a-lam)=lam*a := by dsimp [b]; field_simp
  obtain ⟨c,hc,htail⟩ := stoppedInteraction_exponential_tail hlo hhi
  have ht := (tendsto_rpow_atTop (by linarith : 0 < H+1/4)).const_mul_atTop hc
  obtain ⟨R,hR,hbR⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_ge_atTop b)).exists
  let Y := stoppedInteraction hlo hhi
  let u := fun ω => Real.sqrt |killedCutoff H R ω|
  let v := fun ω => Real.sqrt |Y ω - killedCutoff H R ω|
  have hsplit (ω) : Real.sqrt |Y ω| ≤ u ω + v ω := by
    have ht := abs_add_le (killedCutoff H R ω) (Y ω - killedCutoff H R ω)
    rw [add_sub_cancel] at ht
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    nlinarith [Real.sq_sqrt (abs_nonneg (killedCutoff H R ω)),Real.sq_sqrt (abs_nonneg (Y ω-killedCutoff H R ω)),
      mul_nonneg (Real.sqrt_nonneg |killedCutoff H R ω|) (Real.sqrt_nonneg |Y ω-killedCutoff H R ω|)]
  have hsum := (hband hR ha hac).add (htail hR).1
  apply hsum.mono_nonneg
  · exact ((((continuous_abs.measurable.comp (Lp.stronglyMeasurable Y).measurable).sqrt).const_mul lam).exp).aestronglyMeasurable
  · exact .of_forall fun _ => (Real.exp_pos _).le
  · apply Filter.Eventually.of_forall
    intro ω
    change Real.exp (lam * Real.sqrt |Y ω|) ≤ Real.exp (a*u ω) + Real.exp (c*R^(H+1/4)*v ω)
    have h := mul_le_mul_of_nonneg_left (hsplit ω) hlam.le
    rcases le_or_gt (lam*(u ω+v ω)) (a*u ω) with h₁|h₁
    · exact (Real.exp_le_exp.2 (h.trans h₁)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have h₂ : lam*(u ω+v ω) ≤ b*v ω := by
        apply (mul_le_mul_iff_left₀ (sub_pos.2 hla)).mp
        nlinarith [mul_le_mul_of_nonneg_left h₁.le hlam.le,congrArg (· * v ω) he]
      exact (Real.exp_le_exp.2 ((h.trans h₂).trans (mul_le_mul_of_nonneg_right hbR (Real.sqrt_nonneg _)))).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)

end WXZ
