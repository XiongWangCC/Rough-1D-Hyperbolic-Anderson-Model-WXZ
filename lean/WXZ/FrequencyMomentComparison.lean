import WXZ.SmoothFrequencyWeight
import WXZ.WeightedFrequencyGroups

/-! Integrating the spatial comparison in temporal frequency proves Lemma 5.5. -/
noncomputable section
open MeasureTheory
namespace WXZ.BrownianModel

private theorem measurable_frequencyIntegral (H : ℝ) (n : ℕ) :
    Measurable (frequencyIntegral H n) := by
  let f := fun z : ℝ × (Fin n → ℝ) => (∏ j, |z.2 j|^(1-2*H)) * ‖∑ σ, frequencyAmplitude z.1 z.2 σ‖^2
  have hm : Measurable f :=
    (Finset.measurable_prod _ fun j _ => (continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_snd)).pow_const _).mul
      ((Finset.measurable_sum _ fun σ _ => measurable_frequencyAmplitude σ).norm.pow_const 2)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Lemma 5.5 on the stopped Brownian interaction. The constant is chosen once
for a given H, independently of every positive order n. -/
theorem frequency_moment_comparison {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      Integrable (fun ω => frequencyIntegral H n ω / (1+ω^2)) ∧
      (∫ ω, frequencyIntegral H n ω / (1+ω^2)) ≤
        C * (n:ℝ)^(3/2-H) * ((2:ℝ)^H * Real.pi)^n * ∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law := by
  let a := 1/2-H
  have ha : 0 ≤ a := by dsimp [a]; linarith
  let g := fun ω : ℝ => (1+|ω|)^a / (1+ω^2)
  have hg : Integrable g := integrable_frequency_envelope (by dsimp [a]; linarith)
  let K := 2*(Real.exp 2)^2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*(1+∫ ω, g ω), mul_pos hK (by linarith [integral_nonneg (μ := volume) (f := g) (fun ω => by dsimp [g]; positivity)]), ?_⟩
  intro n _
  have hF (ω) : 0 ≤ frequencyIntegral H n ω := integral_nonneg fun ξ => by positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  let B := K * (n:ℝ)^(3/2-H) * frequencyIntegral H n 0
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hK.le (by positivity)) (hF 0)
  have hle (ω : ℝ) : frequencyIntegral H n ω / (1+ω^2) ≤ B*g ω := by
    have h := (spatial_frequency_comparison hlo hhi n ω).2
    have hc : (1+(n:ℝ)*|ω|)^a ≤ (n:ℝ)^a*(1+|ω|)^a := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (by positivity : 0 ≤ 1+|ω|)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) ha
    have he : (n:ℝ)^(3/2-H) = n*(n:ℝ)^a := by
      rw [show 3/2-H = 1+a by dsimp [a]; ring,Real.rpow_add (by linarith : 0 < (n:ℝ)),Real.rpow_one]
    dsimp only [B,g]
    rw [← mul_div_assoc,he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply h.trans
    change (n:ℝ)*((1+(n:ℝ)*|ω|)^a*K)*_ ≤ _
    calc
      _ ≤ (n:ℝ)*(((n:ℝ)^a*(1+|ω|)^a)*K)*frequencyIntegral H n 0 := by gcongr; exact hF 0
      _ = _ := by ring
  have hf : Integrable (fun ω => frequencyIntegral H n ω/(1+ω^2)) :=
    (hg.const_mul B).mono_nonneg ((measurable_frequencyIntegral H n).div (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
      (.of_forall fun ω => div_nonneg (hF ω) (by positivity)) (.of_forall hle)
  refine ⟨hf,(integral_mono hf (hg.const_mul B) hle).trans ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ B * (1+∫ ω, g ω) := mul_le_mul_of_nonneg_left (by linarith) hB
    _ = _ := by dsimp only [B]; rw [frequencyIntegral_zero_moment hlo hhi n]; ring

/-- On the full range a single additional polynomial factor suffices;
the exponential base, and hence the sharp rate, stays the same. -/
theorem frequency_moment_comparison_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) [NeZero n],
      Integrable (fun ω : ℝ => frequencyIntegral H n ω/(1+ω^2)) ∧
      (∫ ω : ℝ, frequencyIntegral H n ω/(1+ω^2)) ≤ C*(n:ℝ)^(3/2-H+1)*
        ((2:ℝ)^H*Real.pi)^n*∫ ω, (stoppedInteraction hl hu ω)^n ∂law := by
  have hz (n : ℕ) : 0 ≤ frequencyIntegral H n 0 := integral_nonneg fun ξ => by positivity
  rcases lt_or_ge H (1/2) with h | h
  · obtain ⟨C,hC,hb⟩ := frequency_moment_comparison hl h
    refine ⟨C,hC,fun n _ => ⟨(hb n).1,?_⟩⟩
    have he := (hb n).2
    rw [mul_assoc _ _ (∫ ω, (stoppedInteraction hl h ω)^n ∂law),← frequencyIntegral_zero_moment hl h] at he
    rw [mul_assoc _ _ (∫ ω, (stoppedInteraction hl hu ω)^n ∂law),← frequencyIntegral_zero_moment hl hu]
    apply he.trans
    gcongr
    · exact hz n
    · exact_mod_cast NeZero.pos n
    · linarith
  · obtain ⟨C,hC,hb⟩ := smooth_frequency_comparison h hu
    refine ⟨C,hC,fun n _ => ⟨(hb n).1,?_⟩⟩
    rw [mul_assoc _ _ (∫ ω, (stoppedInteraction hl hu ω)^n ∂law),← frequencyIntegral_zero_moment hl hu]
    apply (hb n).2.trans
    apply mul_le_mul_of_nonneg_right _ (hz n)
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.pos n) (by linarith)

end WXZ.BrownianModel
