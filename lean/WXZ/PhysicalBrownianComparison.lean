import WXZ.SymmetricFrequencyEnergy
import WXZ.SharpGammaComparison

/-! The sharp comparison of the actual physical symmetric tensor with the
signed moments of the stopped two-path interaction (Lemma 5.6). -/
noncomputable section
open MeasureTheory
namespace WXZ
open BrownianModel

private theorem comparison_constants {H : ℝ} (m : ℕ) (hlo : -(1/4:ℝ) < H)
    (n : ℕ) (hn : 0 < n) (C D : ℝ) :
    let b := 2*H+2
    let f : ℝ := n.factorial
    let d := (2*Real.pi)⁻¹
    ((1/2:ℝ)^(b*n+1))⁻¹ * (D * (n:ℝ)^((b-1)/2) / (b^(b*n)*f^b)) *
      (d^(n+1)*(f^2)⁻¹) * (C*(n:ℝ)^(3/2-H+(m:ℝ))*((2:ℝ)^H*Real.pi)^n) =
      (C*D/Real.pi) * (n:ℝ)^(2+m) / f^(2*H+4) * ((2:ℝ)^(H-1)/(1+H)^(2+2*H))^n := by
  intro b f d
  have hb : 0 < b := by dsimp [b]; linarith
  have hH : 0 < 1+H := by linarith
  have hhalf : ((1/2:ℝ)^(b*n+1))⁻¹ = 2*((2:ℝ)^b)^n := by
    rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),inv_inv,
      Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),Real.rpow_mul_natCast (by norm_num)]
    ring
  have hnorm : d*Real.pi = (1/2:ℝ) := by dsimp [d]; field_simp
  have hbase : (2:ℝ)^b*d*((2:ℝ)^H*Real.pi)/b^b = (2:ℝ)^(H-1)/(1+H)^(2+2*H) := by
    have hp : b^b = 2^b*(1+H)^b := by
      conv_lhs => enter [1]; rw [show b=2*(1+H) by dsimp [b]; ring]
      exact Real.mul_rpow (by norm_num) hH.le
    rw [hp,show 2+2*H=b by dsimp [b]; ring,
      Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    have he : (2:ℝ)^b*d*(2^H*Real.pi) = 2^b*(2^H*(1/2)) := by
      rw [← hnorm]; ring
    rw [he]
    field_simp
  have hncombine : (n:ℝ)^((b-1)/2) * (n:ℝ)^(3/2-H+(m:ℝ)) = (n:ℝ)^(2+m) := by
    rw [← Real.rpow_add (Nat.cast_pos.2 hn), show (b-1)/2+(3/2-H+(m:ℝ))=((2+m:ℕ):ℝ) by dsimp [b]; push_cast; ring,Real.rpow_natCast]
  have hfcombine : f^(2*H+4) = f^b*f^2 := by
    rw [show 2*H+4=b+2 by dsimp [b]; ring, Real.rpow_add (by dsimp [f]; positivity),Real.rpow_two]
  rw [hhalf,Real.rpow_mul_natCast hb.le,pow_succ d,← hbase,div_pow,mul_pow,mul_pow,
    hfcombine, ← hncombine]
  have hd : 2*d = Real.pi⁻¹ := by dsimp [d]; field_simp
  rw [show C*D/Real.pi=C*D*(2*d) by rw [hd,div_eq_mul_inv]]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

/-- Lemma 5.6 with the unmodified exponential base and polynomial loss n². -/
private theorem physicalComparison_of_frequency {H cap C : ℝ} [Fact (cap ≤ 1)] {m : ℕ}
    (hlo : -(1/4:ℝ) < H) (hhi : H<cap) (hC : 0<C) (hcomp : ∀ (n : ℕ) [NeZero n],
      (∫ ω, frequencyIntegral H n ω/(1+ω^2)) ≤ C*(n:ℝ)^(3/2-H+(m:ℝ))*
        ((2:ℝ)^H*Real.pi)^n*∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤
        A * (n:ℝ)^(2+m) / (n.factorial:ℝ)^(2*H+4) *
        ((2:ℝ)^(H-1)/(1+H)^(2+2*H))^n * ∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law := by
  let b := 2*H+2
  have hb : 0 < b := by dsimp [b]; linarith
  obtain ⟨D,hD,hg⟩ := sharp_gamma_factorial_comparison hb
  refine ⟨C*D/Real.pi,by positivity,fun n hn => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  let Y := ∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law
  let I := ∫ ω : ℝ, frequencyIntegral H n ω / (1+ω^2)
  let E := ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2
  let g := Real.Gamma (b*n+1)
  let s := (1/2:ℝ)^(b*n+1)
  let d := (2*Real.pi)⁻¹
  let f : ℝ := n.factorial
  have hs : 0 < s := by dsimp [s]; positivity
  have hΓ : 0 < g := Real.Gamma_pos_of_pos (by positivity)
  have hF (ω) : 0 ≤ frequencyIntegral H n ω := integral_nonneg fun ξ => by positivity
  have hi : 0 ≤ I := integral_nonneg fun ω => div_nonneg (hF ω) (by positivity)
  have hK : 0 ≤ d^(n+1)*(f^2)⁻¹ := by dsimp [d,f]; positivity
  have he : s*g*E = d^(n+1)*(f^2)⁻¹*I := symmetricTensor_gamma_frequency hlo hhi n
  have he' : E = s⁻¹*g⁻¹*(d^(n+1)*(f^2)⁻¹)*I := by
    calc
      E = (s*g)⁻¹ * (s*g*E) := by field_simp
      _ = _ := by rw [he,mul_inv_rev]; ring
  change E ≤ _
  rw [he']
  calc
    _ ≤ s⁻¹ * (D * (n:ℝ)^((b-1)/2)/(b^(b*n)*f^b)) * (d^(n+1)*(f^2)⁻¹) * I := by
      gcongr
      exact hg n hn
    _ ≤ s⁻¹ * (D * (n:ℝ)^((b-1)/2)/(b^(b*n)*f^b)) * (d^(n+1)*(f^2)⁻¹) *
          (C*(n:ℝ)^(3/2-H+(m:ℝ))*((2:ℝ)^H*Real.pi)^n * Y) :=
      mul_le_mul_of_nonneg_left (hcomp n) (by positivity)
    _ = _ := by
      rw [← mul_assoc _ _ Y, show s⁻¹ * (D * (n:ℝ)^((b-1)/2)/(b^(b*n)*f^b)) * (d^(n+1)*(f^2)⁻¹) *
        (C*(n:ℝ)^(3/2-H+(m:ℝ))*((2:ℝ)^H*Real.pi)^n) = _ from comparison_constants m hlo n hn C D]

/-- Lemma 5.6 with the unmodified exponential base and polynomial loss n². -/
theorem physicalSymmetricTensor_brownian_comparison {H : ℝ}
    (hlo : -(1/4:ℝ) < H) (hhi : H < 1/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      ‖physicalSymmetricTensor hlo hhi zero_le_one n 0‖^2 ≤
        A * (n:ℝ)^2 / (n.factorial:ℝ)^(2*H+4) *
        ((2:ℝ)^(H-1)/(1+H)^(2+2*H))^n * ∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law := by
  obtain ⟨C,hC,hb⟩ := frequency_moment_comparison hlo hhi
  simpa using physicalComparison_of_frequency (m := 0) hlo hhi hC (fun n _ => by simpa using (hb n).2)

/-- The full-range comparison retains the same exponential base. -/
theorem physicalSymmetricTensor_brownian_comparison_lt_one {H : ℝ} (hl : -(1/4:ℝ)<H) (hu : H<1) :
    ∃ A : ℝ, 0<A ∧ ∀ n : ℕ, 0<n →
      ‖physicalSymmetricTensor hl hu zero_le_one n 0‖^2 ≤
        A*(n:ℝ)^3/(n.factorial:ℝ)^(2*H+4)*((2:ℝ)^(H-1)/(1+H)^(2+2*H))^n *
          ∫ ω, (stoppedInteraction hl hu ω)^n ∂law := by
  obtain ⟨C,hC,hb⟩ := frequency_moment_comparison_lt_one hl hu
  exact physicalComparison_of_frequency (m := 1) hl hu hC (fun n _ => by simpa using (hb n).2)

end WXZ
