import WXZ.PotentialSpectralValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Absolute value preserves normalization and can only decrease the Dirichlet energy
of a real Sobolev profile with a classical representative. -/

noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff Topology

namespace WXZ

/-- The totalized derivative of an absolute value vanishes on the zero set.
Away from zero it is locally the derivative of the function or its negative. -/
theorem norm_deriv_absoluteProfile_le {ψ : ℝ → ℝ} (hψ : Continuous ψ) (x : ℝ) :
    ‖deriv (fun y => |ψ y|) x‖ ≤ ‖deriv ψ x‖ := by
  rcases lt_trichotomy (ψ x) 0 with hx | hx | hx
  · have he : (fun y => |ψ y|) =ᶠ[𝓝 x] fun y => -ψ y :=
      ((hψ.continuousAt.eventually_lt continuousAt_const hx)).mono (fun y hy => abs_of_neg hy)
    rw [he.deriv_eq, deriv.fun_neg, norm_neg]
  · have hm : IsLocalMin (fun y => |ψ y|) x :=
      .of_forall (fun y => by simp [hx])
    rw [hm.deriv_eq_zero, norm_zero]
    exact norm_nonneg _
  · have he : (fun y => |ψ y|) =ᶠ[𝓝 x] ψ :=
      (continuousAt_const.eventually_lt hψ.continuousAt hx).mono (fun y hy => abs_of_pos hy)
    rw [he.deriv_eq]

/-- Integration by parts for the absolute value uses absolute continuity on a finite interval
strictly containing the support of the test, including points where the profile changes sign. -/
theorem absoluteProfile_weak_derivative {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x, |ψ x| * deriv φ x) = -(∫ x, deriv (fun y => |ψ y|) x * φ x) := by
  obtain ⟨l,hl⟩ := hs.bddBelow
  obtain ⟨u,hu⟩ := hs.bddAbove
  let a := l-1
  let b := max u l+1
  have hab : a ≤ b := by dsimp [a,b]; linarith [le_max_right u l]
  have hsub : tsupport φ ⊆ Ioo a b := by
    intro x hx
    have h₁ := hl hx
    have h₂ := hu hx
    dsimp [a,b]
    exact ⟨by linarith, by linarith [le_max_left u l]⟩
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl a) (hsub h).1
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl b) (hsub h).2
  have hlip : LipschitzWith 1 (abs : ℝ → ℝ) := @lipschitzWith_one_norm ℝ _
  have hlocal : AbsolutelyContinuousOnInterval ψ a b :=
    ContDiffOn.absolutelyContinuousOnInterval (a := a) (b := b) hψ.contDiffOn
  have hA : AbsolutelyContinuousOnInterval (fun y => |ψ y|) a b :=
    hlip.comp_absolutelyContinuousOnInterval hlocal
  have hB : AbsolutelyContinuousOnInterval φ a b :=
    ContDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)
      (hφ.of_le (by norm_num : (1:ℕ∞ω) ≤ ∞)).contDiffOn
  have hi := hA.integral_mul_deriv_eq_deriv_mul hB
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, hφa, hφb] at hi
  have hleft (x : ℝ) (hx : x ∉ Ioc a b) : |ψ x| * deriv φ x = 0 := by
    apply mul_eq_zero_of_right
    apply notMem_support.mp
    exact fun h => hx (Ioo_subset_Ioc_self (hsub (support_deriv_subset h)))
  have hright (x : ℝ) (hx : x ∉ Ioc a b) : deriv (fun y => |ψ y|) x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (Ioo_subset_Ioc_self (hsub h))),mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright] at hi
  simpa only [mul_zero,sub_zero,zero_sub] using hi

/-- A normalized weak profile with a classical representative has a normalized absolute-value
profile. Its representative is nonnegative and its Dirichlet seminorm is no larger. -/
theorem UnitProfile.exists_absoluteProfile (g : UnitProfile) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hg : ψ =ᵐ[volume] ⇑g.g) (hd : deriv ψ =ᵐ[volume] ⇑g.dg) :
    ∃ k : UnitProfile, ⇑k.g =ᵐ[volume] (fun x => |ψ x|) ∧ ‖k.dg‖ ≤ ‖g.dg‖ := by
  let f (x : ℝ) := |ψ x|
  have hL : MemLp f 2 volume := ((Lp.memLp g.g).ae_eq hg.symm).norm
  have hdL : MemLp (deriv f) 2 volume :=
    (Lp.memLp g.dg).of_le (measurable_deriv f).aestronglyMeasurable
      (hd.mono fun x hx => (norm_deriv_absoluteProfile_le hψ.continuous x).trans_eq (congrArg norm hx))
  let k := hL.toLp f
  let d := hdL.toLp (deriv f)
  have hk : ⇑k =ᵐ[volume] f := hL.coeFn_toLp
  have hd' : ⇑d =ᵐ[volume] deriv f := hdL.coeFn_toLp
  have hnorm : ∀ᵐ x ∂volume, ‖k x‖ = ‖g.g x‖ := by
    filter_upwards [hk,hg] with x h₁ h₂
    simp [h₁,f,h₂,Real.norm_eq_abs]
  have hkn : ‖k‖ = ‖g.g‖ :=
    le_antisymm (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.ge))
  have hdn : ‖d‖ ≤ ‖g.dg‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hd',hd] with x h₁ h₂
    rw [h₁,← h₂]
    exact norm_deriv_absoluteProfile_le hψ.continuous _
  refine ⟨⟨k, d, hkn.trans g.normalized, ?_⟩,hk,hdn⟩
  intro φ hφ hs
  have h₁ := integral_congr_ae (hk.mono fun x hx => congrArg (· * deriv φ x) hx)
  have h₂ := integral_congr_ae (hd'.mono fun x hx => congrArg (· * φ x) hx)
  rw [h₁,h₂]
  exact absoluteProfile_weak_derivative hψ φ hφ hs

/-- Taking an absolute value of a classical representative leaves the potential part of
the energy unchanged. A signed maximizer therefore gives a nonnegative maximizer. -/
theorem exists_nonnegative_potentialMaximizer (V : SchwartzMap ℝ ℝ) (g : UnitProfile)
    (hmax : potentialProfileValue V g = potentialSpectralValue V) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hg : ψ =ᵐ[volume] ⇑g.g) (hd : deriv ψ =ᵐ[volume] ⇑g.dg) :
    ∃ k : UnitProfile, ⇑k.g =ᵐ[volume] (fun x => |ψ x|) ∧
      potentialProfileValue V k = potentialSpectralValue V := by
  obtain ⟨k,hk,hgrad⟩ := g.exists_absoluteProfile hψ hg hd
  refine ⟨k,hk,le_antisymm (potentialProfileValue_le_spectralValue
    V.continuous.aestronglyMeasurable (.of_forall (SchwartzMap.norm_le_seminorm ℝ V)) k) ?_⟩
  rw [← hmax]
  have hpot : (∫ x, V x * (k.g x)^2) = ∫ x, V x * (g.g x)^2 := by
    apply integral_congr_ae
    filter_upwards [hk,hg] with x hx hy
    rw [hx,sq_abs,hy]
  unfold potentialProfileValue
  rw [hpot]
  gcongr

end WXZ
