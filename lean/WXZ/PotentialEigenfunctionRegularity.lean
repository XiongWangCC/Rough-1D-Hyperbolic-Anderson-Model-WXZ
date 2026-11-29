import WXZ.PotentialEigenfunctionVariation
import WXZ.WeakProfileSquare

/-! In one dimension, a weak Sobolev derivative represents the increments of a continuous
primitive. Applying this twice to the variational Euler–Lagrange equation gives the
classical Schrödinger equation at the actual variational value. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace WXZ

private abbrev RealL2 := Lp ℝ 2 (volume : Measure ℝ)

private theorem continuous_interval_L2 (a b : ℝ) :
    Continuous (fun u : RealL2 => ∫ x in a..b, u x) := by
  have c (s t : ℝ) : Continuous (fun u : RealL2 => ∫ x in Ioc s t, u x) := by
    have hne : volume (Ioc s t) ≠ ⊤ := measure_Ioc_lt_top.ne
    simpa only [← L2.inner_indicatorConstLp_one measurableSet_Ioc hne] using!
      (continuous_const.inner (𝕜 := ℝ) continuous_id :
        Continuous (fun u : RealL2 => inner ℝ (indicatorConstLp 2 measurableSet_Ioc hne 1) u))
  exact (c a b).sub (c b a)

private theorem intervalIntegrable_realL2 (u : RealL2) (a b : ℝ) :
    IntervalIntegrable (u : ℝ → ℝ) volume a b :=
  (intervalIntegrable_iff' (by finiteness)).mpr
    (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc)

/-- A weak Sobolev profile agrees almost everywhere with an actual primitive from an anchor point. -/
theorem HasProfileDerivative.exists_primitive {u d : RealL2} (h : HasProfileDerivative u d) :
    ∃ a : ℝ, (fun x => u a + ∫ y in a..x, d y) =ᵐ[volume] ⇑u := by
  obtain ⟨φ,hs,hu,hd⟩ := weakH1_testApprox_real u d h
  have hm (n : ℕ) : MemLp (deriv (φ n)) 2 volume :=
    ((hs n).1.continuous_deriv (by simp)).memLp_of_hasCompactSupport (hs n).2.deriv
  let D (n : ℕ) := (hm n).toLp (deriv (φ n))
  have hc : Tendsto D atTop (𝓝 d) := by
    simpa only [D,Lp.toLp_coeFn] using!
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ (Lp.memLp d)).mpr hd
  obtain ⟨l,hl,hx⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    hu).exists_seq_tendsto_ae
  obtain ⟨a,ha⟩ := hx.exists
  refine ⟨a,?_⟩
  filter_upwards [hx] with x hφ
  have hlim := ((continuous_interval_L2 a x).continuousAt.tendsto.comp hc).comp hl.tendsto_atTop
  have eqn (n : ℕ) : (∫ y in a..x, D (l n) y) = φ (l n) x - φ (l n) a := by
    calc
      _ = ∫ y in a..x, deriv (φ (l n)) y :=
        intervalIntegral.integral_congr_ae ((hm (l n)).coeFn_toLp.mono fun _ he _ => he)
      _ = _ := intervalIntegral.integral_deriv_eq_sub
        (fun y _ => (hs (l n)).1.differentiable (by simp) y)
        (((hs (l n)).1.continuous_deriv (by simp)).intervalIntegrable a x)
  have hf : (∫ y in a..x, d y) = u x - u a := tendsto_nhds_unique hlim
    ((hφ.sub ha).congr (fun n => (eqn n).symm))
  linarith

/-- Every weak H¹ function on the line has a continuous representative. -/
theorem HasProfileDerivative.exists_continuous {u d : RealL2} (h : HasProfileDerivative u d) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f =ᵐ[volume] ⇑u := by
  obtain ⟨a,he⟩ := h.exists_primitive
  exact ⟨_,continuous_const.add (intervalIntegral.continuous_primitive (intervalIntegrable_realL2 d) a),he⟩

/-- If the weak derivative has a continuous representative, the primitive is C¹ and
has that representative as its classical derivative everywhere. -/
theorem HasProfileDerivative.exists_classical_primitive {u d : RealL2}
    (h : HasProfileDerivative u d) {v : ℝ → ℝ} (hv : Continuous v) (he : v =ᵐ[volume] ⇑d) :
    ∃ f : ℝ → ℝ, f =ᵐ[volume] ⇑u ∧ ∀ x, HasDerivAt f (v x) x := by
  obtain ⟨a,ha⟩ := h.exists_primitive
  let f (x : ℝ) := u a + ∫ y in a..x, v y
  have eqn (x : ℝ) : (∫ y in a..x, v y) = ∫ y in a..x, d y :=
    intervalIntegral.integral_congr_ae (he.mono fun _ h _ => h)
  refine ⟨f,?_,fun x => ?_⟩
  · filter_upwards [ha] with x hx
    simpa only [f,eqn] using hx
  · exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add (u a)

/-- A maximizing unit profile has a C² representative solving the classical eigenvalue equation.
The same representative realizes the prescribed L² derivative. -/
theorem potentialMaximizer_classical (V : SchwartzMap ℝ ℝ) (g : UnitProfile)
    (hg : potentialProfileValue V g = potentialSpectralValue V) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ ψ =ᵐ[volume] ⇑g.g ∧ deriv ψ =ᵐ[volume] ⇑g.dg ∧
      ∀ x, deriv (deriv ψ) x = (potentialSpectralValue V - V x) * ψ x := by
  let L := potentialSpectralValue V
  let w (x : ℝ) := (L-V x) * g.g x
  have hw : MemLp w 2 volume := by
    apply (Lp.memLp g.g).of_le_mul (c := ‖L‖ + SchwartzMap.seminorm ℝ 0 0 V)
      ((continuous_const.sub V.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
    filter_upwards with x
    exact (norm_mul_le (L-V x) (g.g x)).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add_right (SchwartzMap.norm_le_seminorm ℝ V x) _)) (norm_nonneg _))
  let e := hw.toLp w
  have hd : HasProfileDerivative g.dg e := by
    intro φ hφ hc
    calc
      _ = -(∫ x, w x * φ x) := potentialMaximizer_weak_eigenfunction V g hg hφ hc
      _ = _ := congrArg Neg.neg (integral_congr_ae (hw.coeFn_toLp.symm.mono fun x hx =>
        congrArg (· * φ x) hx))
  have hu : HasProfileDerivative g.g g.dg := g.weak_derivative
  obtain ⟨u,uc,u₀⟩ := hu.exists_continuous
  let q (x : ℝ) := (L-V x)*u x
  have qc : Continuous q := (continuous_const.sub V.continuous).mul uc
  have q₀ : q =ᵐ[volume] ⇑e := by
    filter_upwards [u₀,hw.coeFn_toLp] with x hx hy
    change (L-V x)*u x = e x
    exact (congrArg ((L-V x)*·) hx).trans hy.symm
  obtain ⟨v,v₀,hv⟩ := hd.exists_classical_primitive qc q₀
  have vc : Continuous v := continuous_iff_continuousAt.mpr (fun x => (hv x).continuousAt)
  obtain ⟨ψ,ψ₀,hψ⟩ := hu.exists_classical_primitive vc v₀
  have ψc : Continuous ψ := continuous_iff_continuousAt.mpr (fun x => (hψ x).continuousAt)
  have hEq : u = ψ := Measure.eq_of_ae_eq (u₀.trans ψ₀.symm) uc ψc
  have hp : deriv ψ = v := funext (fun x => (hψ x).deriv)
  have hp' : deriv v = q := funext (fun x => (hv x).deriv)
  have h₁ : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hv x).differentiableAt, hp' ▸ qc⟩
  have h₂ : ContDiff ℝ 2 ψ := contDiff_succ_iff_deriv.mpr
    ⟨fun x => (hψ x).differentiableAt, by norm_num, hp ▸ h₁⟩
  refine ⟨ψ,h₂,ψ₀,hp ▸ v₀,?_⟩
  intro x
  rw [hp,hp']
  exact congrArg ((L-V x)*·) (congrFun hEq x)

end WXZ
