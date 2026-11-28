import WXZ.AbsolutePotentialProfile
import WXZ.GroundStatePositivity
import WXZ.PotentialGrowth
import WXZ.PotentialMaximizer
import WXZ.PotentialEigenfunctionRegularity

/-! Construction of a strictly positive classical eigenfunction at the bottom
of the one-dimensional Schrödinger operator for real Schwartz potentials. -/

noncomputable section
open MeasureTheory
namespace WXZ

/-- A signed maximizer gives a strictly positive classical eigenfunction at the actual
Rayleigh value. The absolute-value maximizer is regular by its own variational equation. -/
theorem hasPositivePotentialEigenfunction_of_maximizer (V : SchwartzMap ℝ ℝ) (g : UnitProfile)
    (hg : potentialProfileValue V g = potentialSpectralValue V) : HasPositivePotentialEigenfunction V := by
  obtain ⟨u,hu,u₀,du₀,_⟩ := potentialMaximizer_classical V g hg
  obtain ⟨k,habs,hk⟩ := exists_nonnegative_potentialMaximizer V g hg (hu.of_le (by norm_num)) u₀ du₀
  obtain ⟨ψ,hψ,ψ₀,_,hODE⟩ := potentialMaximizer_classical V k hk
  have eqn : ψ = (fun x => |u x|) :=
    Measure.eq_of_ae_eq (ψ₀.trans habs) hψ.continuous hu.continuous.abs
  have hnon (x : ℝ) : 0 ≤ ψ x := by rw [congrFun eqn x]; exact abs_nonneg _
  have hn : ∃ x, ψ x ≠ 0 := by
    by_contra! h
    have hzero : k.g = 0 := by
      apply Lp.ext
      filter_upwards [ψ₀,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hz
      exact hx.symm.trans ((h x).trans hz.symm)
    have := k.normalized
    simp [hzero] at this
  exact ⟨ψ,hψ,potentialEigenfunction_strictlyPositive V hψ hnon hn hODE,
    (memLp_congr_ae ψ₀).mpr (Lp.memLp k.g),hODE⟩

/-- For every real Schwartz potential with positive variational spectral value there exists
a strictly positive C² and L² eigenfunction at eigenvalue −Λ(V). -/
theorem hasPositivePotentialEigenfunction (V : SchwartzMap ℝ ℝ) (hpos : 0 < potentialSpectralValue V) :
    HasPositivePotentialEigenfunction V := by
  obtain ⟨g,hg⟩ := exists_potentialProfile_maximizer V hpos
  exact hasPositivePotentialEigenfunction_of_maximizer V g hg

end WXZ
