import WXZ.WeightedSpectralDuality
import WXZ.Manuscript

/-! Admissible real Schwartz potentials and their pairings with unit Sobolev profiles. -/

noncomputable section

open MeasureTheory

namespace WXZ
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- A real Schwartz potential is admissible when its Fourier transform represents
an element of the reciprocal-weighted spectral space. -/
def SchwartzPotentialRep {H : ℝ} (V : SchwartzMap ℝ ℝ) (v : dualSpectralSpace H) : Prop :=
  ⇑v.val =ᵐ[volume] (angularSchwartz V : ℝ → ℂ)

/-- Physical potential pairings on the dual sphere of squared radius κ. -/
def potentialSpherePairings (H κ : ℝ) (g : UnitProfile) : Set ℝ :=
  {r | ∃ (V : SchwartzMap ℝ ℝ) (v : dualSpectralSpace H),
    SchwartzPotentialRep V v ∧ ‖v‖^2 = κ ∧ r = ∫ x, V x * (g.g x)^2}

/-- Every admissible angular spectrum of a real Schwartz potential gives an actual
Hermitian dual vector, including for singular reciprocal weights. -/
theorem schwartzPotentialRep_of_memLp {H : ℝ} (hH : H < cap) (V : SchwartzMap ℝ ℝ)
    (hm : MemLp (angularSchwartz V) 2 (spectralMeasure (1-H))) :
    ∃ v : dualSpectralSpace H, SchwartzPotentialRep V v := by
  let v := hm.toLp (angularSchwartz V)
  have he : ⇑v =ᵐ[volume] angularSchwartz V := (equivalent_spectral_ae _).mp hm.coeFn_toLp
  refine ⟨⟨v, (mem_dualSpectralSpace_iff hH v).mpr ?_⟩, he⟩
  filter_upwards [he, he.comp_tendsto
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae]
    with ξ hξ hn
  exact hn.trans ((angularSchwartz_neg _ _).trans (congrArg (starRingEnd ℂ) hξ.symm))

theorem SchwartzPotentialRep.smul {H : ℝ} {V : SchwartzMap ℝ ℝ} {v : dualSpectralSpace H}
    (hv : SchwartzPotentialRep V v) (a : ℝ) : SchwartzPotentialRep (a • V) (a • v) := by
  have he := (equivalent_spectral_ae (1-H)).mp (Lp.coeFn_smul a v.val)
  filter_upwards [he, hv] with ξ hξ hvξ
  change (a • v.val : Lp ℂ 2 _) ξ = _
  rw [hξ, Pi.smul_apply, hvξ, angularSchwartz_apply, angularSchwartz_apply, fourierPositive, fourierPositive]
  change a • (∫ x : ℝ, _ * (V x : ℂ)) = ∫ x : ℝ, _ * ((a * V x : ℝ) : ℂ)
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

end WXZ
