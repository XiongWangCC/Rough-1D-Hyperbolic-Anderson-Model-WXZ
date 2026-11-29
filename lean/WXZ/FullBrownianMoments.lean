import WXZ.StoppedMomentConvergence
import WXZ.FixedInteractionMoments
import WXZ.SpectralDilation

/-! Monotone cutoff removal on frequency space and the exact normalization of F_n. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace WXZ.BrownianModel
variable {cap : ℝ} [Fact (cap ≤ 1)]

/-- At all positive orders, including odd orders, the full signed moment equals the
integral of the squared (unnormalized) permutation sum against the product noise spectrum. -/
theorem full_permutation_moment {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap) (n : ℕ) [NeZero n] :
    let μ := Measure.pi (fun _ : Fin n => spectralMeasure H)
    let f := fun ξ : Fin n → ℝ => permutationResolvent ξ ^ 2
    Integrable f μ ∧ (∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law) = ∫ ξ, f ξ ∂μ := by
  intro μ f
  let B := fun (k : ℕ) => univ.pi fun _ : Fin n => Ioc (-(k:ℝ)) k
  have hmono : Monotone B := fun k l h => pi_mono fun _ _ => Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr h)) (by exact_mod_cast h)
  have hcover : ⋃ k, B k = univ := by
    apply eq_univ_of_forall
    intro ξ
    obtain ⟨k,hk⟩ := exists_nat_gt ‖ξ‖
    refine mem_iUnion.2 ⟨k,fun j _ => ?_⟩
    have hj : |ξ j| < k := (norm_le_pi_norm ξ j).trans_lt hk
    exact ⟨(abs_lt.mp hj).1,(abs_lt.mp hj).2.le⟩
  have hμ (k : ℕ) : μ.restrict (B k) = Measure.pi fun _ : Fin n => (spectralMeasure H).restrict (Ioc (-(k:ℝ)) k) :=
    Measure.restrict_pi_pi _ _
  let Y := ∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law
  let a := fun (k : ℕ) => ∫ ξ in B k, f ξ ∂μ
  have hid (k : ℕ) : a k = ∫ ω, (killedCutoff H k ω)^n ∂law := by
    dsimp only [a]
    rw [hμ]
    exact (killedCutoff_moment hhi (Nat.cast_nonneg _) n).symm
  have hlim : Tendsto a atTop (𝓝 Y) := by
    rw [funext hid]
    exact ((tendsto_stopped_signed_moment hlo hhi n).2.comp tendsto_natCast_atTop_atTop)
  have hp (ξ) : 0 ≤ f ξ := sq_nonneg _
  have hY : 0 ≤ Y := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k => integral_nonneg hp
  have hi (k) : IntegrableOn f (B k) μ := by
    rw [IntegrableOn,hμ]
    have := finite_spectral_restriction hhi (R := (k:ℝ)) measurableSet_Ioc Ioc_subset_Icc_self
    exact integrable_permutation_square _ _
  let g := fun ξ => ENNReal.ofReal (f ξ)
  have hg (k) : ∫⁻ ξ in B k, g ξ ∂μ = ENNReal.ofReal (a k) :=
    (ofReal_integral_eq_lintegral_ofReal (hi k) (.of_forall hp)).symm
  have hmono' : Monotone (fun k => ∫⁻ ξ in B k, g ξ ∂μ) := fun _ _ h => lintegral_mono_set (hmono h)
  have hfull : ∫⁻ ξ, g ξ ∂μ = ENNReal.ofReal Y := by
    have h := tendsto_atTop_iSup hmono'
    have ht : Tendsto (fun k => ∫⁻ ξ in B k, g ξ ∂μ) atTop (𝓝 (ENNReal.ofReal Y)) := by
      simpa only [hg] using ENNReal.tendsto_ofReal hlim
    have hh := tendsto_nhds_unique h ht
    rwa [← setLIntegral_iUnion_of_directed g hmono.directed_le, hcover, Measure.restrict_univ] at hh
  have hfi : Integrable f μ := ⟨((measurable_permutationResolvent n).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall hp)).2 (hfull.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  change Y = _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hp) hfi.1, show (∫⁻ ξ, ENNReal.ofReal (f ξ) ∂μ) = _ from hfull,
    ENNReal.toReal_ofReal hY]

/-- The permutation sum in (def_Dn), with unit resolvents after frequency dilation. -/
def unitPermutationResolvent {n : ℕ} (η : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ j, (1 + (cumulativeFrequency (η ∘ σ) j)^2)⁻¹

/-- Lebesgue integrand of F_n, with the raw spectral powers and no Fourier constants. -/
def momentFrequencyIntegrand (H : ℝ) {n : ℕ} (η : Fin n → ℝ) : ℝ :=
  (∏ j, |η j|^(1-2*H)) * unitPermutationResolvent η ^ 2

def momentFrequencyIntegral (H : ℝ) (n : ℕ) : ℝ :=
  ∫ η : Fin n → ℝ, momentFrequencyIntegrand H η

private theorem scaled_resolvent {n : ℕ} (ξ : Fin n → ℝ) :
    unitPermutationResolvent ((Real.sqrt 2)⁻¹ • ξ) = permutationResolvent ξ := by
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro j _
  have h : (((Real.sqrt 2)⁻¹ • ξ) ∘ σ) = (Real.sqrt 2)⁻¹ • (ξ ∘ σ) := rfl
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  generalize cumulativeFrequency (ξ ∘ σ) j = x
  field_simp

/-- The manuscript's full signed moment (eq_Y-moment); finiteness of F_n is
proved before evaluating its real integral. -/
theorem stoppedInteraction_moment_eq {H : ℝ} (hlo : -(1/4:ℝ) < H) (hhi : H < cap)
    (n : ℕ) [NeZero n] :
    Integrable (momentFrequencyIntegrand H (n := n)) ∧
      (∫ ω, (stoppedInteraction hlo hhi ω)^n ∂law) =
        ((2:ℝ)^(-H)/Real.pi)^n * momentFrequencyIntegral H n := by
  let μ := Measure.pi (fun _ : Fin n => spectralMeasure H)
  let c := (Real.sqrt 2)⁻¹
  let d := ((2:ℝ)*Real.pi)⁻¹
  let b := c^(2*H-2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := Real.rpow_pos_of_pos hc _
  have hd : 0 < d := by dsimp [d]; positivity
  let k := fun η : Fin n → ℝ => unitPermutationResolvent η ^ 2
  have he (ξ : Fin n → ℝ) : k (c • ξ) = permutationResolvent ξ ^ 2 := congrArg (fun x : ℝ => x^2) (scaled_resolvent ξ)
  have hmap := spectralMeasure_pi_map_mul_pos (H := H) hc n
  change μ.map (fun ξ => c • ξ) = (ENNReal.ofReal b)^n • μ at hmap
  have emb : MeasurableEmbedding (fun ξ : Fin n → ℝ => c • ξ) := measurableEmbedding_const_smul₀ hc.ne'
  obtain ⟨hi, hY⟩ := full_permutation_moment hlo hhi n
  have hcomp : Integrable (k ∘ (fun ξ => c • ξ)) μ := by simpa only [Function.comp_def, he] using hi
  have hk := emb.integrable_map_iff.2 hcomp
  rw [hmap, integrable_smul_measure (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hb))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at hk
  have hchange := emb.integral_map (μ := μ) k
  rw [hmap, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb.le, smul_eq_mul] at hchange
  simp only [he] at hchange
  let w := fun η : Fin n → ℝ => ∏ j, ENNReal.ofReal (spectralDensity H (η j))
  have hw : Measurable w := Finset.measurable_prod _ fun j _ =>
    ((spectralDensity_measurable H).comp (measurable_pi_apply j)).ennreal_ofReal
  have hfin : ∀ᵐ η, w η < ⊤ := .of_forall fun _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hdens (η) : (w η).toReal • k η = d^n * momentFrequencyIntegrand H η := by
    simp only [w, ENNReal.toReal_prod, ENNReal.toReal_ofReal (spectralDensity_nonneg _ _)]
    simp only [smul_eq_mul,spectralDensity,div_eq_inv_mul, d, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,momentFrequencyIntegrand,k,mul_assoc]
  have hμ : μ = volume.withDensity w := pi_spectralMeasure_eq_withDensity hhi n
  rw [hμ, integrable_withDensity_iff_integrable_smul' hw hfin] at hk
  simp_rw [hdens] at hk
  have hI : (∫ η, k η ∂μ) = d^n * momentFrequencyIntegral H n := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hw hfin]
    simp_rw [hdens]
    exact integral_const_mul ..
  have hcoef : b*d = (2:ℝ)^(-H)/Real.pi := by
    have heq : b = (2:ℝ)^(1-H) := by
      dsimp [b,c]
      rw [Real.inv_rpow (Real.sqrt_nonneg _), ← Real.rpow_neg (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring
    rw [heq, sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    dsimp [d]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hd.ne'), one_mul] using hk.const_mul ((d^n)⁻¹)
  · rw [hY, ← hchange, hI, ← mul_assoc, ← mul_pow, hcoef]

end WXZ.BrownianModel
