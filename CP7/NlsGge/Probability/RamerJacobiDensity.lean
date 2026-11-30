import NlsGge.Probability.NoncenteredCameronMartin
import NlsGge.Analysis.RegularizedDeterminant.Det2Product

/-!
# Elementary conclusions of the Ramer density formula

These lemmas supply positivity, measurability and the mass calculation for the
approved IN-RAMER formula. They do not assert the change-of-variables identity
or the analytic existence of the local Gaussian divergence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NlsGge.Probability.RamerJacobiProbe

open NlsGge.Analysis.RegularizedDeterminant

local instance cmComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

/-- Pointwise invertibility gives a strictly positive real Ramer density for
every real divergence representative. No trace-class hypothesis is used. -/
theorem ramer_jacobian_pos
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (d : E → ℝ) (hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) (x : E) :
    0 < |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2) :=
  mul_pos (abs_pos.mpr (det2_ne_zero_of_isUnit (D x) (hinv x))) (Real.exp_pos _)

/-- The formula is a.e. strongly measurable as soon as its locally constructed
divergence representative is a.e. strongly measurable. -/
theorem aestronglyMeasurable_ramer_jacobian
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {d : E → ℝ} (hK : Continuous K) (hD : Continuous D)
    (hd : AEStronglyMeasurable d γ) :
    AEStronglyMeasurable (fun x =>
      |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)) γ := by
  have hdet : Continuous (fun x => |det2 (D x)|) :=
    (continuous_det2.comp hD).abs
  have hnorm : Continuous (fun x => cameronMartinNormSq γ (K x) / 2) :=
    (hK.norm.pow 2).div_const 2
  exact hdet.aestronglyMeasurable.mul
    (Real.continuous_exp.comp_aestronglyMeasurable
      (hd.neg.sub hnorm.aestronglyMeasurable))

end NlsGge.Probability.RamerJacobiProbe

namespace NlsGge.Probability.RamerJacobiProbe

/-- A nonnegative measurable inverse-pushforward density has a finite integral
and mass one. Integrability is established before the real integral identity. -/
theorem integrable_integral_one_of_map_symm_eq_withDensity
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ₜ X) (J : X → ℝ)
    (hm : AEStronglyMeasurable J μ) (hn : ∀ᵐ x ∂μ, 0 ≤ J x)
    (hmap : Measure.map T.symm μ = μ.withDensity (fun x => ENNReal.ofReal (J x))) :
    Integrable J μ ∧ (∫ x, J x ∂μ) = 1 := by
  have hone : ∫⁻ x, ENNReal.ofReal (J x) ∂μ = 1 := by
    have hmass : (Measure.map T.symm μ) Set.univ = 1 := by
      rw [Measure.map_apply T.symm.continuous.measurable MeasurableSet.univ]
      simp only [Set.preimage_univ, measure_univ]
    rw [hmap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
    exact hmass
  have hint : Integrable J μ := by
    refine ⟨hm, ?_⟩
    unfold HasFiniteIntegral
    have he : ∫⁻ x, ‖J x‖ₑ ∂μ = 1 := by
      rw [← hone]
      apply lintegral_congr_ae
      exact hn.mono fun x hx => Real.enorm_of_nonneg hx
    rw [he]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm, hone]
  exact ENNReal.toReal_one

end NlsGge.Probability.RamerJacobiProbe
