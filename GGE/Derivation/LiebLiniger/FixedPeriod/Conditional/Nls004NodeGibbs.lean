import LiebLiniger.FixedPeriod.Conditional.Nls004NodeAngle
import LiebLiniger.FixedPeriod.Conditional.Nls004G27Final

/-! Candidate original LLFP-NLS-GIBBS discharge. The existing Fourier target
is identified with its source active-angle mixture; it is never redefined.
Support only; source-fidelity review and qualification remain separate. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004Node
open MeasureTheory NlsGge NlsGge.Pilot Nls004
open LiebLiniger.FixedPeriod.Spectral
open scoped ENNReal

local instance nodeGibbsPhysicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance nodeGibbsHaarProbability : IsProbabilityMeasure nls004AngleLaw :=
  (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)

/-- The source mixture as an equality on every Borel physical set. -/
theorem gibbs_mixture_apply (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c)
    (A : Set (LLFPPeriodPhysicalL2 L)) (hA : MeasurableSet A) :
    g30TargetLaw L c A = ∫⁻ E, ENNReal.ofReal
      (Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c) *
        (nls004AngleLaw.map (fun θ => g30InverseActionAngle L (E, θ))) A
          ∂fullWeightActionLaw hc L := by
  have hm := (G30_final L c hc).2.2.2.physicalLaw.identification
  change g30TargetLaw L c = Measure.map (g30InverseActionAngle L)
    (((fullWeightActionLaw hc L).withDensity (fun E => ENNReal.ofReal
      (Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c))).prod nls004AngleLaw) at hm
  have hw : Measurable (fun E => ENNReal.ofReal
      (Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c)) :=
    (((G30_final L c hc).2.2.2.normalizer.remainder_measurable).neg.exp.div_const _).ennreal_ofReal
  rw [hm, Measure.map_apply (g30_inverse_measurable L) hA,
    Measure.prod_apply ((g30_inverse_measurable L) hA),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw (by simp) _]
  apply lintegral_congr
  intro E
  exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal
    (Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c) * x)
      (Measure.map_apply ((g30_inverse_measurable L).comp
        (measurable_const.prodMk measurable_id)) hA).symm

/-- The original Gibbs mixture and normalizer, plus the exact source remainder
and active-phase law bindings, with no unproved model hypothesis. -/
theorem gibbs_node_statement (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    fullWeightActionLaw hc L = Measure.infinitePi (fun m : ℤ =>
      ProbabilityTheory.expMeasure (Weights.weight c (2 * Real.pi * (m : ℝ) / L))) ∧
    Measurable (g30Remainder L c) ∧
    (∀ E, g30Remainder L c E = Rphysical hc L Fact.out E) ∧
    (∀ᵐ E ∂fullWeightActionLaw hc L,
      E ∈ admissibleActionSet c L ∧ Summable E ∧ 0 ≤ g30Remainder L c E ∧
      ∀ θ,
        (∀ m, IntegrableOn (nls004GapIntegrand (actualData L) c (E, θ) m)
          (nls004ReflectedGap (actualData L) (E, θ) m)) ∧
        Summable (fun m => |nls004GapDifference (actualData L) c (E, θ) m|) ∧
        HasSum (nls004GapDifference (actualData L) c (E, θ)) (g30Remainder L c E)) ∧
    Integrable (fun E => Real.exp (-g30Remainder L c E)) (fullWeightActionLaw hc L) ∧
    g30TargetNormalizer L c = ∫ E, Real.exp (-g30Remainder L c E) ∂fullWeightActionLaw hc L ∧
    0 < g30TargetNormalizer L c ∧
    Measurable (g30InverseActionAngle L) ∧
    (∀ p (hp : Memℓp (nls004PolarCoordinates p) 2),
      g30InverseActionAngle L p = LLFPCond_aux_F6_inv L actualPhiEquiv
        ⟨nls004PolarCoordinates p, hp⟩) ∧
    (∀ E (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E),
      nls004AngleLaw.map (fun θ => g30InverseActionAngle L (E, θ)) =
        LLFPAngleLaw L actualPhiEquiv E hE0 hE) ∧
    IsProbabilityMeasure (g30TargetLaw L c) ∧
    g30TargetLaw L c = Measure.map (g30InverseActionAngle L)
      (((fullWeightActionLaw hc L).withDensity (fun E => ENNReal.ofReal
        (Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c))).prod nls004AngleLaw) ∧
    (∀ (A : Set (LLFPPeriodPhysicalL2 L)), MeasurableSet A →
      g30TargetLaw L c A = ∫⁻ E, ENNReal.ofReal
        (Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c) *
          (nls004AngleLaw.map (fun θ => g30InverseActionAngle L (E, θ))) A
            ∂fullWeightActionLaw hc L) := by
  have h := G30_final L c hc
  have hz := h.2.2.2.normalizer
  refine ⟨rfl, hz.remainder_measurable, ?_, ?_, hz.exponential_integrable,
    hz.identification, hz.positive, g30_inverse_measurable L, g30_same_inverse L,
    slice_eq_angleLaw L, h.2.2.2.fourier.target_probability,
    h.2.2.2.physicalLaw.identification, gibbs_mixture_apply L c hc⟩
  · intro E
    exact G27_clause2_all hc L Fact.out E
  · filter_upwards [admissibleActionSet_ae hc L, hz.remainder_nonnegative,
      hz.gap_integrable, hz.gap_absolute_sum, hz.remainder_hasSum] with E hE hR hi ha hs
    exact ⟨hE, (admissibleActionSet_mass_energy_summable hc L Fact.out E hE).1,
      hR, fun θ => ⟨hi θ, ha θ, hs θ⟩⟩

end LiebLiniger.FixedPeriod.Conditional.Nls004Node
