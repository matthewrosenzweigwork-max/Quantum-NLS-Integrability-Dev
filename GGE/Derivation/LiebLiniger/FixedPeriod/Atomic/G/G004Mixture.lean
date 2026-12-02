import LiebLiniger.FixedPeriod.Atomic.G.G004Action

/-! G-004: identify the action integral with the existing physical Gibbs law.
Fubini is applied only after proving integrability; no target law is redefined. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory NlsGge NlsGge.Pilot
open scoped ENNReal

namespace LiebLiniger.FixedPeriod.G004

open Conditional Conditional.Nls004 Spectral S5Density Discharged

@[instance_reducible] private def physicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
attribute [local instance] physicalMeasurable
private theorem physicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩
attribute [local instance] physicalBorel
private theorem haarProbability : IsProbabilityMeasure nls004AngleLaw :=
  (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)
attribute [local instance] haarProbability

/-- The Weyl characteristic is integrable under the retained physical Gibbs
law, and its action-mixture integral equals that physical integral. -/
theorem classical_weyl_mixture {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (fun u => Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)))
        (g30TargetLaw L c) ∧
    (∫ E, classicalDensity L (c := c) E • LLFPG002_classicalWeyl cb L Phi_actual f E
        ∂fullWeightActionLaw cb L) =
      ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂g30TargetLaw L c := by
  let χ : LLFPPeriodPhysicalL2 L → ℂ :=
    fun u => Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
  have hχ : Continuous χ := by fun_prop
  have hχnorm : ∀ u, ‖χ u‖ = 1 := by
    intro u
    norm_num [χ, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rcases Nls004Node.gibbs_node_statement L c cb with
    ⟨_, hRm, _, _, _, _, _, hinv, _, hangle, hprob, hlaw, _⟩
  let : IsProbabilityMeasure (g30TargetLaw L c) := hprob
  have hχi : Integrable χ (g30TargetLaw L c) :=
    Integrable.of_bound hχ.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => (hχnorm u).le)
  have hd := llfp_s5_008 L cb
  have hp := hd.2.2.1 1 le_rfl
  simp only [ENNReal.ofReal_one] at hp
  have hD := memLp_one_iff_integrable.mp hp.2.1
  have hD0 : ∀ᵐ E ∂fullWeightActionLaw cb L, 0 ≤ classicalDensity L (c := c) E :=
    Filter.Eventually.of_forall fun E => (hd.2.2.2.2 E).1
  have hDm : Measurable (classicalDensity L (c := c)) :=
    hRm.neg.exp.div_const _
  let μ := (fullWeightActionLaw cb L).withDensity
    (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))
  have hμ : IsProbabilityMeasure μ := by
    constructor
    change ((fullWeightActionLaw cb L).withDensity _) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hD hD0, classical_density_integral cb L,
      ENNReal.ofReal_one]
  let : IsProbabilityMeasure μ := hμ
  have hi : Integrable (fun p => χ (g30InverseActionAngle L p))
      (μ.prod nls004AngleLaw) :=
    Integrable.of_bound (hχ.measurable.comp hinv).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => (hχnorm _).le)
  have hg := LLFPG002_discharged cb L 1 (by norm_num) f
  have hslice : ∀ (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L),
      (∫ θ, χ (g30InverseActionAngle L (E, θ)) ∂nls004AngleLaw) =
        LLFPG002_classicalWeyl cb L Phi_actual f E := by
    intro E hE
    have hm : Measurable (fun θ => g30InverseActionAngle L (E, θ)) :=
      hinv.comp (measurable_const.prodMk measurable_id)
    calc
      (∫ θ, χ (g30InverseActionAngle L (E, θ)) ∂nls004AngleLaw) =
          ∫ u, χ u ∂nls004AngleLaw.map (fun θ => g30InverseActionAngle L (E, θ)) :=
        (integral_map hm.aemeasurable hχ.measurable.aestronglyMeasurable).symm
      _ = LLFPG002_classicalWeyl cb L Phi_actual f E := by
        rw [hangle E hE.1 (admissibleActionSet_mass_energy_summable cb L Fact.out E hE).1]
        exact (hg.2.2.2.2 E hE).symm
  refine ⟨hχi, ?_⟩
  symm
  change (∫ u, χ u ∂g30TargetLaw L c) = _
  rw [hlaw, integral_map hinv.aemeasurable hχ.measurable.aestronglyMeasurable]
  change (∫ p, χ (g30InverseActionAngle L p) ∂μ.prod nls004AngleLaw) = _
  rw [integral_prod _ hi,
    integral_withDensity_eq_integral_toReal_smul hDm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [admissibleActionSet_ae cb L] with E hE
  rw [ENNReal.toReal_ofReal ((hd.2.2.2.2 E).1), hslice E hE]

end LiebLiniger.FixedPeriod.G004
