import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargeClassical

/-! Support-only S5-014: identification with the retained physical Gibbs law.
All objects are the existing G30 target and inverse, with the original
normalized action density and product Haar phases.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Charge
open Conditional Conditional.Nls004 Conditional.Nls004Node Spectral S5Density
open NlsGge.Pilot

attribute [local instance] physicalMeasurable physicalBorel
local instance haarProbability : IsProbabilityMeasure nls004AngleLaw :=
  (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Normalization of the same classical density, derived from its normalizer. -/
theorem classical_density_integral :
    (∫ E, classicalDensity L (c := c) E ∂fullWeightActionLaw hc L) = 1 := by
  unfold classicalDensity
  rw [integral_div, ← classicalNormalizer_eq L hc]
  exact div_self (classicalNormalizer_pos L hc).ne'

/-- The normalized action mixture has mass one, without an extra premise. -/
theorem classical_tilt_probability :
    IsProbabilityMeasure ((fullWeightActionLaw hc L).withDensity
      (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (memLp_one_iff_integrable.mp (classicalDensity_memLp L hc 1))
      (Filter.Eventually.of_forall fun E => (classicalDensity_bounds L hc E).1),
    classical_density_integral L hc, ENNReal.ofReal_one]

include hc in
/-- Every extended physical charge is finite almost surely under the
retained Gibbs law; finiteness is transported before using real charges. -/
theorem physical_charges_finite :
    ∀ᵐ u ∂g30TargetLaw L c, ∀ j : ℕ, QENN L j u ≠ ⊤ := by
  let PA := (fullWeightActionLaw hc L).withDensity
    (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))
  let : IsProbabilityMeasure PA := classical_tilt_probability L hc
  have hmu := (gibbs_node_statement L c hc).2.2.2.2.2.2.2.2.2.2.2.1
  have hm : MeasurableSet {u : LLFPPeriodPhysicalL2 L | ∀ j : ℕ, QENN L j u ≠ ⊤} := by
    have heq : {u : LLFPPeriodPhysicalL2 L | ∀ j : ℕ, QENN L j u ≠ ⊤} =
        ⋂ j : ℕ, {u : LLFPPeriodPhysicalL2 L | QENN L j u = ⊤}ᶜ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    rw [heq]
    exact MeasurableSet.iInter fun j => (measurableSet_eq_fun (measurable_chargeENN L j)
      (measurable_const : Measurable (fun _ : LLFPPeriodPhysicalL2 L => (⊤ : ℝ≥0∞)))).compl
  have hA : ∀ᵐ E ∂PA, E ∈ admissibleActionSet c L :=
    (withDensity_absolutelyContinuous (fullWeightActionLaw hc L) _).ae_le
      (admissibleActionSet_ae hc L)
  have hpair : ∀ᵐ p ∂PA.prod nls004AngleLaw,
      ∀ j : ℕ, QENN L j (g30InverseActionAngle L p) ≠ ⊤ := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := PA) (ν := nls004AngleLaw)).ae hA] with p hp
    exact fun j => (admissible_charge_limit L hc p.1 hp p.2 j).1
  rw [hmu]
  exact (ae_map_iff (g30_inverse_measurable L).aemeasurable hm).mpr hpair

/-- The action-torus charge test is exactly the test under the existing
physical Gibbs measure, using the proved mixture and phase independence. -/
theorem integral_classical_charge (F : Finset ℕ) (f : (F → ℝ) →ᵇ ℝ) :
    ∫ u, f (classicalChargeVector L F u) ∂g30TargetLaw L c =
      ∫ E, classicalDensity L (c := c) E * f (actionChargeVector L F E)
        ∂fullWeightActionLaw hc L := by
  let PA := (fullWeightActionLaw hc L).withDensity
    (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))
  let : IsProbabilityMeasure PA := classical_tilt_probability L hc
  have hmu := (gibbs_node_statement L c hc).2.2.2.2.2.2.2.2.2.2.2.1
  rw [hmu, integral_map (f := fun u : LLFPPeriodPhysicalL2 L => f (classicalChargeVector L F u))
    (g30_inverse_measurable L).aemeasurable
    (f.continuous.measurable.comp (classicalChargeVector_measurable L F)).aestronglyMeasurable]
  change (∫ p, f (classicalChargeVector L F (g30InverseActionAngle L p))
    ∂PA.prod nls004AngleLaw) = _
  have hint : Integrable
      (fun p => f (classicalChargeVector L F (g30InverseActionAngle L p)))
      (PA.prod nls004AngleLaw) :=
    Integrable.of_bound
      ((f.continuous.measurable.comp (classicalChargeVector_measurable L F)).comp
        (g30_inverse_measurable L)).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun p => f.norm_coe_le_norm _)
  rw [integral_prod _ hint]
  change (∫ E, (∫ θ, f (classicalChargeVector L F
    (g30InverseActionAngle L (E, θ))) ∂nls004AngleLaw)
      ∂(fullWeightActionLaw hc L).withDensity
        (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (classicalDensity_measurable L hc).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  simp_rw [classicalChargeVector_phase_eq L hc F E hE]
  rw [integral_const, probReal_univ, one_smul,
    ENNReal.toReal_ofReal (classicalDensity_bounds L hc E).1, smul_eq_mul]

end LiebLiniger.FixedPeriod.S5Charge
