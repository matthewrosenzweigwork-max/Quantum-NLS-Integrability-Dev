import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_010
import LiebLiniger.FixedPeriod.Conditional.Nls004NodeGibbs
import LiebLiniger.FixedPeriod.Discharged.Q6006Discharged

/-! LLFP-G-011, classical side: Fubini for the actual physical Gibbs law.
The unchanged inverse Birkhoff map, reflected actions, full phase law and
Gibbs normalizer are supplied by the accepted NLS-GIBBS export. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.G011
open Quantum Spectral Conditional Conditional.Nls004 Conditional.Nls004Node S5Density G010

local instance physicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance physicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩
local instance angleProbability : IsProbabilityMeasure nls004AngleLaw :=
  (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)

/-- The physical classical ensemble RDM, with no factorial factor. Its
integrability is proved by `classicalEnsembleRDM_eq_integral`. -/
def classicalEnsembleRDM (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ) (k : ℕ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  ∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u ∂g30TargetLaw L c

private theorem classical_slice (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) (hk : 1 ≤ k)
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    Integrable (fun θ => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
      (g30InverseActionAngle L (E, θ))) nls004AngleLaw ∧
    (∫ θ, ‖LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
      (g30InverseActionAngle L (E, θ))‖ ∂nls004AngleLaw) = (∑' m, E m) ^ k ∧
    (∫ θ, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
      (g30InverseActionAngle L (E, θ)) ∂nls004AngleLaw) = classicalRDM L hc k E := by
  have hs := (admissibleActionSet_mass_energy_summable hc L Fact.out E hE).1
  have hm : Measurable (fun θ => g30InverseActionAngle L (E, θ)) :=
    (g30_inverse_measurable L).comp (measurable_const.prodMk measurable_id)
  have hmap : nls004AngleLaw.map (fun θ => g30InverseActionAngle L (E, θ)) =
      LLFPQ6_angleLaw L Phi_actual E :=
    (slice_eq_angleLaw L E hE.1 hs).trans
      (LLFPQ6009_angleLaw_eq L llfp_extBirkhoffContract_of_actual E hE.1 hs).symm
  have htc := LLFPB6_physicalTC_continuous (volume : Measure (AddCircle L)) k hk
  have hcore := Discharged.LLFPQ6006_discharged L hc E hE k hk
  have hi : Integrable (LLFPB6_physicalTC (volume : Measure (AddCircle L)) k)
      (nls004AngleLaw.map (fun θ => g30InverseActionAngle L (E, θ))) := by
    rw [hmap]
    exact hcore.1
  refine ⟨(integrable_map_measure htc.aestronglyMeasurable hm.aemeasurable).mp hi, ?_, ?_⟩
  · rw [← integral_map hm.aemeasurable htc.norm.aestronglyMeasurable, hmap]
    have hn : ∀ᵐ u ∂LLFPQ6_angleLaw L Phi_actual E,
        ‖LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u‖ = (∑' m, E m) ^ k := by
      filter_upwards [LLFPQ6006_angleLaw_norm_sq_ae L
        llfp_extBirkhoffContract_of_actual.toCanonicalMap E ⟨hE.1, hs⟩] with u hu
      rw [LLFPB6_physicalTC_norm, pow_mul, hu]
    have := LLFPQ6006_conditional_probability L llfp_extBirkhoffContract_of_actual E hE.1 hs
    rw [integral_congr_ae hn]
    simp
  · rw [classicalRDM_eq_integral L hc k E hE]
    unfold LLFPQ6006_classicalRDM
    rw [← hmap, integral_map hm.aemeasurable htc.aestronglyMeasurable]

/-- The physical rank-one tensor is integrable under the existing Gibbs law,
and its Bochner integral is the weighted mixture of the actual angle RDMs. -/
theorem classicalEnsembleRDM_eq_integral (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (LLFPB6_physicalTC (volume : Measure (AddCircle L)) k) (g30TargetLaw L c) ∧
    classicalEnsembleRDM L c k =
      ∫ E, weightedClassicalRDM L hc k E ∂fullWeightActionLaw hc L := by
  let PA := (fullWeightActionLaw hc L).withDensity
    (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))
  have htc := LLFPB6_physicalTC_continuous (volume : Measure (AddCircle L)) k hk
  have hmu := (gibbs_node_statement L c hc).2.2.2.2.2.2.2.2.2.2.2.1
  have hw : Integrable (fun E : ℤ → ℝ =>
      classicalDensity L (c := c) E * (∑' m, E m) ^ k) (fullWeightActionLaw hc L) := by
    apply (weighted_classical_integrable L hc k).norm.congr
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    change ‖classicalDensity L (c := c) E • classicalRDM L hc k E‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (classicalDensity_bounds L hc E).1,
      classicalRDM_norm L hc k E hE]
  have hM : Integrable (fun E : ℤ → ℝ => (∑' m, E m) ^ k) PA := by
    apply (integrable_withDensity_iff_integrable_smul'
      (classicalDensity_measurable L hc).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply hw.congr
    exact Filter.Eventually.of_forall fun E => by
      dsimp only
      rw [ENNReal.toReal_ofReal (classicalDensity_bounds L hc E).1, smul_eq_mul]
  have hA : ∀ᵐ E ∂PA, E ∈ admissibleActionSet c L :=
    (withDensity_absolutelyContinuous (fullWeightActionLaw hc L) _).ae_le
      (admissibleActionSet_ae hc L)
  have hp : Integrable (fun p => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
      (g30InverseActionAngle L p)) (PA.prod nls004AngleLaw) := by
    apply (integrable_prod_iff
      (htc.stronglyMeasurable.comp_measurable (g30_inverse_measurable L)).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hA] with E hE
      exact (classical_slice L hc k hk E hE).1
    · apply hM.congr
      filter_upwards [hA] with E hE
      exact (classical_slice L hc k hk E hE).2.1.symm
  have hi : Integrable (LLFPB6_physicalTC (volume : Measure (AddCircle L)) k)
      (g30TargetLaw L c) := by
    apply (congrArg (fun μ : Measure (LLFPPeriodPhysicalL2 L) =>
      Integrable (LLFPB6_physicalTC (volume : Measure (AddCircle L)) k) μ) hmu).mpr
    exact (integrable_map_measure htc.aestronglyMeasurable
      (g30_inverse_measurable L).aemeasurable).mpr hp
  refine ⟨hi, ?_⟩
  unfold classicalEnsembleRDM
  have hmap := (congrArg (fun μ : Measure (LLFPPeriodPhysicalL2 L) =>
    ∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u ∂μ) hmu).trans
      (integral_map (g30_inverse_measurable L).aemeasurable htc.aestronglyMeasurable)
  refine hmap.trans ?_
  change (∫ p, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
    (g30InverseActionAngle L p) ∂PA.prod nls004AngleLaw) = _
  rw [integral_prod _ hp]
  change (∫ E, (∫ θ, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
    (g30InverseActionAngle L (E, θ)) ∂nls004AngleLaw)
      ∂(fullWeightActionLaw hc L).withDensity
        (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (classicalDensity_measurable L hc).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  change (ENNReal.ofReal (classicalDensity L (c := c) E)).toReal • _ =
    classicalDensity L (c := c) E • classicalRDM L hc k E
  rw [ENNReal.toReal_ofReal (classicalDensity_bounds L hc E).1]
  exact congrArg (fun T => classicalDensity L (c := c) E • T)
    (classical_slice L hc k hk E hE).2.2

end LiebLiniger.FixedPeriod.G011
