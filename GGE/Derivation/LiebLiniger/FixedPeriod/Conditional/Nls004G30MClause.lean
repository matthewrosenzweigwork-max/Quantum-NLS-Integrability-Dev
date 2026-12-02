import LiebLiniger.FixedPeriod.Conditional.Nls004G30Data
import LiebLiniger.FixedPeriod.Conditional.Nls004G24

/-! The same Fourier target as the period-L action-angle mixture.
Action dilation and phase reflection are explicit. Support only. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Spectral
open scoped ENNReal

local instance (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩

/-- Density pushforward, with the density pulled back along the same map. -/
theorem g30_map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA),
    withDensity_apply _ hA, setLIntegral_map hA hg hf]
  rfl

/-- The literal physical action law dilates to the geometric PW law. -/
theorem g30_actionLaw_scale (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) :
    (fullWeightActionLaw hc L).map (fun E : LLFPNls004Actions => fun n => L * E n) =
      PW (1 / L) (g30Base hc L) :=
  fullWeightActionLaw_map_mul L Fact.out hc

/-- Weighted actions and the reflected normalized phase law transport jointly. -/
theorem g30_weighted_joint_scale (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) :
    ((((fullWeightActionLaw hc L).withDensity (fun E =>
      ENNReal.ofReal (Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c))).prod
        nls004AngleLaw).map
          (fun p : LLFPNls004Actions × LLFPNls004Angles =>
            (fun n => L * p.1 n, fun n => p.2 (-n)))) =
      (((PW (1 / L) (g30Base hc L)).withDensity (fun E =>
        ENNReal.ofReal (Real.exp (-Rcl (1 / L) (g30Base hc L).val E) /
          geomCandidateZ (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L) g30Aux))).prod
            NlsTwo.circlePhaseLaw) := by
  letI : IsProbabilityMeasure nls004AngleLaw :=
    (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)
  have hS : Measurable (fun E : LLFPNls004Actions => fun n => L * E n) := by fun_prop
  have hR : Measurable (fun θ : LLFPNls004Angles => fun n => θ (-n)) := by fun_prop
  have hg : Measurable (fun E : LLFPNls004Actions =>
      ENNReal.ofReal (Real.exp (-Rcl (1 / L) (g30Base hc L).val E) /
        geomCandidateZ (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L) g30Aux)) :=
    ((((G23_iii (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L)).1).neg.exp.div_const _).ennreal_ofReal)
  change Measure.map (Prod.map (fun E : LLFPNls004Actions => fun n => L * E n)
    (fun θ : LLFPNls004Angles => fun n => θ (-n))) _ = _
  rw [← Measure.map_prod_map _ _ hS hR, g30_angleLaw_reflect]
  rw [g30TargetNormalizer_eq L hc]
  change (((fullWeightActionLaw hc L).withDensity
    ((fun E : LLFPNls004Actions => ENNReal.ofReal
      (Real.exp (-Rcl (1 / L) (g30Base hc L).val E) /
        geomCandidateZ (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L) g30Aux)) ∘
      (fun E : LLFPNls004Actions => fun n => L * E n))).map _).prod _ = _
  rw [g30_map_density_comp _ hS hg, g30_actionLaw_scale L hc]
  rfl

/-- The M clause uses the fixed data, the same inverse and the same normalizer. -/
theorem actualData_physicalLaw (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPNls004PhysicalLawClause (actualData L) c hc := by
  constructor
  change g30TargetLaw L c = _
  rw [g30TargetLaw_eq L hc,
    G24_law (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L)
      g30Aux g30Aux_gt g30Aux_lt,
    Measure.map_map (continuous_g30U L).measurable G23_ii.1,
    ← g30_weighted_joint_scale L hc,
    Measure.map_map ((continuous_g30U L).measurable.comp G23_ii.1)
      (by fun_prop : Measurable (fun p : LLFPNls004Actions × LLFPNls004Angles =>
        (fun n => L * p.1 n, fun n => p.2 (-n))))]
  apply congrArg (fun f => Measure.map f _)
  funext p
  change g30U L (inverseActionAngle (fun n => L * p.1 n, fun n => p.2 (-n))) =
    g30InverseActionAngle L p
  simpa only [g30U, LLFPCond_aux_F6_c, Complex.ofReal_inv] using
    (g30_inverse_unit_bridge L p).symm

end LiebLiniger.FixedPeriod.Conditional.Nls004
