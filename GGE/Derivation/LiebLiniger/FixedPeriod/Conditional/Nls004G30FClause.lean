import LiebLiniger.FixedPeriod.Conditional.Nls004G30Data

/-! Original full-energy Fourier and all nonnegative real Sobolev fields for
G30's fixed data. No topology or coefficient hypothesis is changed. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open MeasureTheory Filter Topology NlsGge NlsGge.Pilot
open scoped NNReal

local instance g30AsmFourierPhysicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance g30AsmFourierSobolevMeasurable (s : ℝ) : MeasurableSpace (NlsGge.Sobolev38.SobolevCarrier38 s) := borel _

/-- The complete F clause, including each nonnegative real Sobolev exponent. -/
theorem actualData_fourier (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPNls004FourierClause (actualData L) c where
  energy_hasSum := g30_energy_hasSum (actualData_sourceBindings L) hc
  energy_locally_uniform := g30_energy_locally_uniform (actualData_sourceBindings L) hc
  energy_measurable := g30_energy_measurable (actualData_sourceBindings L) hc
  density_integrable := g30_density_integrable (actualData_sourceBindings L) hc
  raw_positive := g30_raw_positive (actualData_sourceBindings L) hc
  plane_probability := g30_plane_probability (actualData_sourceBindings L) hc
  target_probability := g30TargetLaw_probability L hc
  relative_limit := by
    change Tendsto (nls004RelativePartition (actualData L) c) atTop
      (𝓝 (g30TargetNormalizer L c))
    have heq : nls004RelativePartition (actualData L) c = relativeZL L c :=
      funext (g30_relativePartition_eq (actualData_sourceBindings L) hc)
    rw [heq]
    exact g30Target_relative_limit L hc
  l2_weak := by
    intro f
    simp_rw [g30_fourierPlaneLaw_eq (actualData_sourceBindings L) hc,
      g30_fourierField_eq]
    exact g30Target_l2_weak L hc f
  sobolev_embedding_measurable := g30Sobolev_embedding_measurable L
  sobolev_embedding_coefficients := g30Sobolev_embedding_coefficients L
  sobolev_field_measurable := g30Sobolev_field_measurable L
  sobolev_field_binding := g30Sobolev_field_binding L
  sobolev_target_probability := g30Sobolev_target_probability L hc
  sobolev_target_binding := by
    intro s
    change (g30SobolevTargetLaw L c s).map (g30SobolevEmbedding L s) = g30TargetLaw L c
    rw [g30TargetLaw_eq L hc]
    exact g30Sobolev_target_binding L hc s
  sobolev_weak := by
    intro s f
    simp_rw [g30_fourierPlaneLaw_eq (actualData_sourceBindings L) hc]
    exact g30Sobolev_weak L hc s f

end LiebLiniger.FixedPeriod.Conditional.Nls004
