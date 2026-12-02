import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_004

/-! Concrete author export for LLFP-G-004. Independent review and acceptance
are separate from this proof and its lane-2 compiler diagnostics. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter NlsGge
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Conditional.Nls004
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.S5003
open scoped Topology

namespace LiebLiniger.FixedPeriod.Discharged

@[instance_reducible] private def physicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
attribute [local instance] physicalMeasurable

/-- The GGE Weyl limit for the concrete NLS model and the retained physical
Gibbs measure, for all original coefficient bounds and all physical test fields. -/
theorem LLFPG004_discharged {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
      TraceCompression.diagonalTrace b
        (gge L ε hε c cb * exponentialWeyl (volume : Measure (AddCircle L)) ε f)
      else 0) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂g30TargetLaw L c)) := by
  exact G004.gge_weyl_tendsto cb L f b

end LiebLiniger.FixedPeriod.Discharged
