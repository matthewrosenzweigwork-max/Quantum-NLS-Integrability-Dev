import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_013

 


set_option autoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace LiebLiniger.FixedPeriod.Discharged

open Quantum Conditional Conditional.Nls004 G011

/-- The trace-norm RDM limit for the concrete fixed-period NLS GGE, for all
original coefficient bounds and every fixed positive particle order. -/
theorem LLFPG013_discharged (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ =>
      ‖(if hε : 0 < ε then (ε ^ k) • quantumEnsembleRDM L hc k ε hε else 0) -
        (∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u
          ∂g30TargetLaw L c)‖)
      (𝓝[>] 0) (𝓝 0) :=
  G013.gge_rdm_traceNorm_tendsto L hc k hk

end LiebLiniger.FixedPeriod.Discharged
