import LiebLiniger.FixedPeriod.Discharged.G011Discharged
import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_012

/-! LLFP-G-013: trace-norm convergence of the factorial RDM of the actual
fixed-period quantum GGE to the physical Gibbs rank-one tensor integral.
Source SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561,
lines 1232-1244, with standing conventions at lines 54-128.
This author proof consumes G-011 and G-012; independent review and acceptance
of this node and its prerequisites remain separate gates. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace LiebLiniger.FixedPeriod.G013

open Quantum Conditional Conditional.Nls004 G011

/-- For every positive period, full-class weight and fixed `k ≥ 1`, the
factorially normalized RDM of the concrete quantum GGE converges in trace
norm to the unweighted physical tensor integral under the unchanged Gibbs
law. The extension at nonpositive epsilon is outside the limiting filter.
G-011 supplies integrability and absolute trace-norm summability before its
mixture identities are used. No Birkhoff or Wigner premise remains. -/
theorem gge_rdm_traceNorm_tendsto (L : ℝ) [hL : Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ =>
      ‖(if hε : 0 < ε then (ε ^ k) • quantumEnsembleRDM L hc k ε hε else 0) -
        (∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u
          ∂g30TargetLaw L c)‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hrepresentations := @Discharged.LLFPG011_discharged L hL c hc k hk
  obtain ⟨ε₀, hε₀, hmixture⟩ := hrepresentations.2.2
  have hclassical' :
      G012.classicalRDMIntegral L hc k =
      (∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u
        ∂g30TargetLaw L c) := hrepresentations.2.1.symm
  have hI : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) ε₀ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨ε₀, hε₀, Subset.rfl⟩
  apply (@G012.changing_density_rdm_tendsto L hL c hc k hk).congr'
  filter_upwards [hI] with ε hε
  have hquantumEq : G012.quantumRDMIntegral L hc k ε =
      (if hε : 0 < ε then (ε ^ k) • quantumEnsembleRDM L hc k ε hε else 0) := by
    rw [dite_eq_left hε.1]
    exact (hmixture ε hε).2.2.2.symm
  exact congrArg norm (congrArg₂ (fun X Y :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) => X - Y)
    hquantumEq hclassical')

end LiebLiniger.FixedPeriod.G013
