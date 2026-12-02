import LiebLiniger.FixedPeriod.Atomic.G.G004Mixture
import LiebLiniger.FixedPeriod.Atomic.G.G004Trace

/-!
# LLFP-G-004: GGE Weyl limit with the retained classical mixture

The consolidated manuscript, SHA-256
`25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561`,
line 1224 (`fld:eq:GGEWeyl`). The quantum operator is the existing fixed-period
GGE and the physical law is the existing `g30TargetLaw`, identified by the
accepted NLS-GIBBS statement. `Phi_actual` is used throughout the classical
angle integrals and the discharged eigenstate limit.

The displayed trace is an absolutely convergent trace-class pairing, in an
arbitrary Hilbert basis. The value assigned for nonpositive epsilon is never
used by the right-hand neighborhood filter. All source parameters are arbitrary.
This author proof claims no independent review or campaign acceptance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter NlsGge
open scoped Topology

namespace LiebLiniger.FixedPeriod.G004

open Conditional Conditional.Nls004 Quantum S5003

@[instance_reducible] private def physicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
attribute [local instance] physicalMeasurable

/-- For every fixed positive period, every full-class weight and every physical
test field, the exact GGE Weyl trace tends to the characteristic integral of
the unchanged classical Gibbs law. No Birkhoff or Wigner hypothesis remains. -/
theorem gge_weyl_tendsto {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
      TraceCompression.diagonalTrace b
        (gge L ε hε c cb * exponentialWeyl (volume : Measure (AddCircle L)) ε f)
      else 0) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂g30TargetLaw L c)) := by
  have hlimit := action_weyl_tendsto cb L f
  rw [(classical_weyl_mixture cb L f).2] at hlimit
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  rw [dite_eq_left hε]
  exact (weyl_trace_identity cb L ε hε f b).2.2.2.symm

end LiebLiniger.FixedPeriod.G004
