import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_007PhysicalCircle
import LiebLiniger.FixedPeriod.Quantum.SymmetricSector

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod

/-- The original contact wave in the exact project Fin 2 coordinate Hilbert space,
transported through the canonical measure-preserving two-coordinate map. -/
def contactFinTwoLp (L k C : ℝ) [Fact (0 < L)] :
    Quantum.ProductL2 (volume : Measure (AddCircle L)) (Fin 2) :=
  (Lp.compMeasurePreservingₗᵢ ℂ
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L))
      (measurePreserving_piFinTwo (fun _ : Fin 2 =>
        (volume : Measure (AddCircle L)))))
    (contactTwoParticleLp L k C)

/-- The canonical coordinate regrouping is an isometry, preserving precisely
the physical two-particle norm, with no extra factorial normalization. -/
theorem contactFinTwoLp_norm (L k C : ℝ) [Fact (0 < L)] :
    ‖contactFinTwoLp L k C‖ = ‖contactTwoParticleLp L k C‖ := by
  exact LinearIsometry.norm_map _ _

end LiebLiniger.FixedPeriod
end
