import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import NlsGge.Hierarchy.FullEnergyExistenceW01_38

 







set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.HierarchyRiccati.Core

/-- The `j`-th term `alpha_j * Q_j` of the geometric energy on the finite plane. -/
def geomEnergyTerm (b : ℝ) (d : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) (j : ℕ) : ℝ :=
  alpha b d j * localCharge38 (planeReal N z) j

/-- The geometric energy `E_V(z) = ∑' j, alpha_j * Q_j(z)` on the finite plane. -/
def geomEnergy (b : ℝ) (d : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) : ℝ :=
  ∑' j, geomEnergyTerm b d N z j

theorem geomEnergyTerm_def (b : ℝ) (d : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) (j : ℕ) :
    geomEnergyTerm b d N z j = alpha b d j * localCharge38 (planeReal N z) j := rfl

theorem geomEnergy_def (b : ℝ) (d : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) :
    geomEnergy b d N z = ∑' j, geomEnergyTerm b d N z j := rfl

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
