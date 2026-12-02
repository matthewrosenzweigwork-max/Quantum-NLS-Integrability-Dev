import LiebLiniger.FixedPeriod.Quantum.OccupationLabels
import LiebLiniger.FixedPeriod.Quantum.NestedPhysicalNormalization

/-! Literal head/tail occupation concatenation extracted unchanged from the
actual nested physical occupation-product source. -/
noncomputable section
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- Literal head/tail occupation concatenation on the original realized-word
carrier, whose existence is earned from its exact total particle count. -/
def nestedOccupationConcat {p q d k : ℕ}
    (α : RealizedOccupation p d) (γ : RealizedOccupation q k) :
    RealizedOccupation (p + q) (d + k) :=
  ⟨Fin.addCases α.val γ.val,
    (exists_occupationWordCount_iff _).mpr (realizedOccupation_addCases_sum α γ)⟩

end LiebLiniger.FixedPeriod.Quantum
end
