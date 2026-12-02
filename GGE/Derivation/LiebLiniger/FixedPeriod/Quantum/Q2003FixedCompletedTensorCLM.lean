import LiebLiniger.FixedPeriod.Quantum.Q2003IntrinsicPositivePartialTraceCore

/-! The actual fixed-right-vector map into the completed Hilbert tensor,
reusing the existing qualified partial-bra operator. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- The genuine completed tensor map x ↦ x⊗y as the adjoint of the
qualified right partial bra; no finite-dimensional restriction is imposed. -/
def q2003FixedCompletedTensorCLM {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (y : B) :
    A →L[ℂ] UniformSpace.Completion (A ⊗[ℂ] B) :=
  (completedTensorRightPartialInner (E := A) y).adjoint

/-- Its action is the original elementary tensor in the completion. -/
theorem q2003FixedCompletedTensorCLM_apply {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (y : B) (x : A) :
    q2003FixedCompletedTensorCLM y x =
      ((x ⊗ₜ[ℂ] y : A ⊗[ℂ] B) : UniformSpace.Completion (A ⊗[ℂ] B)) := by
  simp only [q2003FixedCompletedTensorCLM, completedTensorRightPartialInner,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

end LiebLiniger.FixedPeriod.Quantum
end
