import LiebLiniger.FixedPeriod.Quantum.Q2003FixedCompletedTensorCLM

/-! Composition boundaries for the existing actual unitary tensor maps. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- The continuous map given by the actual inverse full unitary, inverse
nested unitary, completed tensor insertion and actual kept unitary. -/
def q2003UnitaryTensorJoinCLM {P F A B K : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (SC : F ≃ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] UniformSpace.Completion (A ⊗[ℂ] B))
    (SD : P ≃ₗᵢ[ℂ] A) (y : B) : P →L[ℂ] F :=
  (SC.symm : K →L[ℂ] F).comp
    ((U.symm : UniformSpace.Completion (A ⊗[ℂ] B) →L[ℂ] K).comp
      ((q2003FixedCompletedTensorCLM y).comp (SD : P →L[ℂ] A)))

/-- It applies to the same physical elementary tensor and the same unitary
maps; the complete input spaces and arbitrary vector are retained. -/
theorem q2003UnitaryTensorJoinCLM_apply {P F A B K : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (SC : F ≃ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] UniformSpace.Completion (A ⊗[ℂ] B))
    (SD : P ≃ₗᵢ[ℂ] A) (y : B) (x : P) :
    q2003UnitaryTensorJoinCLM SC U SD y x =
      SC.symm (U.symm (((SD x ⊗ₜ[ℂ] y : A ⊗[ℂ] B) :
        UniformSpace.Completion (A ⊗[ℂ] B)))) := by
  simp only [q2003UnitaryTensorJoinCLM, ContinuousLinearMap.comp_apply,
    q2003FixedCompletedTensorCLM_apply] <;> rfl

/-- Actual bounded-operator conjugation by an actual complex unitary. -/
def q2003UnitaryConjugate {P A : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    (U : P ≃ₗᵢ[ℂ] A) (rho : P →L[ℂ] P) : A →L[ℂ] A :=
  (U : P →L[ℂ] A) ∘L rho ∘L (U : P →L[ℂ] A).adjoint

theorem q2003UnitaryConjugate_born {P A : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    (U : P ≃ₗᵢ[ℂ] A) (rho : P →L[ℂ] P) (x : P) :
    inner ℂ (U x) (q2003UnitaryConjugate U rho (U x)) = inner ℂ x (rho x) := by
  have h := U.inner_map_map x (rho x)
  simpa only [q2003UnitaryConjugate, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.coe_coe'',
    U.symm_apply_apply] using h

end LiebLiniger.FixedPeriod.Quantum
end
