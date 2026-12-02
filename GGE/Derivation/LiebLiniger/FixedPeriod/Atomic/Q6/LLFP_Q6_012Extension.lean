import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012Trace

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Zero extension through a concrete isometric inclusion. -/
def extendBy (J : E →L[ℂ] H) (A : E →L[ℂ] E) : H →L[ℂ] H :=
  J ∘L A ∘L J.adjoint

theorem extendBy_mul (J : E →L[ℂ] H)
    (hJ : J.adjoint ∘L J = ContinuousLinearMap.id ℂ E)
    (A B : E →L[ℂ] E) :
    extendBy J (A * B) = extendBy J A * extendBy J B := by
  ext x
  have h := congrArg (fun F : E →L[ℂ] E => F (B (J.adjoint x))) hJ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  simp only [extendBy, ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
  rw [h]

theorem extendBy_star (J : E →L[ℂ] H) (A : E →L[ℂ] E) :
    extendBy J (star A) = star (extendBy J A) := by
  simp only [extendBy, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem extendBy_nonneg (J : E →L[ℂ] H) (A : E →L[ℂ] E) (hA : 0 ≤ A) :
    0 ≤ extendBy J A :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hA).conj_adjoint J)

/-- The actual positive absolute value is preserved under zero extension. -/
theorem extendBy_abs (J : E →L[ℂ] H)
    (hJ : J.adjoint ∘L J = ContinuousLinearMap.id ℂ E)
    (A : E →L[ℂ] E) :
    CFC.abs (extendBy J A) = extendBy J (CFC.abs A) := by
  change CFC.sqrt (star (extendBy J A) * extendBy J A) = _
  apply (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
    (extendBy_nonneg J _ (CFC.abs_nonneg A))).mpr
  rw [← extendBy_mul J hJ, CFC.abs_mul_abs, extendBy_mul J hJ, extendBy_star]

variable (K : Submodule ℂ H) [CompleteSpace K]

/-- Compression to the actual closed subspace by its inclusion and adjoint. -/
def compressOperator (A : H →L[ℂ] H) : K →L[ℂ] K :=
  K.subtypeL.adjoint ∘L A ∘L K.subtypeL

/-- Zero extension from the actual closed subspace. -/
def extendOperator (A : K →L[ℂ] K) : H →L[ℂ] H :=
  extendBy K.subtypeL A

theorem subtype_adjoint_comp :
    K.subtypeL.adjoint ∘L K.subtypeL = ContinuousLinearMap.id ℂ K := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Submodule.adjoint_subtypeL, Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem extendOperator_sub (A B : K →L[ℂ] K) :
    extendOperator K (A - B) = extendOperator K A - extendOperator K B := by
  ext x
  simp [extendOperator, extendBy]

theorem compressOperator_sub (A B : H →L[ℂ] H) :
    compressOperator K (A - B) = compressOperator K A - compressOperator K B := by
  ext x
  simp [compressOperator]

/-- The extension of the compression is the same ambient operator P A P. -/
theorem extend_compressOperator (A : H →L[ℂ] H) :
    extendOperator K (compressOperator K A) =
      K.starProjection ∘L A ∘L K.starProjection := by
  ext x
  simp only [extendOperator, extendBy, compressOperator, ContinuousLinearMap.comp_apply,
    Submodule.adjoint_subtypeL, Submodule.subtypeL_apply,
    Submodule.starProjection_apply]

theorem compressOperator_inner (A : H →L[ℂ] H) (x y : K) :
    inner ℂ x (compressOperator K A y) = inner ℂ (x : H) (A (y : H)) := by
  simp only [compressOperator, ContinuousLinearMap.comp_apply,
    Submodule.adjoint_subtypeL, Submodule.subtypeL_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem extendOperator_inner (A : K →L[ℂ] K) (x : H) :
    inner ℂ x (extendOperator K A x) =
      inner ℂ (K.orthogonalProjectionOnto x) (A (K.orthogonalProjectionOnto x)) := by
  simp only [extendOperator, extendBy, ContinuousLinearMap.comp_apply,
    Submodule.adjoint_subtypeL, Submodule.subtypeL_apply]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm

end LiebLiniger.FixedPeriod.TraceCompression
end
