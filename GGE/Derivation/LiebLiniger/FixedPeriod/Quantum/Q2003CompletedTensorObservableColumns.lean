import LiebLiniger.FixedPeriod.Quantum.Q2003IntrinsicPositivePartialTraceCore
import LiebLiniger.FixedPeriod.Quantum.PhysicalOccupationMatrixUnit
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Genuine completed A tensorId acts columnwise on actual right partial bras;
complete tensor cross-Parseval yields its arbitrary bounded quadratic pairing.
All complex sum exchanges use genuine summability first. SOURCE ONLY. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {E F ι κ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Actual right bra on an elementary tensor, without any finite factor. -/
theorem completedTensorRightPartialInner_tmul (y : F) (u : E) (w : F) :
    completedTensorRightPartialInner (E := E) y
      (((u ⊗ₜ[ℂ] w : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)) =
      inner ℂ y w • u := by
  apply ext_inner_left ℂ
  intro x
  rw [completedTensorRightPartialInner_inner, UniformSpace.Completion.inner_coe,
    TensorProduct.inner_tmul, inner_smul_right]
  exact mul_comm _ _

/-- Earned columnwise action of the ACTUAL completed A tensorId; no partial
trace or tensor-factorization premise. Dense pure tensors determine the maps. -/
theorem completedTensorRightPartialInner_leftObservable (A : E →L[ℂ] E) (y : F)
    (v : UniformSpace.Completion (E ⊗[ℂ] F)) :
    completedTensorRightPartialInner (E := E) y (completedTensorLeftObservable A v) =
      A (completedTensorRightPartialInner (E := E) y v) := by
  refine UniformSpace.Completion.induction_on v
    (p := fun v => completedTensorRightPartialInner (E := E) y
      (completedTensorLeftObservable A v) = A (completedTensorRightPartialInner (E := E) y v))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [UniformSpace.Completion.coe_zero, map_zero]
  | tmul u w =>
      rw [completedTensorLeftObservable_tmul, completedTensorRightPartialInner_tmul,
        completedTensorRightPartialInner_tmul, map_smul]
  | add a b ha hb =>
      simp only [UniformSpace.Completion.coe_add, map_add, ha, hb]

/-- Actual every-bounded-observable tensor expectation is the sum of its
true added-occupation columns. Complete tensor Parseval earns complex
summability BEFORE regrouping; no finite-rank approximation is assumed. -/
theorem completedTensorLeftObservable_inner_eq_columns
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F)
    (A : E →L[ℂ] E) (v : UniformSpace.Completion (E ⊗[ℂ] F)) :
    inner ℂ v (completedTensorLeftObservable A v) =
      ∑' gamma : κ, inner ℂ (completedTensorRightPartialInner (E := E) (c gamma) v)
        (A (completedTensorRightPartialInner (E := E) (c gamma) v)) := by
  let T := completedOccupationTensorBasis b c
  let B := completedTensorLeftObservable (F := F) A
  let f := fun p : ι × κ => inner ℂ v (T p) * inner ℂ (T p) (B v)
  have hs : Summable f := T.summable_inner_mul_inner v (B v)
  have habs : Summable (fun p => ‖f p‖) := hs.norm
  calc
    _ = ∑' p : ι × κ, f p := (T.tsum_inner_mul_inner v (B v)).symm
    _ = ∑' p : κ × ι, f p.swap := ((Equiv.prodComm κ ι).tsum_eq f).symm
    _ = ∑' gamma : κ, ∑' a : ι, f (a,gamma) :=
      hs.prod_symm.tsum_prod' hs.prod_symm.prod_factor
    _ = _ := by
      apply tsum_congr
      intro gamma
      calc
        _ = ∑' a : ι, inner ℂ
            (completedTensorRightPartialInner (E := E) (c gamma) v) (b a) *
            inner ℂ (b a) (A (completedTensorRightPartialInner (E := E) (c gamma) v)) := by
          apply tsum_congr
          intro a
          dsimp only [f, T, B]
          rw [completedOccupationTensorBasis_apply]
          have hleft : inner ℂ v
              (((b a ⊗ₜ[ℂ] c gamma : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)) =
              inner ℂ (completedTensorRightPartialInner (E := E) (c gamma) v) (b a) := by
            rw [← inner_conj_symm (𝕜 := ℂ) v _,
              ← completedTensorRightPartialInner_inner, inner_conj_symm]
          rw [hleft, ← completedTensorRightPartialInner_inner,
            completedTensorRightPartialInner_leftObservable]
        _ = _ := b.tsum_inner_mul_inner _ _

end LiebLiniger.FixedPeriod.Quantum

end
