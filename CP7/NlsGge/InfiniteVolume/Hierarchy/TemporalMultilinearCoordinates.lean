import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# Coordinate control of finite multilinear derivatives

HI-10: conversion between operator-norm derivative bounds and the finite
coordinate words. The constants depend on the time dimension and derivative
order, with no dependence on the target normed space.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Expansion in the actual orthonormal coordinate basis. -/
theorem multilinear_coordinate_expansion {r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ ι) H)
    (v : Fin r → EuclideanSpace ℝ ι) :
    A v = ∑ w : Fin r → ι,
      (∏ i : Fin r, v i (w i)) •
        A (fun i => EuclideanSpace.basisFun ι ℝ (w i)) := by
  classical
  have he : v = fun i => ∑ j : ι, v i j • EuclideanSpace.basisFun ι ℝ j := by
    funext i
    exact ((EuclideanSpace.basisFun ι ℝ).sum_repr (v i)).symm
  calc
    A v = A (fun i => ∑ j : ι, v i j • EuclideanSpace.basisFun ι ℝ j) := congrArg A he
    _ = ∑ w : Fin r → ι, A (fun i => v i (w i) • EuclideanSpace.basisFun ι ℝ (w i)) :=
      A.toMultilinearMap.map_sum _
    _ = _ := Finset.sum_congr rfl (fun w _ => A.map_smul_univ _ _)

/-- The operator norm is controlled by the sum of the coordinate values. -/
theorem norm_multilinear_le_coordinate_sum {r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ ι) H) :
    ‖A‖ ≤ ∑ w : Fin r → ι, ‖A (fun i => EuclideanSpace.basisFun ι ℝ (w i))‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  rw [multilinear_coordinate_expansion, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro w hw
  rw [norm_smul, norm_prod]
  calc
    _ ≤ (∏ i : Fin r, ‖v i‖) * ‖A (fun i => EuclideanSpace.basisFun ι ℝ (w i))‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => PiLp.norm_apply_le (v i) (w i))
    _ = _ := mul_comm _ _

/-- Squared operator norms cost only the finite number of coordinate words. -/
theorem norm_multilinear_sq_le_coordinate_sum_sq {r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ ι) H) :
    ‖A‖ ^ 2 ≤ (Fintype.card (Fin r → ι) : ℝ) *
      ∑ w : Fin r → ι, ‖A (fun i => EuclideanSpace.basisFun ι ℝ (w i))‖ ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg A) (norm_multilinear_le_coordinate_sum A) 2).trans
    (by simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun w : Fin r → ι => ‖A (fun i => EuclideanSpace.basisFun ι ℝ (w i))‖)))

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
