import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinateWordKernel
import LiebLiniger.FixedPeriod.Quantum.RealComplexPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Source candidate: every coordinate polynomial is a finite sum of actual
finite-mode compressed mixed rank-one Wick kernels. Uncompiled. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- Each occurrence of a mode is an actual finite sigma index. -/
abbrev coordinateOccurrence {d : ℕ} (a : Fin d → ℕ) := Σ j : Fin d, Fin (a j)

def coordinateDegree {d : ℕ} (a : Fin d → ℕ) : ℕ := Fintype.card (coordinateOccurrence a)

def coordinateWord {d : ℕ} (a : Fin d → ℕ) : Fin (coordinateDegree a) → Fin d :=
  fun i => ((Fintype.equivFin (coordinateOccurrence a)).symm i).1

/-- The finite word contains each coordinate exactly its prescribed number of times. -/
theorem coordinateWord_prod {d : ℕ} (a : Fin d → ℕ) (z : Fin d → ℂ) :
    (∏ i : Fin (coordinateDegree a), z (coordinateWord a i)) = ∏ j : Fin d, z j ^ a j := by
  classical
  change (∏ i : Fin (coordinateDegree a),
    z (((Fintype.equivFin (coordinateOccurrence a)).symm i).1)) = _
  calc
    _ = ∏ t : coordinateOccurrence a, z t.1 :=
      ((Fintype.equivFin (coordinateOccurrence a)).symm).prod_comp
        (fun t : coordinateOccurrence a => z t.1)
    _ = ∏ j : Fin d, z j ^ a j := by
      rw [Fintype.prod_sigma]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The actual source kernel associated to a bidegree. -/
def coordinateBidegreeKernel {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (a b : Fin d → ℕ) :
    SymmetricSector μ (coordinateDegree a) →L[ℂ] SymmetricSector μ (coordinateDegree b) :=
  InnerProductSpace.rankOne ℂ
    (symmetricTensorContinuousMultilinear μ (coordinateDegree b) (fun i => e (coordinateWord b i)))
    (symmetricTensorContinuousMultilinear μ (coordinateDegree a) (fun i => e (coordinateWord a i)))

/-- One exact source monomial, with actual z_j=⟨e_j,u⟩. -/
theorem coordinateBidegreeKernel_symbol {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (a b : Fin d → ℕ) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (coordinateBidegreeKernel μ e a b) u =
      (∏ j : Fin d, (inner ℂ (e j) u) ^ a j) *
        ∏ j : Fin d, (conj (inner ℂ (e j) u)) ^ b j := by
  unfold coordinateBidegreeKernel
  rw [coordinateMixedRankOne_wick_symbol]
  have ha := coordinateWord_prod a (fun j => inner ℂ (e j) u)
  have hb := coordinateWord_prod b (fun j => conj (inner ℂ (e j) u))
  exact congrArg₂ (fun x y : ℂ => x * y) ha hb

/-- The original polynomial is a finite sum over its literal support of the
same physical kernel symbols. Coefficients are retained exactly. -/
theorem finiteModeTestFunction_eq_coordinateKernel_sum {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (P : FiniteModeTestPolynomial d) (u : Lp ℂ 2 μ) :
    finiteModeTestFunction P (fun j => inner ℂ (e j) u) =
      ∑ γ ∈ P.support, P.coeff γ *
        wickKernelPolynomial μ (coordinateBidegreeKernel μ e
          (fun j => γ (Sum.inl j)) (fun j => γ (Sum.inr j))) u := by
  rw [finiteModeTestFunction_eq_bidegree_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [coordinateBidegreeKernel_symbol]


private instance polynomialCoordinateComplete {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) :
    CompleteSpace (finiteModeSymmetricSpace μ e n) := by
  change CompleteSpace (symmetricSubspace μ (oneParticleModeSpace μ e) n)
  exact symmetricSubspace_completeSpace μ (oneParticleModeSpace μ e) n

private instance polynomialCoordinateProjection {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) :
    (finiteModeSymmetricSpace μ e n).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (finiteModeSymmetricSpace μ e n)

/-- Actual projection compression fixes this exact mixed-coordinate kernel. -/
theorem coordinateBidegreeKernel_compression {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (a b : Fin d → ℕ) :
    ((finiteModeSymmetricSpace μ e (coordinateDegree b)).starProjection.comp
      (coordinateBidegreeKernel μ e a b)).comp
      (finiteModeSymmetricSpace μ e (coordinateDegree a)).starProjection =
        coordinateBidegreeKernel μ e a b := by
  exact coordinateMixedRankOne_compression μ e (coordinateWord b) (coordinateWord a)

/-- Scalar coefficients preserve actual finite-mode projection support. -/
theorem coordinateBidegreeKernel_smul_compression {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (a b : Fin d → ℕ) (c : ℂ) :
    ((finiteModeSymmetricSpace μ e (coordinateDegree b)).starProjection.comp
      (c • coordinateBidegreeKernel μ e a b)).comp
      (finiteModeSymmetricSpace μ e (coordinateDegree a)).starProjection =
        c • coordinateBidegreeKernel μ e a b := by
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun T : SymmetricSector μ (coordinateDegree a) →L[ℂ]
    SymmetricSector μ (coordinateDegree b) => T x) (coordinateBidegreeKernel_compression μ e a b)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul] at h ⊢
  rw [h]

/-- A scalar coefficient becomes the same scalar multiple of the physical kernel. -/
theorem coordinateBidegreeKernel_smul_symbol {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (a b : Fin d → ℕ) (c : ℂ) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (c • coordinateBidegreeKernel μ e a b) u =
      c * wickKernelPolynomial μ (coordinateBidegreeKernel μ e a b) u := by
  simp only [wickKernelPolynomial, ContinuousLinearMap.smul_apply]
  exact inner_smul_right (𝕜 := ℂ) (E := ↥(SymmetricSector μ (coordinateDegree b))) _ _ _

/-- The full literal coordinate polynomial is a finite sum of source Wick
symbols; every coefficient is absorbed in its actual physical kernel. -/
theorem finiteModeTestFunction_eq_scaledCoordinateKernel_sum {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (P : FiniteModeTestPolynomial d) (u : Lp ℂ 2 μ) :
    finiteModeTestFunction P (fun j => inner ℂ (e j) u) =
      ∑ γ ∈ P.support, wickKernelPolynomial μ
        (P.coeff γ • coordinateBidegreeKernel μ e
          (fun j => γ (Sum.inl j)) (fun j => γ (Sum.inr j))) u := by
  rw [finiteModeTestFunction_eq_coordinateKernel_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [coordinateBidegreeKernel_smul_symbol]

end LiebLiniger.FixedPeriod.Quantum
end
