import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveTraceBasisIndependence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Direct diagonal trace of `(I-P)T` for an actual finite orthogonal basis
projection P and a positive operator T with Hilbert--Schmidt positive square
root. Absolute convergence is proved before every complex sum identity. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The genuine positive diagonal is absolutely summable on every complete
Hilbert basis, using the checked positive-square-root criterion. -/
theorem q6013_positiveDiagonal_summable_norm
    (c : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt T)) :
    Summable (fun j : κ => ‖inner ℂ (c j) (T (c j))‖) := by
  have hs := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt c hfinite
  apply hs.congr
  intro j
  have hreal : (((inner ℂ (c j) (T (c j))).re : ℝ) : ℂ) =
      inner ℂ (c j) (T (c j)) :=
    hT.isSymmetric.coe_re_inner_self_apply (c j)
  have hnonneg : 0 ≤ (inner ℂ (c j) (T (c j))).re :=
    hT.re_inner_nonneg_right (c j)
  have hnorm : ‖(((inner ℂ (c j) (T (c j))).re : ℝ) : ℂ)‖ =
      (inner ℂ (c j) (T (c j))).re := Complex.norm_of_nonneg hnonneg
  rw [← hreal, hnorm]
  exact (positiveOperator_sqrt_norm_sq T hT (c j)).symm

/-- The actual complex diagonal sum of a positive operator equals its existing
qualified square-root trace pair, with absolute convergence already earned. -/
theorem q6013_positiveDiagonal_hasSum
    (c : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt T)) :
    HasSum (fun j : κ => inner ℂ (c j) (T (c j)))
      (positiveOperatorTracePair c T (1 : H →L[ℂ] H)) := by
  have hs := (q6013_positiveDiagonal_summable_norm c T hT hfinite).of_norm.hasSum
  have heq : (∑' j : κ, inner ℂ (c j) (T (c j))) =
      positiveOperatorTracePair c T (1 : H →L[ℂ] H) := by
    unfold positiveOperatorTracePair
    apply tsum_congr
    intro j
    simp only [ContinuousLinearMap.one_apply]
    let S : H →L[ℂ] H := CFC.sqrt T
    have hS : S.IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
    have hSsquare : S * S = T :=
      CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
    rw [hS.inner_left_eq_inner_right]
    exact congrArg (fun x : H => inner ℂ (c j) x)
      (congrArg (fun A : H →L[ℂ] H => A (c j)) hSsquare).symm
  exact (congrArg (fun z : ℂ => HasSum (fun j : κ => inner ℂ (c j) (T (c j))) z) heq).mp hs

/-- In every Hilbert basis, the finite-rank correction P*T has an absolutely
convergent diagonal whose sum is the finite sum of the original T diagonals. -/
theorem q6013_finiteProjection_correction_hasSum
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (T : H →L[ℂ] H) (s : Finset ι) :
    HasSum (fun j : κ => inner ℂ (c j) (hilbertBasisFiniteProjection b s (T (c j))))
      (∑ i ∈ s, inner ℂ (b i) (T (b i))) := by
  classical
  have hsingle (i : ι) : HasSum
      (fun j : κ => inner ℂ (c j) (InnerProductSpace.rankOne ℂ (b i) (b i) (T (c j))))
      (inner ℂ (b i) (T (b i))) := by
    have h := c.hasSum_inner_mul_inner (T.adjoint (b i)) (b i)
    convert h using 1
    · funext j
      simp only [InnerProductSpace.rankOne_apply, inner_smul_right]
      rw [← ContinuousLinearMap.adjoint_inner_left T (c j) (b i), mul_comm]
    · exact (ContinuousLinearMap.adjoint_inner_left T (b i) (b i)).symm
  have h := hasSum_sum (fun i (hi : i ∈ s) => hsingle i)
  convert h using 1
  funext j
  simp only [hilbertBasisFiniteProjection, ContinuousLinearMap.sum_apply, inner_sum]

/-- The basis-diagonal series of the actual product `(I-P)T` is absolutely
convergent and equals the already qualified positive trace pair, uniformly
for every choice of the Hilbert basis used to compute the diagonal. -/
theorem q6013_finiteProjection_product_diagonal
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt T)) (s : Finset ι) :
    Summable (fun j : κ => ‖inner ℂ (c j)
      ((1 - hilbertBasisFiniteProjection b s) (T (c j)))‖) ∧
    (∑' j : κ, inner ℂ (c j) ((1 - hilbertBasisFiniteProjection b s) (T (c j)))) =
      positiveOperatorTracePair b T (1 - hilbertBasisFiniteProjection b s) := by
  let P := hilbertBasisFiniteProjection b s
  have hdiag := q6013_positiveDiagonal_hasSum c T hT hfinite
  have hcorr := q6013_finiteProjection_correction_hasSum b c T s
  have hsum := hdiag.sub hcorr
  have hpairP : positiveOperatorTracePair b T P = ∑ i ∈ s, inner ℂ (b i) (T (b i)) := by
    dsimp only [P, hilbertBasisFiniteProjection]
    rw [positiveOperatorTracePair_finset_sum b T hfinite]
    apply Finset.sum_congr rfl
    intro i hi
    exact positiveOperatorTracePair_rankOne b T hT hfinite (b i) (b i)
  have hpairQ : positiveOperatorTracePair b T (1 - P) =
      positiveOperatorTracePair b T (1 : H →L[ℂ] H) - positiveOperatorTracePair b T P := by
    rw [sub_eq_add_neg, positiveOperatorTracePair_add b T _ _ hfinite]
    rw [show -P = (-1 : ℂ) • P by simp,
      positiveOperatorTracePair_smul b T P (-1) hfinite]
    ring
  have htrace : positiveOperatorTracePair c T (1 : H →L[ℂ] H) =
      positiveOperatorTracePair b T (1 : H →L[ℂ] H) :=
    positiveOperatorTracePair_basis_independent c b T 1 hT hfinite
  have hactual : HasSum (fun j : κ => inner ℂ (c j) ((1 - P) (T (c j))))
      (positiveOperatorTracePair b T (1 - P)) := by
    rw [hpairQ, hpairP, ← htrace]
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      inner_sub_right] using hsum
  refine ⟨?_, hactual.tsum_eq⟩
  exact hactual.summable.norm

open scoped Classical in
/-- In the projection basis the product diagonal is the original positive
operator diagonal outside the finite set and vanishes inside it. -/
theorem q6013_finiteProjection_product_diagonal_pointwise
    (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (s : Finset ι) (j : ι) :
    inner ℂ (b j) ((1 - hilbertBasisFiniteProjection b s) (T (b j))) =
      if j ∈ s then 0 else inner ℂ (b j) (T (b j)) := by
  classical
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    inner_sub_right, hilbertBasisFiniteProjection_apply, inner_sum, inner_smul_right]
  by_cases hj : j ∈ s <;> simp [orthonormal_iff_ite.mp b.orthonormal, hj]

end LiebLiniger.FixedPeriod.Quantum

end
