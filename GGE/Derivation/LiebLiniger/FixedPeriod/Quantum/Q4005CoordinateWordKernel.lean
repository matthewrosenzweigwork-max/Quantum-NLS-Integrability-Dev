import LiebLiniger.FixedPeriod.Quantum.FiniteModeMixedKernelSpan
import LiebLiniger.FixedPeriod.Quantum.WickDerivativeOrderedPairing

/-! Actual finite-mode rank-one kernels for arbitrary coordinate words.
Source candidate only: independent review and native/probe gates pending. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private instance coordinateModeComplete {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) :
    CompleteSpace (finiteModeSymmetricSpace μ e n) := by
  change CompleteSpace (symmetricSubspace μ (oneParticleModeSpace μ e) n)
  exact symmetricSubspace_completeSpace μ (oneParticleModeSpace μ e) n

private instance coordinateModeProjection {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) :
    (finiteModeSymmetricSpace μ e n).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (finiteModeSymmetricSpace μ e n)

/-- The actual mixed symmetric mode word belongs to the source mode sector. -/
theorem coordinateMixedTensor_mem {d n : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (f : Fin n → Fin d) :
    symmetricTensorContinuousMultilinear μ n (fun i => e (f i)) ∈
      finiteModeSymmetricSpace μ e n := by
  let v : Fin n → oneParticleModeSpace μ e := fun i =>
    ⟨e (f i), Submodule.subset_span (Set.mem_range_self (f i))⟩
  change symmetricTensorContinuousMultilinear μ n (fun i => (v i : Lp ℂ 2 μ)) ∈
    (Submodule.span ℂ (Set.range (fun w : Fin n → oneParticleModeSpace μ e =>
      symmetricTensorContinuousMultilinear μ n (fun i => (w i : Lp ℂ 2 μ))))).topologicalClosure
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self v))

/-- This rank-one map is literally supported by the two actual mode projections. -/
theorem coordinateMixedRankOne_compression {d p q : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (f : Fin q → Fin d) (g : Fin p → Fin d) :
    let a := symmetricTensorContinuousMultilinear μ q (fun i => e (f i))
    let b := symmetricTensorContinuousMultilinear μ p (fun i => e (g i))
    ((finiteModeSymmetricSpace μ e q).starProjection.comp (InnerProductSpace.rankOne ℂ a b)).comp
        (finiteModeSymmetricSpace μ e p).starProjection = InnerProductSpace.rankOne ℂ a b := by
  dsimp only
  let a := symmetricTensorContinuousMultilinear μ q (fun i => e (f i))
  let b := symmetricTensorContinuousMultilinear μ p (fun i => e (g i))
  have ha : (finiteModeSymmetricSpace μ e q).starProjection a = a :=
    Submodule.starProjection_eq_self_iff.mpr (coordinateMixedTensor_mem μ e f)
  have hb : (finiteModeSymmetricSpace μ e p).starProjection b = b :=
    Submodule.starProjection_eq_self_iff.mpr (coordinateMixedTensor_mem μ e g)
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul]
  rw [← Submodule.inner_starProjection_left_eq_right (finiteModeSymmetricSpace μ e p), hb]
  change inner ℂ b x • (finiteModeSymmetricSpace μ e q).starProjection a = inner ℂ b x • a
  rw [ha]

/-- The Wick symbol is exactly the source coordinate word, with no factorial
or normalization factor and with the conjugate on the output word. -/
theorem coordinateMixedRankOne_wick_symbol {d p q : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (f : Fin q → Fin d) (g : Fin p → Fin d) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (InnerProductSpace.rankOne ℂ
      (symmetricTensorContinuousMultilinear μ q (fun i => e (f i)))
      (symmetricTensorContinuousMultilinear μ p (fun i => e (g i)))) u =
      (∏ i : Fin p, inner ℂ (e (g i)) u) *
        ∏ i : Fin q, conj (inner ℂ (e (f i)) u) := by
  unfold wickKernelPolynomial
  rw [InnerProductSpace.rankOne_apply, inner_smul_right,
    inner_pure_symmetricMixedTensor, inner_symmetricMixedTensor_pure]
  simp only [inner_conj_symm]

end LiebLiniger.FixedPeriod.Quantum
end
