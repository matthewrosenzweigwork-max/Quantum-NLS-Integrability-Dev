import LiebLiniger.FixedPeriod.Quantum.IntrinsicNestedFockTensor

/-! The earned all-sector unitary factors the SAME actual coherent exponential,
coefficient by coefficient. The independent spatial-product theorem is retained
in a separate consumer. No trace or factorization premise is supplied.
SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- Literal product of the kept and added coherent Gaussian monomials. This
retains every pi/epsilon factor because each one-mode wave is unchanged. -/
theorem occupationWave_addCases {d k : ℕ} (ε : ℝ)
    (α : Fin d → ℕ) (γ : Fin k → ℕ) (z : Fin d → ℂ) (w : Fin k → ℂ) :
    occupationWave ε (Fin.addCases α γ) (Fin.addCases z w) =
      occupationWave ε α z * occupationWave ε γ w := by
  unfold occupationWave
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The inverse unitary recovers the actual concatenated spatial occupation. -/
theorem intrinsicNestedFockTensorEquiv_symm_occupation {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (a : AllModeOccupation d) (b : AllModeOccupation k) :
    (intrinsicNestedFockTensorEquiv μ E hE).symm
      (intrinsicNestedTensorOccupationBasis μ E hE (a,b)) =
      intrinsicAllOccupationBasis μ E hE ((allModeOccupationSplitEquiv d k).symm (a,b)) := by
  have hU : intrinsicNestedFockTensorEquiv μ E hE
      (intrinsicAllOccupationBasis μ E hE ((allModeOccupationSplitEquiv d k).symm (a,b))) =
        intrinsicNestedTensorOccupationBasis μ E hE (a,b) := by
    simpa only [intrinsicNestedTensorOccupationBasis, completedOccupationTensorBasis_apply] using
      intrinsicNestedFockTensorEquiv_occupation μ E hE a b
  exact (congrArg (intrinsicNestedFockTensorEquiv μ E hE).symm hU).symm.trans
    ((intrinsicNestedFockTensorEquiv μ E hE).symm_apply_apply _)

/-- A complete Hilbert basis separates vectors by their inner-product
coefficients. The proof runs in the generic Hilbert carrier. -/
private theorem q2003_eq_of_basis_coefficients {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (x y : H)
    (h : ∀ i, inner ℂ (b i) x = inner ℂ (b i) y) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  exact h i

/-- True factorization of the independently defined coherent exponential under
this independently earned all-sector spatial unitary. No fixed-N truncation,
resolution, partial trace or coherent-factorization assumption is present. -/
theorem intrinsicNestedFockTensorEquiv_coherent {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (ε : ℝ) (hε : 0 < ε) (z : Fin d → ℂ) (w : Fin k → ℂ) :
    intrinsicNestedFockTensorEquiv μ E hE
      (intrinsicScaledCoherentVector μ E ε (Fin.addCases z w)) =
      (((intrinsicScaledCoherentVector μ (nestedKeptFrame μ E) ε z) ⊗ₜ[ℂ]
        (intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) ε w) :
        IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
          IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) : IntrinsicNestedFockTensorSpace μ E) := by
  apply q2003_eq_of_basis_coefficients (intrinsicNestedTensorOccupationBasis μ E hE)
  intro a
  rcases a with ⟨a,b⟩
  calc
    _ = inner ℂ (intrinsicAllOccupationBasis μ E hE
          ((allModeOccupationSplitEquiv d k).symm (a,b)))
          (intrinsicScaledCoherentVector μ E ε (Fin.addCases z w)) :=
      intrinsicNestedFockTensorEquiv_coefficient μ E hE _ (a,b)
    _ = occupationWave ε (Fin.addCases a.2.val b.2.val) (Fin.addCases z w) :=
      intrinsicAllOccupation_inner_coherent μ E hE ε hε _ _
    _ = occupationWave ε a.2.val z * occupationWave ε b.2.val w :=
      occupationWave_addCases ε a.2.val b.2.val z w
    _ = _ := by
      simp only [intrinsicNestedTensorOccupationBasis, completedOccupationTensorBasis_apply,
        UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul,
        intrinsicAllOccupation_inner_coherent μ (nestedKeptFrame μ E)
          (nestedKeptFrame_orthonormal μ E hE) ε hε,
        intrinsicAllOccupation_inner_coherent μ (nestedAddedFrame μ E)
          (nestedAddedFrame_orthonormal μ E hE) ε hε]

end LiebLiniger.FixedPeriod.Quantum
end
