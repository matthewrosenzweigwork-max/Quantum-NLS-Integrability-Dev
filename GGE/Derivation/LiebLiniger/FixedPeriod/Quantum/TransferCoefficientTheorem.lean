import LiebLiniger.FixedPeriod.Quantum.IntegralKernelHilbertSchmidt
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelCompactness
import LiebLiniger.FixedPeriod.Quantum.ComplexHilbertSchmidtOperatorBound
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientKernelBounds

/-! Q1-004 for the actual fixed-period physical symmetric sector.
The coefficient is the same circle operator constructed from the literal
separately symmetrized transfer kernels, through the unscaled sector unitary.
The only standing instance, Fact (0 < L), records the source period hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Quantum

/-- The source Hilbert--Schmidt, compactness and factorial bound for every
positive degree. No operator, kernel, basis or norm estimate is assumed. -/
theorem transfer_coefficient_hilbertSchmidt_bound
    (L : ℝ) [Fact (0 < L)] (ζ : ℂ) (r : ℕ) (_hr : 1 ≤ r) :
    NlsGge.Pilot.IsComplexHilbertSchmidt (transferCoefficientOperator L ζ r) ∧
      IsCompactOperator (transferCoefficientOperator L ζ r) ∧
      ‖transferCoefficientOperator L ζ r‖ ≤
        NlsGge.Pilot.complexHilbertSchmidtNorm (transferCoefficientOperator L ζ r) ∧
      NlsGge.Pilot.complexHilbertSchmidtNorm (transferCoefficientOperator L ζ r) ≤
        2 * Real.exp (L * |ζ.im| / 2) * L ^ r /
          Real.sqrt (((2 * r).factorial : ℕ) : ℝ) := by
  have hHS := transferCoefficientOperator_hilbertSchmidt L ζ r
  exact ⟨hHS.1, transferCoefficientOperator_isCompact L ζ r,
    norm_le_complexHilbertSchmidtNorm _ hHS.1,
    hHS.2.trans (norm_transferCoefficientKernelL2_le_factorial (Fact.out : 0 < L).le ζ r)⟩

end LiebLiniger.FixedPeriod.Quantum
