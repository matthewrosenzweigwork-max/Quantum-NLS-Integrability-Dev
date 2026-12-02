import LiebLiniger.FixedPeriod.Quantum.WickRealContractionKernel
import LiebLiniger.FixedPeriod.Quantum.SymmetricTensorBridges

/-! Source Q4-001 zero-order scalar product prerequisite. This uses the
actual zero-order derivative extensions and literal empty tensor. It does
not assert the first bracket or the compact-kernel Wick product. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem q4001_emptyTensor (u : Lp ℂ 2 μ) :
    mixedTensorL2 μ (fun i : Fin 0 => Fin.elim0 i) = zeroSectorConst μ 1 := by
  have h : (fun i : Fin 0 => (Fin.elim0 i : Lp ℂ 2 μ)) = (fun _ : Fin 0 => u) := by
    funext i
    exact Fin.elim0 i
  rw [h, mixedTensorL2_diagonal, pureTensorL2_zero_eq_one]

/-- The genuine zero-order derivative dot is ordinary scalar multiplication,
including all vacuum degrees, with no nonzero-potential assumption. -/
theorem wickRealDerivativeContraction_zero_mul {r s qb pc : ℕ}
    (A : SymmetricSector μ (r + 0) →L[ℂ] SymmetricSector μ qb)
    (B : SymmetricSector μ pc →L[ℂ] SymmetricSector μ (0 + s))
    (u : Lp ℂ 2 μ) :
    wickRealDerivativeContraction (j := 0) μ A B u =
      wickKernelPolynomial μ A u * wickKernelPolynomial μ B u := by
  have hA := wickInputDerivativeFunctional_real_mixed μ A u
    (fun i : Fin 0 => Fin.elim0 i)
  have hB := wickOutputDerivativeVector_real_mixed μ B u
    (fun i : Fin 0 => Fin.elim0 i)
  rw [q4001_emptyTensor μ u] at hA hB
  simp only [wickIteratedRealWirtingerInput_zero,
    wickIteratedRealWirtingerOutput_zero] at hA hB
  obtain ⟨c, hc⟩ := zeroSectorConst_surjective μ (wickOutputDerivativeVector (j := 0) μ B u u)
  have hone : inner ℂ (zeroSectorConst μ 1) (zeroSectorConst μ 1) = (1 : ℂ) := by
    simpa using (zeroSectorConst μ).inner_map_map (1 : ℂ) (1 : ℂ)
  have hscale : zeroSectorConst μ c = c • zeroSectorConst μ 1 := by
    rw [← map_smul]
    simp only [smul_eq_mul, mul_one]
  have hcB : c = wickKernelPolynomial μ B u := by
    rw [← hc, hscale, inner_smul_left, hone] at hB
    simpa only [mul_one, map_star, star_star, starRingEnd_self_apply] using hB
  change wickInputDerivativeFunctional (j := 0) μ A u u
    (wickOutputDerivativeVector (j := 0) μ B u u) = _
  rw [← hc, hscale, map_smul, ← hA, smul_eq_mul, hcB, mul_comm]

end LiebLiniger.FixedPeriod.Quantum
end
