import LiebLiniger.FixedPeriod.Quantum.VolterraTransfer
import NlsGge.Spectral.FreeZakharovShabatFundamentalComplexV4

/-! The source's constant gauge conjugates the actual physical coefficient.
This is a local algebraic prerequisite only: it does not identify normalized
fundamental solutions or either monodromy trace.
UNCOMPILED source candidate; the root owns the compiler queue. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

/-- The source gauge CS followed by its explicit inverse SC⁻¹ is identity. -/
theorem transferZsGauge_mul_inv :
    (!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- The same two actual constant matrices also invert in the opposite order. -/
theorem transferZsGauge_inv_mul :
    (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      (!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- Literal coefficient identity on the SAME physical L² input. No smoothness
or pointwise continuity of its chosen representative is assumed. -/
theorem transferSystemCoefficient_eq_gauge_zs (L : ℝ) [Fact (0 < L)]
    (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    (!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      zsCoefficientComplex (transferIntervalPotential L u) (-ζ / 2) x *
      (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
        transferSystemCoefficient L ζ u x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, zsCoefficientComplex,
      transferSystemCoefficient, Complex.I_mul_I, mul_assoc] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- The constant source gauge leaves the trace of every 2×2 matrix unchanged. -/
theorem transferZsGauge_trace (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace ((!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * M *
      (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)) = Matrix.trace M := by
  rw [Matrix.trace_mul_cycle, transferZsGauge_inv_mul, Matrix.one_mul]

end LiebLiniger.FixedPeriod.Quantum
