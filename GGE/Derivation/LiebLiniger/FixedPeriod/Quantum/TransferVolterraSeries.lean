import LiebLiniger.FixedPeriod.Quantum.TransferDysonKernelIntegrals
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolIntegral

/-! The actual centered Volterra trace equals the literal source transfer series.
The finite ordered-integral and SAME physical coefficient identities are proved
in the imported providers; no monodromy or discriminant identity is a premise. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations
variable (L : ℝ) [Fact (0 < L)]

/-- Every actual even endpoint pair is exactly the source coefficient, including
its separate scalar vacuum at degree zero. -/
theorem transferEvenDysonPair_eq_symbolCoefficient (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ) :
    Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0 +
      Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1 =
      transferSymbolCoefficient L ζ r u := by
  cases r with
  | zero =>
      rw [transferSymbolCoefficient_zero]
      change Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) * 1 +
        Complex.exp (Complex.I * ζ * (L : ℂ) / 2) * 1 =
          2 * Complex.cos (ζ * (L : ℂ) / 2)
      rw [mul_one, mul_one, Complex.two_cos]
      have hneg : -Complex.I * ζ * (L : ℂ) / 2 = -(ζ * (L : ℂ) / 2) * Complex.I := by ring
      have hpos : Complex.I * ζ * (L : ℂ) / 2 = (ζ * (L : ℂ) / 2) * Complex.I := by ring
      rw [hneg, hpos, add_comm]
  | succ r =>
      rw [transferInteractionDyson_even00_eq_kernelA_integral,
        transferInteractionDyson_even11_eq_kernelD_integral,
        transferSymbolCoefficient_eq_raw_kernel_integrals L ζ (Nat.succ_pos r) u]
      rfl

/-- Absolute summability is available before combining the two weighted even
series. Each component is a subsequence of the actual L¹ Dyson expansion. -/
theorem transferEvenDysonPair_summable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Summable (fun r : ℕ =>
      Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0 +
      Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1) := by
  have hinj : Function.Injective (fun r : ℕ => 2*r) := by
    intro a b hab
    change 2*a = 2*b at hab
    omega
  have hA : Summable (fun r : ℕ => Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
      genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0) := by
    simpa only [Function.comp_apply] using
      ((transferInteractionDyson_summable L ζ u 0 0).comp_injective hinj).mul_left
        (Complex.exp (-Complex.I * ζ * (L : ℂ) / 2))
  have hD : Summable (fun r : ℕ => Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
      genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1) := by
    simpa only [Function.comp_apply] using
      ((transferInteractionDyson_summable L ζ u 1 1).comp_injective hinj).mul_left
        (Complex.exp (Complex.I * ζ * (L : ℂ) / 2))
  exact hA.add hD

/-- Full unhalved endpoint trace, for the SAME physical L² field on the circle
of mass L, equals the actual convergent coefficient series. -/
theorem transferDysonTrace_eq_transferSymbolSeries (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferDysonTrace L ζ u = transferSymbolSeries L ζ u := by
  have hinj : Function.Injective (fun r : ℕ => 2*r) := by
    intro a b hab
    change 2*a = 2*b at hab
    omega
  have hA : Summable (fun r : ℕ => Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
      genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0) := by
    simpa only [Function.comp_apply] using
      ((transferInteractionDyson_summable L ζ u 0 0).comp_injective hinj).mul_left
        (Complex.exp (-Complex.I * ζ * (L : ℂ) / 2))
  have hD : Summable (fun r : ℕ => Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
      genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1) := by
    simpa only [Function.comp_apply] using
      ((transferInteractionDyson_summable L ζ u 1 1).comp_injective hinj).mul_left
        (Complex.exp (Complex.I * ζ * (L : ℂ) / 2))
  rw [transferDysonTrace_eq_evenInteractionSeries, ← tsum_mul_left, ← tsum_mul_left]
  calc
    _ = ∑' r : ℕ,
        (Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
          genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0 +
        Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
          genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1) :=
      (hA.tsum_add hD).symm
    _ = transferSymbolSeries L ζ u := by
      unfold transferSymbolSeries
      exact tsum_congr (transferEvenDysonPair_eq_symbolCoefficient L ζ u)

end LiebLiniger.FixedPeriod.Quantum
