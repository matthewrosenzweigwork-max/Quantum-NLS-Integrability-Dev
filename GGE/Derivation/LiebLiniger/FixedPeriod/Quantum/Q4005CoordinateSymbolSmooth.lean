import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinatePolynomialKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Genuine real smoothness for the actual mixed-degree physical coordinate
kernel symbols, including their complex polynomial coefficients. Source-only
candidate; parent qualification and independent review are required. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The actual coordinate mixed kernel symbol is smooth over the real field,
for all input and output degrees, including zero. -/
theorem coordinateBidegreeKernel_symbol_contDiff {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (a b : Fin d → ℕ) :
    ContDiff ℝ ⊤ (wickKernelPolynomial μ (coordinateBidegreeKernel μ e a b)) := by
  have hc (j : Fin d) : ContDiff ℝ ⊤ (fun u : Lp ℂ 2 μ => inner ℂ (e j) u) := by
    convert ((innerSL ℂ (e j)).restrictScalars ℝ).contDiff using 1
    ext u
    simp only [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
  have hconj (j : Fin d) : ContDiff ℝ ⊤
      (fun u : Lp ℂ 2 μ => conj (inner ℂ (e j) u)) := by
    convert Complex.conjCLE.contDiff.comp (hc j) using 1
    ext u
    simp only [Function.comp_apply, Complex.conjCLE_apply]
  have hp : ContDiff ℝ ⊤ (fun u : Lp ℂ 2 μ =>
      ∏ j : Fin d, (inner ℂ (e j) u) ^ a j) := by
    exact contDiff_prod (fun j _ => (hc j).pow (a j))
  have hq : ContDiff ℝ ⊤ (fun u : Lp ℂ 2 μ =>
      ∏ j : Fin d, (conj (inner ℂ (e j) u)) ^ b j) := by
    exact contDiff_prod (fun j _ => (hconj j).pow (b j))
  have hs : wickKernelPolynomial μ (coordinateBidegreeKernel μ e a b) =
      (fun u => (∏ j : Fin d, (inner ℂ (e j) u) ^ a j) *
        ∏ j : Fin d, (conj (inner ℂ (e j) u)) ^ b j) := by
    funext u
    exact coordinateBidegreeKernel_symbol μ e a b u
  rw [hs]
  exact hp.mul hq

/-- Polynomial coefficients act on the same actual kernel and preserve genuine
real smoothness, with no degree or coefficient restriction. -/
theorem coordinateScaledBidegreeKernel_symbol_contDiff {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (a b : Fin d → ℕ) (c : ℂ) :
    ContDiff ℝ ⊤ (wickKernelPolynomial μ (c • coordinateBidegreeKernel μ e a b)) := by
  let B := coordinateBidegreeKernel μ e a b
  have hs : wickKernelPolynomial μ (c • B) =
      (fun u => c * wickKernelPolynomial μ B u) := by
    funext u
    exact coordinateBidegreeKernel_smul_symbol μ e a b c u
  change ContDiff ℝ ⊤ (wickKernelPolynomial μ (c • B))
  rw [hs]
  exact contDiff_const.mul (coordinateBidegreeKernel_symbol_contDiff μ e a b)

end LiebLiniger.FixedPeriod.Quantum
end
