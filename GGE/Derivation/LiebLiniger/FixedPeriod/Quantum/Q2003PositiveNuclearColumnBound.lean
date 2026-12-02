import NlsGge.Analysis.ComplexHilbertSchmidtFiniteBasis

/-! Absolute convergence of bounded-observable pairings of actual
square-summable Hilbert columns. This is the initial positive nuclear
duality estimate; no finite-rank or target identity is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveNuclearColumn_bound (v : H) (A : H →L[ℂ] H) :
    ‖inner ℂ v (A v)‖ ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- Absolute summability of the actual arbitrary-decomposition column pair. -/
theorem positiveNuclearSynthesis_columnPair_summable_norm (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (A : H →L[ℂ] H) :
    Summable (fun i => ‖inner ℂ (v i) (A (v i))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => positiveNuclearColumn_bound (v i) A) (hv.mul_left ‖A‖)

end LiebLiniger.FixedPeriod.Quantum

end
