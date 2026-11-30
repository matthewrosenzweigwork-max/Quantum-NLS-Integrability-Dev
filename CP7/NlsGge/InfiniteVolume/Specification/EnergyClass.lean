import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions

/-!
# DEF-SPEC-CLASS: literal expected-cell energy clause (DRAFT / PARTIAL)


Pending admission of DEF-EXTERIOR and the concrete DEF-LOCAL-KERNEL.
The complete InSpecificationEnergyClass is not replaced by a class with arbitrary
Gaussian references or arbitrary supplied kernels. This module supplies its
literal nonnegative energy clause only, using the one admitted absoluteEnergy.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification

open NlsGge.InfiniteVolume MeasureTheory
open scoped ENNReal NNReal

/-- The physical absolute-coefficient tail energy integrated over the n-th integer
cell. The admitted sum uses grades j+J and hence includes all j≥J. -/
def specificationCellEnergy (β : ℕ → ℝ) (a : ℝ) (J : ℕ)
    (n : ℤ) (u : SmoothLocal) : ℝ≥0∞ :=
  ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), PositiveEnergy.absoluteEnergy β a J u x

/-- Exactly the source's existential uniform expected-cell bound. Its witnesses
may depend on P; it imposes neither stationarity nor a common bound on all laws.
Nonnegative sums and both integrals remain extended quantities throughout. -/
def HasUniformExpectedCellEnergy (p : ℝ) (β : ℕ → ℝ) (P : Measure SmoothLocal) : Prop :=
  ∃ (J : ℕ) (a : ℝ) (M : ℝ≥0), p / 2 < a ∧ a < p - 1 ∧
    ∀ n : ℤ, (∫⁻ u, specificationCellEnergy β a J n u ∂P) ≤ (M : ℝ≥0∞)

end NlsGge.Specification
