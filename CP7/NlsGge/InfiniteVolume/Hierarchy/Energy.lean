import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

/-!
# Hierarchy comparison energy (DEF-HI-ENERGY)


The sum is in `ℝ≥0∞`; no finiteness or real-valued energy is asserted.
The density is exactly the admitted squared graded iterate, with no change
by a total derivative. The coefficient sequence has nonnegative real values;
source consumers additionally impose uniform positive lower and upper bounds,
`2 < aH`, and `0 < rH`.

The derivative norm specializes the admitted DEF-INVERSE-NORMS object to
factorial exponent four. Its weights contain no reference coefficients `c`.
-/

set_option autoImplicit false

open scoped NNReal ENNReal

namespace NlsGge.InfiniteVolume.Hierarchy

/-- Extended nonnegative comparison energy density, with factorial-four weights
and auxiliary damping. The definition includes the term of order zero. -/
noncomputable def positiveEnergy (c : ℕ → ℝ≥0) (aH rH : ℝ)
    (u : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal
    (((c k : ℝ) * rH ^ (2 * k) /
      ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
      NlsGge.Hierarchy.Positive.density k u x)

/-- The hierarchy derivative-norm square is the shared factorial derivative
square at exponent four, including order zero and allowing infinity. -/
noncomputable def factorialNormSq (aH rH : ℝ) (I : Set ℝ)
    (u : SmoothLocal) : ℝ≥0∞ :=
  PositiveEnergy.factorialDerivativeNormSq 4 aH rH I u

/-- Finite domain of the hierarchy derivative norm, using the shared carrier. -/
abbrev FiniteFactorialNorm (aH rH : ℝ) (I : Set ℝ) :=
  PositiveEnergy.FiniteDerivativeNorm 4 aH rH I

/-- The real hierarchy norm is defined only on its finite domain. -/
noncomputable def factorialNorm (aH rH : ℝ) (I : Set ℝ)
    (u : FiniteFactorialNorm aH rH I) : ℝ :=
  PositiveEnergy.factorialDerivativeNorm 4 aH rH I u

end NlsGge.InfiniteVolume.Hierarchy
