import NlsGge.InfiniteVolume.PositiveEnergy.Definitions

/-! # CP7 DEF-INVERSE-NORMS
All raw norm squares take values in `ℝ≥0∞`. A real derivative norm is available
only on the explicitly finite subtype, never by converting an infinite sum.
The derivative norm is the shared F06 object for NS-10/16/17 and HI-15.+-/

open MeasureTheory
open scoped ENNReal NNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

noncomputable section

/-- The extended factorial derivative-norm square on a spatial set `I`.
No measurability or finiteness is presumed; source uses Borel `I`. -/
def factorialDerivativeNormSq (p a b : ℝ) (I : Set ℝ) (u : SmoothLocal) : ℝ≥0∞ :=
  ∑' j : ℕ, weight p a b j * ∫⁻ x in I,
    ENNReal.ofReal (‖iteratedDeriv j u.toFun x‖ ^ 2)

/-- Smooth fields on which the extended derivative-norm square is finite. -/
def FiniteDerivativeNorm (p a b : ℝ) (I : Set ℝ) :=
  {u : SmoothLocal // factorialDerivativeNormSq p a b I u < ⊤}

/-- The source's real nonnegative norm, formed only on its finite domain. -/
def factorialDerivativeNorm (p a b : ℝ) (I : Set ℝ) (u : FiniteDerivativeNorm p a b I) : ℝ :=
  Real.sqrt ((factorialDerivativeNormSq p a b I u.val).toReal)

/-- The damped pointwise Riccati norm square `R_θ²`. At `θ=1` this is `R_1²`. -/
def riccatiNormSq (p a b θ : ℝ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, weight p a b j * ENNReal.ofReal (θ ^ (2 * j)) *
    ENNReal.ofReal (‖NlsGge.Hierarchy.Positive.riccatiCoefficient u.toFun (j + 1) x‖ ^ 2)

/-- Extended square root `R_θ`; an infinite square remains infinite. -/
def riccatiNorm (p a b θ : ℝ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  (riccatiNormSq p a b θ u x) ^ (1 / 2 : ℝ)

/-- The nonnegative majorant `G_d(t) = ∑_{k≥0} (k+1)t^k/(k!)^d`,
kept extended until convergence is established. -/
def inverseMajorant (d : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) * (t : ℝ) ^ k / (k.factorial : ℝ) ^ d)

end
end NlsGge.InfiniteVolume.PositiveEnergy
