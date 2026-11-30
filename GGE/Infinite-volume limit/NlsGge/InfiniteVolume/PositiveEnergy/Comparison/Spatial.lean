import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.Hierarchy.Positive.Definitions

/-!
# Spatial-weight objects for the nonstationary energy comparison (MO-08 .. MO-12)


(`eq:C07-energy-spatialweight`), the sparse weighted energy `E_c(u;y)` (`eq:C07-energy-sparseweighted`),
the completed sum of the proposition `thm:MO-08` and the quantities `Q_j = V_j²`
(`eq:C07-energy-VQ`).  All integrals of nonnegative functions are `ℝ≥0∞`-valued (`lintegral`), all sums
are `ℝ≥0∞`-valued `tsum`s; real quantities `Q_j`, `V_j` are formed with `toReal` only where the
statements assume finiteness.  The weight `w_j` is the admitted `PositiveEnergy.weight` (DEF-DAMPED-ENERGIES)
and `ρ_{2j}` is the admitted `Hierarchy.Positive.density` (DEF-GRADED-CHARGES).  No `sorry`.
-/
set_option autoImplicit false

open scoped ENNReal NNReal
open MeasureTheory

namespace NlsGge.InfiniteVolume.PositiveEnergy

noncomputable section

/-- The spatial weight `χ_y(x) = exp(-λ √(1+(x-y)²))`. -/
def chiWeight (lam y x : ℝ) : ℝ := Real.exp (-lam * Real.sqrt (1 + (x - y) ^ 2))

/-- `m_λ = ∫ χ_0²` (extended; finiteness is a separate fact). -/
def chiMass (lam : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (chiWeight lam 0 x ^ 2)

/-- `∫_ℝ χ_y² ρ_{2j}(u; x) dx`. -/
def weightedIntegral (lam y : ℝ) (u : ℝ → ℂ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2 * NlsGge.Hierarchy.Positive.density j u x)

/-- The mass integral `∫_ℝ χ_y² |u|²`. -/
def massIntegral (lam y : ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2)

/-- The completed sum `∑_{j ≥ 0} w_j ∫ χ_y² ρ_{2j}` (nonnegative extended reals). -/
def completedSum (p a b lam y : ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' j : ℕ, weight p a b j * weightedIntegral lam y u j

/-- The sparse weighted energy `E_c(u;y) = ∑_{k ≥ 0} c_k w_k ∫ χ_y² ρ_{2k}`. -/
def sparseEnergy (c : ℕ → ℝ≥0) (p a b lam y : ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' k : ℕ, (c k : ℝ≥0∞) * weight p a b k * weightedIntegral lam y u k

/-- `Q_j = w_j ∫ χ_y² ρ_{2j}` as a real number (meaningful when this is finite). -/
def weightedQ (p a b lam y : ℝ) (u : ℝ → ℂ) (j : ℕ) : ℝ :=
  (weight p a b j * weightedIntegral lam y u j).toReal

/-- `V_j = √Q_j`. -/
def weightedV (p a b lam y : ℝ) (u : ℝ → ℂ) (j : ℕ) : ℝ :=
  Real.sqrt (weightedQ p a b lam y u j)

end

end NlsGge.InfiniteVolume.PositiveEnergy
