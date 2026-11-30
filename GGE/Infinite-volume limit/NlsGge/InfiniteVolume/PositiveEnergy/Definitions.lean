import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.Hierarchy.Positive.Definitions

/-! # CP7 DEF-DAMPED-ENERGIES
Literal nonnegative extended sums of the admitted positive densities. Parameters
are raw real numbers; source applications impose `p ≥ 2`, `a ≥ 0`, `b > 0` and
bounded nonnegative `c`. No signed infinite energy or finiteness assertion occurs.
-/

open scoped ENNReal NNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

noncomputable section

/-- The positive reference coefficient `b^(2j) / ((j!)^p (j+1)^a)`. -/
def weight (p a b : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a))

/-- `e_{p,a,b}`; divergence is `⊤`, including at an individual point. -/
def energy (p a b : ℝ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, weight p a b j * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)

/-- `e_{c,p,a,b}` for the source's bounded nonnegative coefficient sequence. -/
def completedEnergy (c : ℕ → ℝ≥0) (p a b : ℝ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, (c j : ℝ≥0∞) * weight p a b j *
    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)

/-- Absolute physical coefficients above the finite grade `J`; the index is
`j+J`, so zero modes are included when `J=0`. -/
def absoluteEnergy (β : ℕ → ℝ) (a : ℝ) (J : ℕ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (|β (j + J)| / (((j + J : ℕ) : ℝ) + 1) ^ a) *
    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density (j + J) u.toFun x)

end
end NlsGge.InfiniteVolume.PositiveEnergy
