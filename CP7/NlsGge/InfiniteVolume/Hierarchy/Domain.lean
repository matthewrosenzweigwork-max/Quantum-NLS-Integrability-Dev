import NlsGge.InfiniteVolume.Hierarchy.Classes

/-!



image.  Registry `DEF-HI-DOMAIN` (proposed `canonicalDomain` / `trajectory`); crosswalk module 171 `Hierarchy/Domain.lean`.
Definitions only.  rev2 (Terra r65): `𝒯` is NOT defined here; it is defined in Trajectory.lean on the domain subtype
only, as the unique preimage, after HI-12's injectivity (no global choice, no off-domain branch).
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal

namespace NlsGge.InfiniteVolume.Hierarchy

/-- `𝒟_H = e₀(𝓗)` -/
def canonicalDomain (c : ℕ → ℝ≥0) (aH : ℝ) : Set NlsGge.InfiniteVolume.SmoothLocal :=
  evaluateZero '' canonicalPathClass c aH

end NlsGge.InfiniteVolume.Hierarchy
