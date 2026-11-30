import Mathlib
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# MO-15 (definitions): localized scalar remainders on the weighted Hilbert space


(`NlsGge.InfiniteVolume.PositiveEnergy.localized_scalar_remainder_tails`, to be stated here once
approved and proved).  This file contains only the DEFINITIONS the statement uses; the weighted
Hilbert carrier is DEF-WEIGHTED (`NlsGge.InfiniteVolume.Fields.Weighted`), reused, not copied:

* `localizedRemainder j φ L u = ∫₀ᴸ φ(x) (ρ_{2j}(u;x) - |u^{(j)}(x)|²) dx`, with `ρ_{2j}` the specified
  positive density `NlsGge.Hierarchy.Positive.density` (DEF-GRADED-CHARGES).
* `weightedRemainder`: the same functional on a weighted coefficient sequence `c`, evaluated on its
  source-facing Fourier series `convexFieldOfCoeffs`.  Its domain is the finite-norm weighted Hilbert space
  `WeightedCircle w L` (real scalars), on which real Fréchet derivatives are Mathlib `HasFDerivAt`
  with continuous real-linear derivative.
-/

set_option autoImplicit false

open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- `R_{j,φ,L}(u) = ∫₀ᴸ φ(x) (ρ_{2j}(u;x) - |u^{(j)}(x)|²) dx`. -/
noncomputable def localizedRemainder (j : ℕ) (φ : ℝ → ℝ) (L : ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..L, φ x *
    (NlsGge.Hierarchy.Positive.density j u x - ‖iteratedDeriv j u x‖ ^ 2)

/-- `R_{j,φ,L}` on the finite-norm weighted Hilbert space of the convex reference `S = evenSeries sc`:
evaluate on the source-facing smooth periodic field `convexFieldOfCoeffs` (DEF-WEIGHTED; smoothness,
periodicity and Fourier recovery are proved there). -/
noncomputable def weightedRemainder {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : NlsGge.Signed.IsConvexReference p b sc) (s : ℝ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (φ : ℝ → ℝ)
    (c : NlsGge.InfiniteVolume.WeightedCircle (NlsGge.InfiniteVolume.convexSobolevWeight hp hS s) L) :
    ℝ :=
  localizedRemainder j φ L (NlsGge.InfiniteVolume.convexFieldOfCoeffs hp hb hS s hL c)

end NlsGge.InfiniteVolume.PositiveEnergy
