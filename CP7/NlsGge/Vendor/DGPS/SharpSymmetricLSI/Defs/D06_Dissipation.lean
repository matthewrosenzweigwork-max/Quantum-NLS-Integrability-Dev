/-
Vendored port (CP7 IN-VENDOR-DGPS). Upstream: https://github.com/matthewrosenzweigwork-max/DGPS-LSI-, pin 87250f4c4a04141c93b7bbc20376fa03966a43af.
Original path: closure/SharpSymmetricLSI/Defs/D06_Dissipation.lean. Original SHA-256: 3242b36ec7a302bd630ba2b65b6ae9afa877800297db939d628f5d0612aa9d53.

third-party SLT portions: Apache License 2.0, see NlsGge/Vendor/DGPS/Vendor/SLT/{LICENSE,NOTICE}.
Modified for CP7 (Lean 4.34.1 / Mathlib d13f23b7): import SharpSymmetricLSI.* redirected to NlsGge.Vendor.DGPS.SharpSymmetricLSI.*.
Declaration namespaces and statements are otherwise unchanged.
-/
import NlsGge.Vendor.DGPS.SharpSymmetricLSI.Defs.D05_FreeEnergy

/-!
# D6: free-energy dissipation (1.6)

For a density `ρ` with `√ρ ∈ H^1(m)`:
`D(ρ) = ∫ |2∇√ρ + √ρ ∇(V + W*ρ)|² dm`, `(W*ρ)(x) = ∫ W(x,y) dρ(y)`.
`D(ρ) = ⊤` off this set. `∇(V + W*ρ)` is the weak gradient of the (Lipschitz, under (1.2))
function `V + W*ρ`; its existence is required in the definition (it holds under (1.2)).
-/

open MeasureTheory
open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- The measure `ρ m` with density `ρ` w.r.t. Haar measure. -/
noncomputable def densMeasure (ρ : Torus d → ℝ) : Measure (Torus d) :=
  (haar d).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- `(W*ρ)(x) = ∫ W(x,y) dρ(y)` for a density `ρ` (manuscript (1.6)). -/
noncomputable def convDens (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) (x : Torus d) : ℝ :=
  ∫ y, W x y * ρ y ∂haar d

/-- `(W*ρ)(x) = ∫ W(x,y) dρ(y)` for a measure `ρ`. -/
noncomputable def convMeas (W : Torus d → Torus d → ℝ) (ρ : Measure (Torus d)) (x : Torus d) :
    ℝ :=
  ∫ y, W x y ∂ρ

open Classical in
/-- The dissipation `D(ρ)` (manuscript (1.6)), `⊤` unless `√ρ ∈ H^1(m)`. -/
noncomputable def dissipation (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρ x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρ y)) x k +
      Real.sqrt (ρ x) * weakGrad (fun y => V y + convDens W ρ y) x k) ^ 2) ∂haar d
  else ⊤

end SharpLSI
