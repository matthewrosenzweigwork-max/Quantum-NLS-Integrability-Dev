import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishLog
import NlsGge.InfiniteVolume.Fields.FourierLocalization

/-!
# ST-06 (static block): `localConvexWeighted_polishSpace` from ST-07's multiplication clause

Uses `NlsGge.Thermodynamic.GaussianLocalization.exists_convex_multiplication` (FourierLocalization.lean,
read-only, probability's uncertified helper) with `χ = ζ_m`, `L = T_{m+1}`, `T = T_m`, `h = 0`.
Shapes agree exactly (`fun x => χ x * convexFieldOfCoeffs ... (x + h)`).
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume

open NlsGge.Signed

/-- The ST-07 multiplier maps exist for the cutoff system, in the `ConvexMultiplierST07` form. -/
theorem exists_convexMultiplierST07 {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ} (hp : 2 < p)
    (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (hσ : 0 < σ) (hσp : σ < p / 2)
    (s : ℝ) :
    ∃ A : ∀ m : ℕ, WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)
        (sys.T (m + 1)) →L[ℂ]
        WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) (sys.T m),
      ConvexMultiplierST07 sys (lt_trans (by norm_num) hp) hb hsc s A := by
  have key := fun m : ℕ => NlsGge.Thermodynamic.GaussianLocalization.exists_convex_multiplication
    hp hb hsc hσ hσp (χ := sys.ζ m)
    ⟨(sys.smooth m), (sys.gevrey m)⟩ (sys.compact m) (sys.T_pos m) (sys.T_pos (m + 1)) s 0
  choose A hA using key
  exact ⟨A, fun m c n => hA m c n⟩

/-- Polishness of the convex local weighted space; its only external dependency is probability's
`exists_convex_multiplication`. -/
theorem localConvexWeighted_polishSpace' {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ}
    (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (hσ : 0 < σ)
    (hσp : σ < p / 2) (s : ℝ) :
    PolishSpace (LocalSpace sys (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)) := by
  obtain ⟨A, hA⟩ := exists_convexMultiplierST07 sys hp hb hsc hσ hσp s
  exact localConvexWeighted_polishSpace sys _ hb hsc s A hA

end NlsGge.InfiniteVolume
