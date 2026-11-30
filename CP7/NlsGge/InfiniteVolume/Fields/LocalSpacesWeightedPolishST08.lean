import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishLogST08
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportOperators

/-!
# ST-06 (static block): `localLogWeighted_polishSpace_ST08` from nls's `exists_log_multiplication`

Uses `NlsGge.Thermodynamic.LogGaussianLocalization.exists_log_multiplication` (read-only snapshot of
wt/q2 `LogGaussianSupportOperators.lean` and its six `LogGaussianSupport*` prerequisites missing from q3;
SHAs recorded in the ST-06 log) with `χ = ζ_m`, `L = T_{m+1}`, `T = T_m`, `h = 0`.
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume

open NlsGge.Signed

theorem exists_logMultiplierST08 {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ} (hp : 2 < p)
    (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (hσ : 0 < σ) (hσp : σ < p / 2)
    (q : ℝ) :
    ∃ A : ∀ m : ℕ, LogWeightedCircle (evenSeries sc)
        (IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc) q (sys.T (m + 1)) →L[ℂ]
        LogWeightedCircle (evenSeries sc)
          (IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc) q (sys.T m),
      LogMultiplierST08 sys (lt_trans (by norm_num) hp) hsc q A := by
  have key := fun m : ℕ => NlsGge.Thermodynamic.LogGaussianLocalization.exists_log_multiplication
    hp hb hsc hσ hσp (χ := sys.ζ m) ⟨(sys.smooth m), (sys.gevrey m)⟩ (sys.compact m)
    (sys.T_pos m) (sys.T_pos (m + 1)) q 0
  choose A hA using key
  exact ⟨A, fun m f c hc k => (hA m).2 f c hc k⟩

/-- Polishness of the logarithmic local space; the only external dependency is nls's
`exists_log_multiplication` (uncertified helper snapshot). -/
theorem localLogWeighted_polishSpace' {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ}
    (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (hσ : 0 < σ)
    (hσp : σ < p / 2) (q : ℝ) :
    PolishSpace (LocalLogWeighted (evenSeries sc)
      (IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc) q sys) := by
  obtain ⟨A, hA⟩ := exists_logMultiplierST08 sys hp hb hsc hσ hσp q
  exact localLogWeighted_polishSpace_ST08 sys _ hb hsc q A hA

end NlsGge.InfiniteVolume
