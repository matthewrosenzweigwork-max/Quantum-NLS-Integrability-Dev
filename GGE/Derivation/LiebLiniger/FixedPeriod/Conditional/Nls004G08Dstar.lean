import LiebLiniger.FixedPeriod.Conditional.Nls004G08Final
import LiebLiniger.FixedPeriod.Conditional.Nls004G07Repaired

/-! G08 P9: the reserved-coefficient ball bound needed by G10.
Support only; independent source-aware review remains required. -/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot

/-- The same uniform ball estimate applies to the literal reserved base
sequence, whose coefficients lie in `[3 * lo / 4, up]`. -/
theorem geom_G08_dstar (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : BoundedCoefficients lo up, ∀ R : ℝ, 1 ≤ R → ∀ N : ℕ,
      rawBallIntegral b (dstar b d) N R / freeZ b (dstar b d) N ≤
        Real.exp (C * (1 + R) ^ 9) := by
  have hlo' : 0 < 3 * lo / 4 := by positivity
  have hlu' : 3 * lo / 4 ≤ up := by linarith
  obtain ⟨C, hC, hball⟩ := geom_G08 b (3 * lo / 4) up hb hlo' hlu'
  refine ⟨C, hC, fun d R hR N => ?_⟩
  let ds : BoundedCoefficients (3 * lo / 4) up :=
    ⟨dstar b d, hlo', hlu', dstar_bounds d hb⟩
  exact hball ds R hR N

end LiebLiniger.FixedPeriod.Conditional.Nls004
