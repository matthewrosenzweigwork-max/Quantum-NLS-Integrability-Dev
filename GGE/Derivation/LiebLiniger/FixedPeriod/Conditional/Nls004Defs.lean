import NlsGge.Sobolev.SourceWeighted
import LiebLiniger.FixedPeriod.Classical.NlsWeightScaling

 













set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot

/-- Geometric coefficient sequence `j ↦ c j * b^(2*j)` (no bound on it is claimed). -/
def geom (b : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ := c j * b ^ (2 * j)

/-- `alpha b c j = c j * b^(2*j) / (j!)^4`. -/
def alpha (b : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ := c j * b ^ (2 * j) / ((Nat.factorial j : ℝ)) ^ 4

/-- The symbol `V r = weight c (b * r)`. -/
def V (b : ℝ) (c : ℕ → ℝ) (r : ℝ) : ℝ := weight c (b * r)

/-- Coordinate rates `a n = V (2 * pi * n)`. -/
def rate (b : ℝ) (c : ℕ → ℝ) (n : ℤ) : ℝ := V b c (2 * Real.pi * (n : ℝ))

/-- The Japanese bracket `jn n = sqrt (1 + n^2)`. -/
def jn (n : ℤ) : ℝ := Real.sqrt (1 + (n : ℝ) ^ 2)

theorem V_def (b : ℝ) (c : ℕ → ℝ) (r : ℝ) : V b c r = weight c (b * r) := rfl

theorem rate_def (b : ℝ) (c : ℕ → ℝ) (n : ℤ) : rate b c n = weight c (b * (2 * Real.pi * (n : ℝ))) := rfl

theorem V_one (c : ℕ → ℝ) (r : ℝ) : V 1 c r = weight c r := by simp [V]

theorem rate_one {lower upper : ℝ} (c : BoundedCoefficients lower upper) (n : ℤ) :
    rate 1 c.val n = sourceRate c n := by simp [rate, V, sourceRate]

end LiebLiniger.FixedPeriod.Conditional.Nls004
