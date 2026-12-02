import NlsGge.Weights.Regularity

/-! Exact reuse bridges for LLFP-S4-002/003. These refer to the full source series,
with arbitrary fixed positive lower and upper coefficient bounds. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod
open NlsGge NlsGge.Weights

/-- The normalized full-weight coefficients form a probability sequence and
have the exact fourth-moment bound used by the LLFP remainder proof. -/
theorem normalized_weight_fourth_moment {c : ℕ → ℝ} (b : CoefficientBounds c)
    (r : ℝ) (hr : 0 < r) :
    (∀ j : ℕ, 0 ≤ probabilityTerm c r j) ∧
    HasSum (probabilityTerm c r) 1 ∧
    Summable (fun j : ℕ => (j : ℝ)^4 * probabilityTerm c r j) ∧
    (∑' j : ℕ, (j : ℝ)^4 * probabilityTerm c r j) ≤ (b.upper / b.lower) * r^2 := by
  exact ⟨probabilityTerm_nonneg b.lower b.upper c b.lower_pos b.lower_le b.le_upper r,
    probabilityTerm_hasSum b.lower b.upper c b.lower_pos b.lower_le b.le_upper r,
    probabilityTerm_fourthMoment_summable b.lower b.upper c b.lower_pos b.lower_le b.le_upper r,
    probabilityTerm_fourthMoment_le b.lower b.upper c b.lower_pos b.lower_le b.le_upper r⟩

/-- The precise logarithmic derivative constant; the hypothesis r>0 is retained. -/
theorem weight_log_derivative {c : ℕ → ℝ} (b : CoefficientBounds c)
    (r : ℝ) (hr : 0 < r) :
    0 ≤ deriv (weight c) r / weight c r ∧
    deriv (weight c) r / weight c r ≤
      2 * (b.upper / b.lower) ^ (1/4 : ℝ) * r ^ (-1/2 : ℝ) := by
  exact ⟨weight_logDerivative_nonneg b.lower b.upper c b.lower_pos b.lower_le b.le_upper r hr,
    weight_logDerivative_le b.lower b.upper c b.lower_pos b.lower_le b.le_upper r hr⟩
end LiebLiniger.FixedPeriod
