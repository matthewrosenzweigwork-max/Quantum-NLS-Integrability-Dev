import LiebLiniger.FixedPeriod.Conditional.Nls004Contract
import LiebLiniger.FixedPeriod.Conditional.Nls004Defs

/-! Fixed auxiliary exponent and literal period-scaled bounded base for G30.
Support only: this module does not establish any NLS-004 clause. -/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot

/-- Internal exponent in the geometric Gaussian carrier. -/
def g30Aux : ℝ := 5 / 8

theorem g30Aux_gt : (1 : ℝ) / 2 < g30Aux := by
  norm_num [g30Aux]

theorem g30Aux_lt : g30Aux < (3 : ℝ) / 4 := by
  norm_num [g30Aux]

/-- Literal bounded base c/L; the geometric factor remains separate. -/
def g30Base {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) [Fact (0 < L)] :
    BoundedCoefficients (hc.lower / L) (hc.upper / L) :=
  ⟨fun j => c j / L, div_pos hc.lower_pos (Fact.out : 0 < L),
    div_le_div_of_nonneg_right hc.lower_le_upper (le_of_lt (Fact.out : 0 < L)),
    fun j => ⟨div_le_div_of_nonneg_right (hc.lower_le j) (le_of_lt (Fact.out : 0 < L)),
      div_le_div_of_nonneg_right (hc.le_upper j) (le_of_lt (Fact.out : 0 < L))⟩⟩

theorem g30Base_val {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ)
    [Fact (0 < L)] : (g30Base hc L).val = fun j => c j / L := rfl

end LiebLiniger.FixedPeriod.Conditional.Nls004
