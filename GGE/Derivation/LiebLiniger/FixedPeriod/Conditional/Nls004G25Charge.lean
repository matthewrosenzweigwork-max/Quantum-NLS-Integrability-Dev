import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Conditional.F0007Chain

/-!
# NLS-004 G25: extended nonnegative physical charges

Support only. `QENN` is the literal spectral charge specified by TASKS/REPORT:
its height is extracted from the actual period-L monodromy, its spectral
variable is doubled, and its normalization is 2L/pi. It is defined on every
physical L² field before any integrability assertion or conversion to a real.
The trace theorem identifies it with the independently defined Riccati charge
on smooth periodic representatives. No coefficient or Gibbs premise occurs.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge.Pilot NlsGge.Analysis NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ContDiff

/-- The nonnegative extended physical charge of order `2*j`, with physical
period normalization `2*L/pi` and the actual period-L monodromy height. -/
def QENN (L : ℝ) [Fact (0 < L)] (j : ℕ) (u : PeriodL2 L) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal
    ((2 * L / Real.pi) * ((2 * x) ^ (2 * j) * rescaledPeriodHeight L u x))

/-- Nonnegativity comes from the actual monodromy height, including zero gaps. -/
theorem G25_chargeDensity_nonneg (L : ℝ) [Fact (0 < L)]
    (j : ℕ) (u : PeriodL2 L) (x : ℝ) :
    0 ≤ (2 * L / Real.pi) * ((2 * x) ^ (2 * j) * rescaledPeriodHeight L u x) := by
  have hL : 0 < L := Fact.out
  rw [rescaledPeriodHeight_eq_unit]
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hL.le) Real.pi_pos.le)
    (mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      (div_nonneg (actualGapHeightE02_38_nonneg _ _) hL.le))

/-- The spectral charge equals the extended value of the local Riccati charge
for every smooth periodic representative of the physical L² field. -/
theorem G25_QENN_eq_ofReal_periodLocalCharge (L : ℝ) [Fact (0 < L)]
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L)
    (u : PeriodL2 L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
      AddCircle.liftIoc L 0 U) (j : ℕ) :
    QENN L j u = ENNReal.ofReal (periodLocalCharge L U j) := by
  obtain ⟨hint, htrace⟩ := LLFPF0007_trace_charge_formula L U hU hper u hu j
  unfold QENN
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (2 * L / Real.pi))
    (Filter.Eventually.of_forall (G25_chargeDensity_nonneg L j u)),
    integral_const_mul, ← htrace]

/-- Finiteness is established before `toReal` is identified with the physical
local hierarchy. The representative hypothesis is equality almost everywhere
for physical volume, rather than an equality of arbitrarily chosen functions. -/
theorem G25_QENN_finite_toReal (L : ℝ) [Fact (0 < L)]
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L)
    (u : PeriodL2 L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
      AddCircle.liftIoc L 0 U) (j : ℕ) :
    QENN L j u ≠ ⊤ ∧ (QENN L j u).toReal = periodLocalCharge L U j := by
  have heq := G25_QENN_eq_ofReal_periodLocalCharge L U hU hper u hu j
  have hnonneg : 0 ≤ periodLocalCharge L U j := by
    obtain ⟨hint, htrace⟩ := LLFPF0007_trace_charge_formula L U hU hper u hu j
    rw [htrace, ← integral_const_mul]
    exact integral_nonneg (G25_chargeDensity_nonneg L j u)
  rw [heq, ENNReal.toReal_ofReal hnonneg]
  exact ⟨ENNReal.ofReal_ne_top, rfl⟩

/-- The specified smooth field, with its actual physical-volume L² class. -/
theorem G25_QENN_smooth (L : ℝ) [Fact (0 < L)]
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L) (j : ℕ) :
    QENN L j (smoothPeriodL2 L U hU hper) ≠ ⊤ ∧
      (QENN L j (smoothPeriodL2 L U hU hper)).toReal = periodLocalCharge L U j :=
  G25_QENN_finite_toReal L U hU hper _ (smoothPeriodL2_coeFn L U hU hper) j

end LiebLiniger.FixedPeriod.Conditional.Nls004
