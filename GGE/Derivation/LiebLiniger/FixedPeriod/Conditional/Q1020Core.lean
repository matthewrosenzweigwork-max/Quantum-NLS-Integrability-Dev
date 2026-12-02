/-
`LLFP-Q1-020` (general, contract-free core): "Weak root convergence gives pointwise Cauchy transforms".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` (the sentence "By `fld:eq:rootmeasure`, the Cauchy
transforms converge to `C_E(zeta) = int (zeta - r)^(-1) sigma_E(dr)`", l.973-975).

If finite positive measures `mu_eps` converge weakly (in mathlib's topology of `FiniteMeasure R`) to a finite measure `sigma`, then
`int (zeta - r)^(-1) d mu_eps -> int (zeta - r)^(-1) d sigma` for every nonreal `zeta`.  The reciprocal kernel
`r |-> (zeta - r)^(-1)` is a bounded continuous complex function on `R`, bounded by `1/|Im zeta|`; weak convergence is tested against
it through `FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto` (equivalently, against its real and imaginary parts).
No contract field and no mass bound is needed (the weak limit forces the masses to converge); a quantitative form is given
(`norm_cauchyTransform_le`: `|C_mu(zeta)| <= mu(R)/|Im zeta|`, the "uniformly bounded by `M/eta`" of the source).
-/
import Mathlib
import LiebLiniger.FixedPeriod.Conditional.Q1023Cauchy

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

section CauchyKernel

-- `cauchyTransform` (`int (zeta - r)^(-1) mu(dr)`) is declared in `Q1023Cauchy` with the identical body
-- (recording wave 3 deduplication, see record-conditional-wave3/RENAME.md).

theorem cauchyKernel_ne_zero {ζ : ℂ} (hz : ζ.im ≠ 0) (r : ℝ) : ζ - (r : ℂ) ≠ 0 := by
  intro h
  apply hz
  have := congrArg Complex.im h
  simpa using this

theorem cauchyKernel_continuous {ζ : ℂ} (hz : ζ.im ≠ 0) : Continuous fun r : ℝ => (ζ - (r : ℂ))⁻¹ :=
  continuous_iff_continuousAt.2 fun r =>
    ((continuous_const.sub Complex.continuous_ofReal).continuousAt).inv₀ (cauchyKernel_ne_zero hz r)

theorem cauchyKernel_norm_le {ζ : ℂ} (hz : ζ.im ≠ 0) (r : ℝ) : ‖(ζ - (r : ℂ))⁻¹‖ ≤ |ζ.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 hz) ?_
  have := Complex.abs_im_le_norm (ζ - (r : ℂ))
  simpa using this

/-- The reciprocal kernel `r |-> (zeta - r)^(-1)` as a bounded continuous function `R -> C` (bound `1/|Im zeta|`). -/
def cauchyKernel (ζ : ℂ) (hz : ζ.im ≠ 0) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun r : ℝ => (ζ - (r : ℂ))⁻¹) (cauchyKernel_continuous hz)
    |ζ.im|⁻¹ (cauchyKernel_norm_le hz)

@[simp] theorem cauchyKernel_apply (ζ : ℂ) (hz : ζ.im ≠ 0) (r : ℝ) : cauchyKernel ζ hz r = (ζ - (r : ℂ))⁻¹ := rfl

end CauchyKernel

section Weak

/-- **`LLFP-Q1-020` (general form).**  If finite measures `mu_i` converge weakly (topology of `FiniteMeasure R`) to the finite measure
`nu` along a filter `l`, then for every nonreal `zeta` the Cauchy transforms `int (zeta - r)^(-1) d mu_i` converge to
`int (zeta - r)^(-1) d nu`. -/
theorem cauchyTransform_tendsto_of_weak {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) {ζ : ℂ} (hz : ζ.im ≠ 0) :
    Tendsto (fun i => ∫ r : ℝ, (ζ - (r : ℂ))⁻¹ ∂(μ i : Measure ℝ)) l (𝓝 (∫ r : ℝ, (ζ - (r : ℂ))⁻¹ ∂(ν : Measure ℝ))) :=
  (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ (cauchyKernel ζ hz)

/-- The same statement in `cauchyTransform` notation. -/
theorem cauchyTransform_tendsto_of_weak' {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) {ζ : ℂ} (hz : ζ.im ≠ 0) :
    Tendsto (fun i => cauchyTransform (μ i : Measure ℝ) ζ) l (𝓝 (cauchyTransform (ν : Measure ℝ) ζ)) :=
  cauchyTransform_tendsto_of_weak hμ hz

/-- Quantitative form (source: "the transforms ... are uniformly bounded by `M/eta`", `eta = |Im zeta|`):
`|int (zeta - r)^(-1) d mu| <= mu(R)/|Im zeta|` for a finite measure. -/
theorem norm_cauchyTransform_le (μ : Measure ℝ) [IsFiniteMeasure μ] {ζ : ℂ} (hz : ζ.im ≠ 0) :
    ‖cauchyTransform μ ζ‖ ≤ μ.real univ * |ζ.im|⁻¹ := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun r : ℝ => (ζ - (r : ℂ))⁻¹)
    (Filter.Eventually.of_forall (cauchyKernel_norm_le hz))
  simpa [cauchyTransform, mul_comm] using this

end Weak

end LiebLiniger.FixedPeriod.Conditional
