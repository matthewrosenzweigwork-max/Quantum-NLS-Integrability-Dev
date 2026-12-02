/-
LLFP-S2-013, generic layer (CONDITIONAL node, support-only, no ledger credit; contract-free, mentions no spectral
object): let `rho >= 0` be a bounded integrable density and `T` a measurable function with `T^2 rho` and `r^2 rho`
integrable.  Then `T rho` and `r rho` lie in `L^2(R)` (because `rho^2 <= ‖rho‖_infty rho`), and `|T| rho`, `|r| rho` are
integrable.  Frozen source SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561
(`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.463-464, `sp:prop:minimizer`).
Aux names `LLFPCond_aux_S2013_*`, headlines `LLFPS2013_*`.
-/
import Mathlib

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open scoped ENNReal

/-- `rho^2 <= C rho` for `0 <= rho <= C`: if `g^2 rho` is integrable (and `g` is a.e.-strongly measurable) then `g rho in L^2`. -/
theorem LLFPS2013_memLp_two_mul {ρ g : ℝ → ℝ} {C : ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρC : ∀ r, ρ r ≤ C)
    (hρm : Measurable ρ) (hg : AEStronglyMeasurable g volume) (hg2 : Integrable (fun r => g r ^ 2 * ρ r)) :
    MemLp (fun r => g r * ρ r) 2 volume := by
  have hC : 0 ≤ C := (hρ0 0).trans (hρC 0)
  refine (memLp_two_iff_integrable_sq (hg.mul hρm.aestronglyMeasurable)).2 ?_
  refine Integrable.mono' (hg2.const_mul C) ((hg.mul hρm.aestronglyMeasurable).pow 2) ?_
  refine Filter.Eventually.of_forall fun r => ?_
  have h0 := hρ0 r
  have h1 := hρC r
  have h2 : 0 ≤ g r ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (g r * ρ r) ^ 2 = g r ^ 2 * ρ r * ρ r := by ring
    _ ≤ g r ^ 2 * ρ r * C := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * (g r ^ 2 * ρ r) := by ring

/-- `|g| rho <= (rho + g^2 rho)/2`, so `|g| rho` is integrable when `rho` and `g^2 rho` are. -/
theorem LLFPS2013_integrable_abs_mul {ρ g : ℝ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρm : Measurable ρ)
    (hg : AEStronglyMeasurable g volume) (hρ : Integrable ρ) (hg2 : Integrable (fun r => g r ^ 2 * ρ r)) :
    Integrable (fun r => |g r| * ρ r) := by
  refine Integrable.mono' ((hρ.add hg2).div_const 2) (hg.norm.mul hρm.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun r => ?_
  have h0 := hρ0 r
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) h0)]
  have : |g r| ≤ (1 + g r ^ 2) / 2 := by
    nlinarith [sq_nonneg (|g r| - 1), sq_abs (g r)]
  simp only [Pi.add_apply]
  calc |g r| * ρ r ≤ (1 + g r ^ 2) / 2 * ρ r := mul_le_mul_of_nonneg_right this h0
    _ = (ρ r + g r ^ 2 * ρ r) / 2 := by ring

/-- **The generic statement** of `LLFP-S2-013` (l.463-464): bounded integrable density, `T^2 rho` and `r^2 rho` integrable
`⟹` `T rho, r rho ∈ L^2(R)` and `|T| rho, |r| rho ∈ L^1(R)`.  No contract. -/
theorem LLFPS2013_products {ρ T : ℝ → ℝ} {C : ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρC : ∀ r, ρ r ≤ C)
    (hρm : Measurable ρ) (hρ : Integrable ρ) (hT : AEStronglyMeasurable T volume)
    (hT2 : Integrable (fun r => T r ^ 2 * ρ r)) (hr2 : Integrable (fun r : ℝ => r ^ 2 * ρ r)) :
    MemLp (fun r => T r * ρ r) 2 volume ∧ MemLp (fun r => r * ρ r) 2 volume ∧
    Integrable (fun r => |T r| * ρ r) ∧ Integrable (fun r : ℝ => |r| * ρ r) :=
  ⟨LLFPS2013_memLp_two_mul hρ0 hρC hρm hT hT2,
   LLFPS2013_memLp_two_mul hρ0 hρC hρm measurable_id.aestronglyMeasurable hr2,
   LLFPS2013_integrable_abs_mul hρ0 hρm hT hρ hT2,
   LLFPS2013_integrable_abs_mul hρ0 hρm measurable_id.aestronglyMeasurable hρ hr2⟩

end LiebLiniger.FixedPeriod.Conditional
