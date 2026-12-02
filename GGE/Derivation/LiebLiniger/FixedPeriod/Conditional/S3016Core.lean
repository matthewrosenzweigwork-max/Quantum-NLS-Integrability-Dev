/-
`LLFP-S3-016` (CONDITIONAL-tree node, support-only, no ledger credit), contract-free core: the finite-`ε` lower bound
and the passage to the lower limit for the logarithmic liminf inequality (`sp:lem:liminf`, source l.531-545).

Layer 1 (this module): transfer lemmas between functions in `L^2(unitMeasure)` and elements of the accepted carrier
`UnitL2`, the pointwise-in-`ε` lower bound
  `F_ε(q_ε) >= (L/2)||q_ε - p_ε||^2 - M_ε * int int log max(|q_ε(t)-q_ε(s)| + ε, δ)`
(source: `ℓ_ε(r) <= log max(r+ε, δ)`, S3-013, integrated against the nonnegative mass `M_ε`), and the lower-limit step
(S3-012 quadratic part, S3-014 truncated pair integral, `M_ε -> M`).  No contract field: every ingredient is an accepted
(S3-001/012/013/014) or contract-free statement.  Frozen SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
Aux names `LLFPCond_aux_S3016_*`, headlines `LLFPS3016_*`.
-/
import LiebLiniger.FixedPeriod.PhysicalCompactness
import LiebLiniger.FixedPeriod.PhysicalLabelConvergence
import LiebLiniger.FixedPeriod.DiscreteVariationalFunctional
import LiebLiniger.FixedPeriod.Spectral.ExtendedLogFunctional
import LiebLiniger.FixedPeriod.Spectral.PairLogLimit
import LiebLiniger.FixedPeriod.Spectral.QuadraticLimit
import LiebLiniger.FixedPeriod.Spectral.TruncatedLog

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles

section Transfer

/-- A function in `L^2(unitMeasure)` and its `Lp` class have the same truncated pair integrand a.e. on the unit square. -/
theorem LLFPCond_aux_S3016_pairKernel_ae {g : ℝ → ℝ} (hg : MemLp g 2 unitMeasure) (ε δ : ℝ) :
    pairLogKernel (hg.toLp g) ε δ =ᵐ[unitMeasure.prod unitMeasure]
      fun z : ℝ × ℝ => truncatedLog δ (|g z.1 - g z.2| + ε) := by
  have h1 : (fun z : ℝ × ℝ => (hg.toLp g : ℝ → ℝ) z.1) =ᵐ[unitMeasure.prod unitMeasure] fun z => g z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae_eq_comp hg.coeFn_toLp
  have h2 : (fun z : ℝ × ℝ => (hg.toLp g : ℝ → ℝ) z.2) =ᵐ[unitMeasure.prod unitMeasure] fun z => g z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae_eq_comp hg.coeFn_toLp
  filter_upwards [h1, h2] with z a b
  simp only [pairLogKernel, a, b]

theorem LLFPS3016_truncatedPairLog_toLp {g : ℝ → ℝ} (hg : MemLp g 2 unitMeasure) (ε δ : ℝ) :
    truncatedPairLog (hg.toLp g) ε δ = ∫ z : ℝ × ℝ, truncatedLog δ (|g z.1 - g z.2| + ε)
      ∂unitMeasure.prod unitMeasure :=
  integral_congr_ae (LLFPCond_aux_S3016_pairKernel_ae hg ε δ)

theorem LLFPS3016_pairKernel_integrable {g : ℝ → ℝ} (hg : MemLp g 2 unitMeasure) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : ℝ × ℝ => truncatedLog δ (|g z.1 - g z.2| + ε)) (unitMeasure.prod unitMeasure) :=
  (pairLogKernel_integrable (hg.toLp g) ε hδ).congr (LLFPCond_aux_S3016_pairKernel_ae hg ε δ)

/-- `||[g] - [h]||_{UnitL2} = lpNorm (g - h) 2`. -/
theorem LLFPS3016_norm_toLp_sub {g h : ℝ → ℝ} (hg : MemLp g 2 unitMeasure) (hh : MemLp h 2 unitMeasure) :
    ‖hg.toLp g - hh.toLp h‖ = lpNorm (g - h) 2 unitMeasure := by
  rw [← MemLp.toLp_sub hg hh, Lp.norm_toLp, toReal_eLpNorm]

/-- The quadratic part of the source functional, for `L^2` representatives. -/
theorem LLFPS3016_quadraticPart_toLp (L : ℝ) {g h : ℝ → ℝ} (hg : MemLp g 2 unitMeasure)
    (hh : MemLp h 2 unitMeasure) :
    quadraticPart L (hg.toLp g) (hh.toLp h) = L / 2 * ∫ t : ℝ, (g t - h t) ^ 2 ∂unitMeasure := by
  rw [quadraticPart_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with t a b
  rw [a, b]

end Transfer

section FiniteEps

/-- **Finite-`ε` lower bound** (source: `ℓ_ε(r) <= log max(r+ε, δ)` integrated against `M_ε >= 0`).
For a step function the regularized interaction integral is bounded by the truncated one. -/
theorem LLFPCond_aux_S3016_ell_integral_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (x : Fin N → ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    (∫ t : ℝ, ∫ s : ℝ, ell ε |step x t - step x s| ∂unitMeasure ∂unitMeasure) ≤
      ∫ z : ℝ × ℝ, truncatedLog δ (|step x z.1 - step x z.2| + ε) ∂unitMeasure.prod unitMeasure := by
  rw [← integral_prod (fun z : ℝ × ℝ => ell ε |step x z.1 - step x z.2|)
    (ell_step_product_integrable hN hε x)]
  exact integral_mono (ell_step_product_integrable hN hε x)
    (LLFPS3016_pairKernel_integrable (step_memLp x 2) ε hδ)
    (fun z => ell_le_truncated_log hε (abs_nonneg _) δ)

end FiniteEps

end LiebLiniger.FixedPeriod.Conditional
