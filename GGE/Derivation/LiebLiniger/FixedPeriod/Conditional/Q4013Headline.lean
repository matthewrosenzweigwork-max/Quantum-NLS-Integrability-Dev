/-
`LLFP-Q4-013`, abstract headline (CONTRACT-FREE; no Birkhoff/NLS provider): record
`handoff/llfp/ATOMIC_TASKS.json` `LLFP-Q4-013` (source l.1142; frozen SHA-256
`25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561`):
"Let `ν` be supported on compact `K`, let `τ` be `C¹` with `sup_K ‖Dτ‖` finite, and let `b_j → b` in `C¹` uniformly on `K`.
Then `∫ {τ, b_j} dν → ∫ {τ, b} dν`."

The record's proposed shape `poisson_integral_C1_limit (hnu : ν K = 1) (hK : IsCompact K) (hb : UniformC1ConvergesOn bseq b K)` is
matched literally: `ν` is a probability measure on the physical one-particle space `Lp ℂ 2 μ` (Borel σ-algebra), `{·,·}` is the accepted
canonical real Poisson bracket `q4001CanonicalRealPoisson` (real Fréchet derivatives, real Riesz gradients), `τ, b_j, b` are
`C¹` over `ℝ`, and `UniformC1ConvergesOn` is uniform convergence of values AND of real Fréchet derivatives on `K`.
(Only the derivative part is used by the proof, as the record's proof skeleton says.)  The `sup_K ‖Dτ‖ < ∞` hypothesis of the record is
kept in `LLFPQ4013_poisson_integral_C1_limit`; it is automatic for `C¹` `τ` and compact `K` (`_of_compact`).
-/
import LiebLiniger.FixedPeriod.Conditional.Q4013Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod.Quantum
open scoped Topology

section Headline

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- `b_j → b` in `C¹` uniformly on `K`: uniform convergence on `K` of the values and of the real Fréchet derivatives. -/
def LLFPQ4013UniformC1ConvergesOn (bseq : ℕ → Lp ℂ 2 μ → ℂ) (b : Lp ℂ 2 μ → ℂ) (K : Set (Lp ℂ 2 μ)) : Prop :=
  TendstoUniformlyOn bseq b atTop K ∧
    TendstoUniformlyOn (fun j u => fderiv ℝ (bseq j) u) (fun u => fderiv ℝ b u) atTop K

variable [MeasurableSpace (Lp ℂ 2 μ)] [BorelSpace (Lp ℂ 2 μ)]

/-- **`LLFP-Q4-013` (headline, record shape)**: `ν` probability measure with `ν K = 1`, `K` compact, `τ` of class `C¹` with
`sup_K ‖Dτ‖` finite, `b_j → b` in `C¹` uniformly on `K` (all `C¹`); then `∫ {τ, b_j} dν → ∫ {τ, b} dν`. -/
theorem LLFPQ4013_poisson_integral_C1_limit {ν : Measure (Lp ℂ 2 μ)} [IsProbabilityMeasure ν]
    {K : Set (Lp ℂ 2 μ)} (hnu : ν K = 1) (hK : IsCompact K)
    {τ : Lp ℂ 2 μ → ℂ} (hτ : ContDiff ℝ 1 τ) (hτK : BddAbove ((fun u => ‖fderiv ℝ τ u‖) '' K))
    {bseq : ℕ → Lp ℂ 2 μ → ℂ} {b : Lp ℂ 2 μ → ℂ}
    (hbseq : ∀ j, ContDiff ℝ 1 (bseq j)) (hb : ContDiff ℝ 1 b)
    (hconv : LLFPQ4013UniformC1ConvergesOn μ bseq b K) :
    Tendsto (fun j => ∫ u, q4001CanonicalRealPoisson μ τ (bseq j) u ∂ν) atTop
      (𝓝 (∫ u, q4001CanonicalRealPoisson μ τ b u ∂ν)) := by
  obtain ⟨C, hC⟩ := hτK
  exact q4013_tendsto_integral_poisson μ hK ((prob_compl_eq_zero_iff hK.measurableSet).2 hnu) hτ
    (fun u hu => hC ⟨u, hu, rfl⟩) hbseq hb hconv.2

/-- Same, without the (automatic) hypothesis `sup_K ‖Dτ‖ < ∞`: `Dτ` is continuous and `K` compact. -/
theorem LLFPQ4013_poisson_integral_C1_limit_of_compact {ν : Measure (Lp ℂ 2 μ)} [IsProbabilityMeasure ν]
    {K : Set (Lp ℂ 2 μ)} (hnu : ν K = 1) (hK : IsCompact K)
    {τ : Lp ℂ 2 μ → ℂ} (hτ : ContDiff ℝ 1 τ)
    {bseq : ℕ → Lp ℂ 2 μ → ℂ} {b : Lp ℂ 2 μ → ℂ}
    (hbseq : ∀ j, ContDiff ℝ 1 (bseq j)) (hb : ContDiff ℝ 1 b)
    (hconv : LLFPQ4013UniformC1ConvergesOn μ bseq b K) :
    Tendsto (fun j => ∫ u, q4001CanonicalRealPoisson μ τ (bseq j) u ∂ν) atTop
      (𝓝 (∫ u, q4001CanonicalRealPoisson μ τ b u ∂ν)) :=
  LLFPQ4013_poisson_integral_C1_limit μ hnu hK hτ
    (hK.bddAbove_image (hτ.continuous_fderiv one_ne_zero).norm.continuousOn) hbseq hb hconv

/-- Finite-measure form: `ν` finite with `ν Kᶜ = 0` (support in `K`). -/
theorem LLFPQ4013_poisson_integral_C1_limit_finite {ν : Measure (Lp ℂ 2 μ)} [IsFiniteMeasure ν]
    {K : Set (Lp ℂ 2 μ)} (hsupp : ν Kᶜ = 0) (hK : IsCompact K)
    {τ : Lp ℂ 2 μ → ℂ} (hτ : ContDiff ℝ 1 τ)
    {bseq : ℕ → Lp ℂ 2 μ → ℂ} {b : Lp ℂ 2 μ → ℂ}
    (hbseq : ∀ j, ContDiff ℝ 1 (bseq j)) (hb : ContDiff ℝ 1 b)
    (hconv : LLFPQ4013UniformC1ConvergesOn μ bseq b K) :
    Tendsto (fun j => ∫ u, q4001CanonicalRealPoisson μ τ (bseq j) u ∂ν) atTop
      (𝓝 (∫ u, q4001CanonicalRealPoisson μ τ b u ∂ν)) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hτ.continuous_fderiv one_ne_zero).norm.continuousOn
  exact q4013_tendsto_integral_poisson μ hK hsupp hτ (fun u hu => hC ⟨u, hu, rfl⟩) hbseq hb hconv.2

end Headline

end LiebLiniger.FixedPeriod.Conditional
