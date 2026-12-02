/-
LLFP-S2-020, generic layer (CONDITIONAL node, support-only, no ledger credit; contract-free, mentions no spectral
object): pass to the limit in the weighted Hilbert pairing.  Frozen source SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561
(`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.472-474, `sp:prop:minimizer`).

For `rho ∈ L^1 ∩ L^2` and any `g ∈ L^2(R)` (in the node `g = T rho` or `g = r rho`):
`∫ g H_delta rho -> ∫ g H rho` as `delta -> 0+`, every pairing integral being a genuine (Lebesgue-integrable) one.
Proof (record skeleton): `|∫ g (H_delta rho - H rho)| <= ‖g‖_2 ‖H_delta rho - H rho‖_2 -> 0` (S2-017 strong `L^2` convergence);
here Cauchy-Schwarz is the continuity of the `L^2` inner product `<G, .>`.
Aux names `LLFPCond_aux_S2020_*`, headlines `LLFPS2020_*`.
-/
import LiebLiniger.FixedPeriod.Spectral.HilbertTransformLimit

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LLFPTruncatedHilbertCandidate

/-- The `L^2(R)` pairing of a function `g ∈ L^2` with an element `F` of `L^2` is `∫ g F` (real scalars). -/
theorem LLFPCond_aux_S2020_inner_eq {g : ℝ → ℝ} (hg : MemLp g 2 volume) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (hg.toLp g) F = ∫ r : ℝ, g r * F r := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with r hr
  rw [hr]
  simp [mul_comm]

/-- **`LLFP-S2-020`, generic form (no contract, no hypothesis beyond the statement).**  For `rho ∈ L^1 ∩ L^2` and `g ∈ L^2`:
the pairings `∫ g H_delta rho` (`delta > 0`) and `∫ g H rho` exist (are Lebesgue integrable), and
`∫ g H_delta rho -> ∫ g H rho` as `delta -> 0+`; here `H rho = realHilbertTransformLp [rho]` (Fourier multiplier
`-i pi sign xi`, S2-014/015/016) and `H_delta rho = realTruncatedHilbert rho delta` the literal truncated integral. -/
theorem LLFPS2020_pairing {ρ g : ℝ → ℝ} (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume) (hg : MemLp g 2 volume) :
    (∀ δ : ℝ, 0 < δ → Integrable (fun r : ℝ => g r * realTruncatedHilbert ρ δ r)) ∧
    Integrable (fun r : ℝ => g r * (realHilbertTransformLp (h₂.toLp ρ) : ℝ → ℝ) r) ∧
    Tendsto (fun δ : ℝ => ∫ r : ℝ, g r * realTruncatedHilbert ρ δ r) (𝓝[>] 0)
      (𝓝 (∫ r : ℝ, g r * (realHilbertTransformLp (h₂.toLp ρ) : ℝ → ℝ) r)) := by
  refine ⟨fun δ hδ => hg.integrable_mul (realTruncatedHilbert_memLp h₁ h₂ hδ),
    hg.integrable_mul (Lp.memLp _), ?_⟩
  have hlim := (real_truncated_hilbert_tendsto_L2 h₁ h₂)
  have hin : Tendsto (fun δ : ℝ => inner ℝ (hg.toLp g) (realTruncatedHilbertLp h₁ h₂ δ)) (𝓝[>] 0)
      (𝓝 (inner ℝ (hg.toLp g) (realHilbertTransformLp (h₂.toLp ρ)))) :=
    (tendsto_const_nhds (x := hg.toLp g)).inner hlim
  rw [LLFPCond_aux_S2020_inner_eq hg] at hin
  refine hin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [LLFPCond_aux_S2020_inner_eq hg]
  refine integral_congr_ae ?_
  filter_upwards [(realTruncatedHilbert_memLp h₁ h₂ hδ).coeFn_toLp] with r hr
  rw [realTruncatedHilbertLp_pos h₁ h₂ hδ, hr]

end LiebLiniger.FixedPeriod.Conditional
