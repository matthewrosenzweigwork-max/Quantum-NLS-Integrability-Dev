/-
CONDITIONAL `LLFP-Q1-020` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Weak root convergence gives pointwise Cauchy transforms".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.973-975 (parent `fld:lem:transferlimit`):
"By `fld:eq:rootmeasure`, the Cauchy transforms converge to `C_E(zeta) = int (zeta - r)^(-1) sigma_E(dr)`", i.e. record statement:
if finite positive measures `mu_eps = eps sum_a delta_{k_a}` converge weakly to `sigma_E` and have mass `<= M`, then
`int (zeta - r)^(-1) d mu_eps -> int (zeta - r)^(-1) d sigma_E` for each nonreal `zeta`.

The general contract-free measure lemma is `Q1020Core.cauchyTransform_tendsto_of_weak`.  Here it is applied to the quantum root
measures `quantumRootMeasure D eps` (S3-035), the weak convergence hypothesis being discharged by the conditional S3-035 headline
`LLFPS3035_conditional` (the only contract is `LLFPExtBirkhoffContract Phi`, taken whole, exactly as S3-035; NO new contract field).
`LLFPQ1020_of_weak` is the record's literal "if" form (weak convergence as a hypothesis, no contract).
-/
import LiebLiniger.FixedPeriod.Conditional.S3035Conditional
import LiebLiniger.FixedPeriod.Conditional.Q1020Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Mass bound of the record: `mu_eps(R) = eps N_eps = M_eps <= M` for every `eps > 0` (`M = D.mass = sum_m E_m`). -/
theorem quantumRootMeasure_univ_le (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    quantumRootMeasure D ε Set.univ ≤ ENNReal.ofReal D.mass := by
  have h0 : 0 ≤ D.mass := tsum_nonneg D.nonnegative
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h0, quantumRootMeasure_univ_toReal D hε]
  exact D.quantumMass_le hε

/-- **`LLFP-Q1-020`, record form (no contract).**  If the finite measures `mu_eps = eps sum_a delta_{k_a^eps}` converge weakly to a
finite measure `nu` along `eps -> 0+`, then for every nonreal `zeta` the Cauchy transforms converge to that of `nu`.  (The mass bound
`mu_eps(R) <= M` holds, `quantumRootMeasure_univ_le`, but is not needed.) -/
theorem LLFPQ1020_of_weak (D : Actions) {ν : FiniteMeasure ℝ}
    (hweak : Tendsto (quantumRootFiniteMeasure D) (𝓝[>] (0 : ℝ)) (𝓝 ν)) {ζ : ℂ} (hz : ζ.im ≠ 0) :
    Tendsto (fun e : ℝ => ∫ r : ℝ, (ζ - (r : ℂ))⁻¹ ∂(quantumRootMeasure D e)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r : ℝ, (ζ - (r : ℂ))⁻¹ ∂(ν : Measure ℝ))) :=
  cauchyTransform_tendsto_of_weak hweak hz

/-- **`LLFP-Q1-020` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (only through the S3-035 hypothesis `hB`; fields really used:
BK5 `sobolev`, BK6 `action`; no new field).
For every nonnegative admissible `E` (`D : Actions`, `M = D.mass`, `M = 0` included), every choice of phases `theta`, with
`sigma_E = reflectedGapMeasure D.L u_E` (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`): the finite measures
`mu_eps = eps sum_{a=1}^{N_eps} delta_{k_a^eps}` have mass `<= M` for all `eps > 0`, and for every nonreal `zeta`
`int (zeta - r)^(-1) d mu_eps -> int (zeta - r)^(-1) d sigma_E` as `eps -> 0+`. -/
theorem LLFPQ1020_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    (∀ ε : ℝ, 0 < ε → quantumRootMeasure D ε Set.univ ≤ ENNReal.ofReal D.mass) ∧
    ∀ ζ : ℂ, ζ.im ≠ 0 →
      Tendsto (fun e : ℝ => ∫ r : ℝ, (ζ - (r : ℂ))⁻¹ ∂(quantumRootMeasure D e)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ r : ℝ, (ζ - (r : ℂ))⁻¹ ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))) := by
  refine ⟨fun ε hε => quantumRootMeasure_univ_le D hε, fun ζ hz => ?_⟩
  obtain ⟨ν, hν, hT⟩ := LLFPS3035_conditional Φ D hB θ
  have h := LLFPQ1020_of_weak D hT hz
  rw [hν] at h
  exact h

/-- The same headline in the `cauchyTransform` notation: `C_{mu_eps}(zeta) -> C_E(zeta)`. -/
theorem LLFPQ1020_conditional_cauchyTransform (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) {ζ : ℂ}
    (hz : ζ.im ≠ 0) :
    Tendsto (fun e : ℝ => cauchyTransform (quantumRootMeasure D e) ζ) (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyTransform (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) ζ)) :=
  (LLFPQ1020_conditional Φ D hB θ).2 ζ hz

/-- Discrete form: `eps sum_{a=1}^{N_eps} (zeta - k_a^eps)^(-1) -> int (zeta - r)^(-1) d sigma_E` (junk value `0` for `eps <= 0`,
irrelevant for the limit along `eps -> 0+`). -/
theorem LLFPQ1020_conditional_sum (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) {ζ : ℂ} (hz : ζ.im ≠ 0) :
    Tendsto (fun e : ℝ => if h : 0 < e then (e : ℂ) * ∑ a : Fin (D.count e), (ζ - (D.roots e h a : ℂ))⁻¹ else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r : ℝ, (ζ - (r : ℂ))⁻¹ ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))) := by
  refine ((LLFPQ1020_conditional Φ D hB θ).2 ζ hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  have := integral_quantumRootMeasure D he' (cauchyKernel ζ hz)
  simp only [cauchyKernel_apply] at this
  rw [this, Complex.real_smul]
  simp only [he', dite_true]

end Headline

end LiebLiniger.FixedPeriod.Conditional
