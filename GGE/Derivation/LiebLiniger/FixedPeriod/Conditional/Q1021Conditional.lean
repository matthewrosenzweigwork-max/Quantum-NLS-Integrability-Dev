/-
CONDITIONAL `LLFP-Q1-021` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Finite-net upgrade to locally uniform Cauchy convergence".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.973-975 (parent `fld:lem:transferlimit`):
on each compact `K subset C \ R` with distance `eta > 0` from `R`, `C_eps(zeta) = int (zeta - r)^(-1) d mu_eps` converges uniformly to
`C_E`; for all `eps`, `|C_eps| <= M/eta` and the local derivative bound is `M/eta^2`.

The general contract-free measure lemmas are in `Q1021Core`.  Here they are applied to the quantum root measures
`quantumRootMeasure D eps` (S3-035); the weak convergence is supplied by the conditional Q1-020 / S3-035 inputs
(`hB : LLFPExtBirkhoffContract Phi`, taken whole exactly as in S3-035 / Q1-020; NO new contract field).
`LLFPQ1021_of_weak` is the literal "if weak convergence" form with no contract.
-/
import LiebLiniger.FixedPeriod.Conditional.Q1020Conditional
import LiebLiniger.FixedPeriod.Conditional.Q1021Core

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

/-- Real form of the mass bound: `mu_eps(R) <= M = D.mass` for every `eps > 0`. -/
theorem quantumRootMeasure_real_univ_le (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    (quantumRootMeasure D ε).real Set.univ ≤ D.mass := by
  rw [measureReal_def, quantumRootMeasure_univ_toReal D hε]
  exact D.quantumMass_le hε

/-- **Uniform bounds for every `eps > 0`** (no contract): for `eta > 0` and `|Im zeta|, |Im w| >= eta`,
`|C_eps(zeta)| <= M/eta`, `|C_eps(zeta) - C_eps(w)| <= M |zeta - w| / eta^2` (resolvent difference, valid across the two
half planes) and `C_eps` is complex differentiable at `zeta` with a derivative of norm `<= M/eta^2`. -/
theorem quantumRoot_cauchy_bounds (D : Actions) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : η ≤ |z.im|) :
    ‖cauchyTransform (quantumRootMeasure D ε) z‖ ≤ D.mass / η ∧
    (∀ w : ℂ, η ≤ |w.im| →
      ‖cauchyTransform (quantumRootMeasure D ε) z - cauchyTransform (quantumRootMeasure D ε) w‖
        ≤ D.mass * ‖z - w‖ / η ^ 2) ∧
    ∃ d : ℂ, HasDerivAt (cauchyTransform (quantumRootMeasure D ε)) d z ∧ ‖d‖ ≤ D.mass / η ^ 2 :=
  ⟨norm_cauchyTransform_le_of_mass _ hη (quantumRootMeasure_real_univ_le D hε) hz,
    fun _ hw => norm_cauchyTransform_sub_le_of_mass _ hη (quantumRootMeasure_real_univ_le D hε) hz hw,
    cauchyTransform_deriv_of_mass _ hη (quantumRootMeasure_real_univ_le D hε) hz⟩

/-- **`LLFP-Q1-021`, record "if" form (no contract).**  If `mu_eps` converge weakly to a finite measure `nu` as `eps -> 0+`, then
`C_eps -> C_nu` uniformly on every compact `K` with `|Im| >= eta > 0` on `K`, and locally uniformly on `{Im != 0}`. -/
theorem LLFPQ1021_of_weak (D : Actions) {ν : FiniteMeasure ℝ}
    (hweak : Tendsto (quantumRootFiniteMeasure D) (𝓝[>] (0 : ℝ)) (𝓝 ν)) :
    (∀ (η : ℝ), 0 < η → ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, η ≤ |z.im|) →
      TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => cauchyTransform (quantumRootMeasure D e) z)
        (cauchyTransform (ν : Measure ℝ)) (𝓝[>] (0 : ℝ)) K) ∧
    TendstoLocallyUniformlyOn (fun (e : ℝ) (z : ℂ) => cauchyTransform (quantumRootMeasure D e) z)
      (cauchyTransform (ν : Measure ℝ)) (𝓝[>] (0 : ℝ)) {z : ℂ | z.im ≠ 0} := by
  have hM : ∀ᶠ e in 𝓝[>] (0 : ℝ), ((quantumRootFiniteMeasure D e : FiniteMeasure ℝ) : Measure ℝ).real Set.univ ≤ D.mass := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact quantumRootMeasure_real_univ_le D he
  exact ⟨fun η hη K hK hKη => cauchyTransform_tendstoUniformlyOn_of_weak hweak hM hK hη hKη,
    cauchyTransform_tendstoLocallyUniformlyOn_of_weak hweak hM⟩

/-- **`LLFP-Q1-021` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (only through `hB`, as S3-035 / Q1-020; fields really used:
BK5 `sobolev`, BK6 `action`; no new field).  For every admissible `E` (`D : Actions`, `M = D.mass`, `M = 0` included), every phase
choice `theta`, with `sigma_E = reflectedGapMeasure D.L u_E` (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`) and
`C_E(zeta) = int (zeta - r)^(-1) d sigma_E`, `C_eps(zeta) = int (zeta - r)^(-1) d mu_eps`:
(1) for all `eps > 0`, `eta > 0`, `|Im zeta| >= eta`: `|C_eps(zeta)| <= M/eta`, the resolvent-difference Lipschitz bound
`|C_eps(zeta) - C_eps(w)| <= M|zeta - w|/eta^2` for `|Im w| >= eta` (also across half planes), and `C_eps` is complex differentiable at
`zeta` with derivative of norm `<= M/eta^2`;
(2) on each compact `K` with `|Im| >= eta` on `K` (i.e. `K subset C \ R` at distance `>= eta` from `R`), `C_eps -> C_E` uniformly as
`eps -> 0+`;
(3) `C_eps -> C_E` locally uniformly on `{Im zeta != 0}`. -/
theorem LLFPQ1021_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ z : ℂ, η ≤ |z.im| →
      ‖cauchyTransform (quantumRootMeasure D ε) z‖ ≤ D.mass / η ∧
      (∀ w : ℂ, η ≤ |w.im| →
        ‖cauchyTransform (quantumRootMeasure D ε) z - cauchyTransform (quantumRootMeasure D ε) w‖
          ≤ D.mass * ‖z - w‖ / η ^ 2) ∧
      ∃ d : ℂ, HasDerivAt (cauchyTransform (quantumRootMeasure D ε)) d z ∧ ‖d‖ ≤ D.mass / η ^ 2) ∧
    (∀ (η : ℝ), 0 < η → ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, η ≤ |z.im|) →
      TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => cauchyTransform (quantumRootMeasure D e) z)
        (cauchyTransform (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))
        (𝓝[>] (0 : ℝ)) K) ∧
    TendstoLocallyUniformlyOn (fun (e : ℝ) (z : ℂ) => cauchyTransform (quantumRootMeasure D e) z)
      (cauchyTransform (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))
      (𝓝[>] (0 : ℝ)) {z : ℂ | z.im ≠ 0} := by
  obtain ⟨ν, hν, hT⟩ := LLFPS3035_conditional Φ D hB θ
  obtain ⟨h2, h3⟩ := LLFPQ1021_of_weak D hT
  rw [hν] at h2 h3
  exact ⟨fun ε hε η hη z hz => quantumRoot_cauchy_bounds D hε hη hz, h2, h3⟩

/-- The record's distance formulation: `K subset C \ R` compact with `eta <= dist(K, R)`, i.e. `eta <= infDist z R` for `z in K`. -/
theorem LLFPQ1021_conditional_infDist (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) {η : ℝ} (hη : 0 < η)
    {K : Set ℂ} (hK : IsCompact K) (hKη : ∀ z ∈ K, η ≤ Metric.infDist z (Set.range ((↑) : ℝ → ℂ))) :
    TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => cauchyTransform (quantumRootMeasure D e) z)
      (cauchyTransform (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))
      (𝓝[>] (0 : ℝ)) K :=
  (LLFPQ1021_conditional Φ D hB θ).2.1 η hη K hK fun z hz => by rw [← infDist_real_eq_abs_im]; exact hKη z hz

end Headline

end LiebLiniger.FixedPeriod.Conditional
