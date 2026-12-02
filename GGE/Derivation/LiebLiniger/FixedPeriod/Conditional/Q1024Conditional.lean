/-
CONDITIONAL `LLFP-Q1-024` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Assemble the transfer eigenvalue limit".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.960-984 (label `fld:eq:transferlimit`, lemma
`fld:lem:transferlimit`): for admissible `E` and every `u_E in K_E`, `t_{eps,E}(zeta) -> tau_zeta(u_E)` locally uniformly on `C \ R`.

Carriers.  `t_{eps,E} = quantumTransferEigenvalue D eps` (Q1-022: the source Bethe product `LLFPTransferEigenvalue D.L eps (D.roots eps _)`);
`tau_zeta(u) = transferSymbolSeries D.L zeta u` (Q1-009 EXACT: the literal source transfer-symbol series, `= Delta_u(-zeta/2)` by
`transferSymbolSeries_eq_rawDiscriminant`); `K_E = LLFPQ1024ActionTorus D.L Phi D.E = {u | forall n, |Phi_L(u)_n|^2 = E_{-n}}`
(`I_n = |Phi_L(u)_n|^2`, `I_n^E = E_{-n}`), `Phi_L = LLFPBirkhoffPeriodMap L Phi` (F0-006).

Proof (source skeleton).  (1) Q1-022 (conditional): `t_{eps,E} -> 2 cos(L zeta/2 - C_E(zeta))` locally uniformly on `{Im != 0}`, with `C_E` the Cauchy
transform of `sigma_E = reflectedGapMeasure D.L u_E` for the inverse-Birkhoff field `u_E` (`LLFPS2001InverseBirkhoff`).  (2) Q1-023 (conditional,
BK5) + Q1-009 + F0-011 (exact) + evenness of cosine (`Q1024Core`): `tau_zeta(u_E) = 2 cos(L zeta/2 - C_E(zeta))`.  (3) F0-017 (conditional, BK1/BK3/BK6):
the discriminant is constant on `K_E`, so `tau_zeta(u) = tau_zeta(u_E)` for every `u in K_E` (via `tau_zeta = Delta(-zeta/2)`, Q1-009).
-/
import LiebLiniger.FixedPeriod.Conditional.Q1024Core
import LiebLiniger.FixedPeriod.Conditional.Q1022Conditional
import LiebLiniger.FixedPeriod.Conditional.F0017Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

section Torus

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The classical action torus `K_E = {u : I_n(u) = E_{-n} for all n}`, `I_n(u) = |Phi_L(u)_n|^2` (record local context). -/
def LLFPQ1024ActionTorus (L : ℝ) [Fact (0 < L)] (E : ℤ → ℝ) : Set (LLFPPeriodPhysicalL2 L) :=
  {u | ∀ n : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2 = E (-n)}

/-- The source admissibility `sum_m W(2 pi m/L) E_m/<m>^(3/2) < infinity` of the `Actions` record is membership in `admissibleActionSet`. -/
theorem LLFPQ1024_mem_admissibleActionSet (D : Actions) :
    D.E ∈ LiebLiniger.FixedPeriod.Spectral.admissibleActionSet D.c D.L :=
  ⟨D.nonnegative, lt_top_iff_ne_top.2
    ((LiebLiniger.FixedPeriod.Spectral.fullWeightActionSum_ne_top_iff D.bounds D.L D.E D.nonnegative).2 D.admissible)⟩

/-- The inverse-Birkhoff field `u_E = Phi_L^{-1}(z)`, `z_{-m} = sqrt(E_m) e^{i theta_m}`, lies in `K_E` (no contract needed). -/
theorem LLFPQ1024_inverseBirkhoff_mem (D : Actions) (θ : ℤ → ℝ) :
    LLFPS2001InverseBirkhoff D.L Φ D.E θ ∈ LLFPQ1024ActionTorus Φ D.L D.E := by
  intro n
  have hmem : Memℓp (LLFPS2001Coords D.E θ) 2 :=
    LLFPCond_aux_S2001_coords_mem D.E θ D.nonnegative D.mass_summable
  rw [LLFPS2001_inverseBirkhoff_eq D.L Φ D.E θ hmem, LLFPCond_aux_F6_right_inv]
  exact LLFPCond_aux_S2001_coords_norm_sq D.E θ D.nonnegative n

/-- The torus relation in the F0-012 / Q1-023 label form `|Phi_L(u)_{-m}|^2 = E_m`. -/
theorem LLFPQ1024_label_of_mem {L : ℝ} [Fact (0 < L)] {E : ℤ → ℝ} {u : LLFPPeriodPhysicalL2 L}
    (hu : u ∈ LLFPQ1024ActionTorus Φ L E) (m : ℤ) :
    ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m := by
  have := hu (-m)
  rwa [neg_neg] at this

/-- **F0-017 (constant discriminant on `K_E`), CONDITIONAL** (BK1/BK3/BK6 through F0-015): two points of the same torus have the same
entire discriminant, hence the same transfer symbol `tau_zeta = Delta(-zeta/2)` (Q1-009, EXACT). -/
theorem LLFPQ1024_symbol_eq_of_mem (hB : LLFPExtBirkhoffContract Φ) {L : ℝ} [Fact (0 < L)] {E : ℤ → ℝ}
    {u v : LLFPPeriodPhysicalL2 L} (hu : u ∈ LLFPQ1024ActionTorus Φ L E) (hv : v ∈ LLFPQ1024ActionTorus Φ L E)
    (ζ : ℂ) : transferSymbolSeries L ζ u = transferSymbolSeries L ζ v := by
  rw [transferSymbolSeries_eq_rawDiscriminant, transferSymbolSeries_eq_rawDiscriminant]
  refine (F0017.LLFPF0017_conditional_birkhoff L Φ hB u v).2 (fun n => ?_) _
  rw [hu n, hv n]

/-- The explicit `H^1` domain of F0-011 for a point of `K_E` (BK5 `sobolev` only), as in Q1-023. -/
theorem LLFPQ1024_domain_H1 (D : Actions) (hS : LLFPBirkhoffSobolev Φ) {u : LLFPPeriodPhysicalL2 D.L}
    (hu : u ∈ LLFPQ1024ActionTorus Φ D.L D.E) :
    SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential D.L u)) :=
  LLFPQ1023_domain_H1 D.L Φ hS D.bounds u D.E (LLFPQ1024_mem_admissibleActionSet D) (LLFPQ1024_label_of_mem Φ hu)

/-- **Q1-023 + Q1-009 + evenness, for a point of `K_E`** (BK5 only): `tau_zeta(u) = 2 cos(L zeta/2 - C_u(zeta))`, `C_u = cauchyTransform sigma_u`. -/
theorem LLFPQ1024_symbol_eq_two_cos (D : Actions) (hS : LLFPBirkhoffSobolev Φ) {u : LLFPPeriodPhysicalL2 D.L}
    (hu : u ∈ LLFPQ1024ActionTorus Φ D.L D.E) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    transferSymbolSeries D.L ζ u =
      2 * Complex.cos ((D.L : ℂ) * ζ / 2 - cauchyTransform (reflectedGapMeasure D.L u) ζ) :=
  transferSymbolSeries_eq_two_cos_of_H1 D.L u (LLFPQ1024_domain_H1 Φ D hS hu) hζ

end Torus

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q1-024`, the inverse-Birkhoff representative `u_E` of `K_E`** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through Q1-022 BK5/BK6 and
Q1-023 BK5; no new field). -/
theorem LLFPQ1024_conditional_inverseBirkhoff (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    TendstoLocallyUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
      (fun z => transferSymbolSeries D.L z (LLFPS2001InverseBirkhoff D.L Φ D.E θ))
      (𝓝[>] (0 : ℝ)) {z : ℂ | z.im ≠ 0} := by
  refine (LLFPQ1022_conditional Φ D hB θ).congr_right fun z hz => ?_
  exact (LLFPQ1024_symbol_eq_two_cos Φ D hB.sobolev (LLFPQ1024_inverseBirkhoff_mem Φ D θ) hz).symm

/-- **`LLFP-Q1-024` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`.**  For every admissible `E` (`D : Actions`) and every `u_E in K_E`
(`|Phi_L(u_E)_n|^2 = E_{-n}` for all `n`), the transfer eigenvalue `t_{eps,E}(zeta) = e^{-i zeta L/2} prod_a (1 + i eps/(zeta - k_a)) +
e^{i zeta L/2} prod_a (1 - i eps/(zeta - k_a))` converges to `tau_zeta(u_E)` as `eps -> 0+`, locally uniformly on `C \ R`.
Contract fields used: BK1/BK3/BK6 (F0-017), BK5 (Q1-022, Q1-023), BK6 (S3-035); no new field. -/
theorem LLFPQ1024_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) {uE : LLFPPeriodPhysicalL2 D.L}
    (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E) :
    TendstoLocallyUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
      (fun z => transferSymbolSeries D.L z uE)
      (𝓝[>] (0 : ℝ)) {z : ℂ | z.im ≠ 0} := by
  refine (LLFPQ1024_conditional_inverseBirkhoff Φ D hB 0).congr_right fun z _ => ?_
  exact LLFPQ1024_symbol_eq_of_mem Φ hB (LLFPQ1024_inverseBirkhoff_mem Φ D 0) hu z

/-- The same in the explicit "uniformly on every compact subset of `C \ R`" form. -/
theorem LLFPQ1024_conditional_compact (D : Actions) (hB : LLFPExtBirkhoffContract Φ) {uE : LLFPPeriodPhysicalL2 D.L}
    (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z : ℂ | z.im ≠ 0}) :
    TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
      (fun z => transferSymbolSeries D.L z uE) (𝓝[>] (0 : ℝ)) K :=
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_ne_fun Complex.continuous_im continuous_const)).1 (LLFPQ1024_conditional Φ D hB hu)) K hKU hK

end Headline

end LiebLiniger.FixedPeriod.Conditional
