/-
CONDITIONAL `LLFP-S3-019` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Show classical quantile cell averages are strictly ordered".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.553-554 (`sp:lem:recovery`) and the atomic record `LLFP-S3-019`:
in the S2 setting (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`, `q = LLFPS2009Q` the increasing quantile of `rho dr`),
if `a < b` are two distinct cells `C_a = ((a-1)/N, a/N)` then `(A_N q)|_{C_a} < (A_N q)|_{C_b}`; hence `bar q_eps = A_{N_eps} q` is an
admissible ordered (`CellMonotone`) step function for `F_eps`.

The core (`S3019Core`) is contract-free and generic: any atomless Borel probability measure with integrable quantile.  The spectral instance
takes exactly the S2-009 conclusion (`rho dr` probability measure: BK6 `action`; `q in L^2(0,1)`: BK5 `sobolev`, second moment) and
the atomlessness of `rho dr` (S2-022 instance, contract-free: absolutely continuous measure).  No new contract field.
Aux/headline names `LLFPS3019_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3019Core
import LiebLiniger.FixedPeriod.Conditional.S3018Core
import LiebLiniger.FixedPeriod.Conditional.S2022Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open LiebLiniger.FixedPeriod.DiscreteVariational
open scoped Topology ENNReal

section Headline

/-- The conclusion of `LLFP-S3-019` for the S2 setting `(L, u, E)` (`q = LLFPS2009Q L u (sum E)`, `N_eps = sum_m floor(E_m/eps)`):
(i) for every `N` the cell averages `a ↦ N int_{C_a} q` are strictly increasing on `Fin N` (record head);
(ii) for cells `a < b` and points `t ∈ C_a`, `s ∈ C_b`: `(A_N q)(t) < (A_N q)(s)`;
(iii) for every `N`, `A_N q` is an admissible ordered step function (`CellMonotone N`, the S3-006 domain of `F_eps`);
(iv) for all sufficiently small `eps > 0`, `N_eps > 0` and `bar q_eps = A_{N_eps} q` is `CellMonotone N_eps`. -/
def LLFPS3019Conclusion (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) : Prop :=
  (∀ N : ℕ, StrictMono (fun a : Fin N => (N : ℝ) * ∫ t in openCell N a, LLFPS2009Q L u (∑' k : ℤ, E k) t)) ∧
  (∀ (N : ℕ) (a b : Fin N), a < b → ∀ t ∈ openCell N a, ∀ s ∈ openCell N b,
    openCellAverage N (LLFPS2009Q L u (∑' k : ℤ, E k)) t < openCellAverage N (LLFPS2009Q L u (∑' k : ℤ, E k)) s) ∧
  (∀ N : ℕ, CellMonotone N (openCellAverage N (LLFPS2009Q L u (∑' k : ℤ, E k)))) ∧
  (∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), 0 < LLFPS3018NEps E ε ∧
    CellMonotone (LLFPS3018NEps E ε) (openCellAverage (LLFPS3018NEps E ε) (LLFPS2009Q L u (∑' k : ℤ, E k))))

/-- Only the probability-measure and `L^2` clauses of `LLFP-S2-009` are used (and atomlessness of `rho dr`, contract-free). -/
theorem LLFPS3019_of_S2009 (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (h9 : LLFPS2009Conclusion L u E) : LLFPS3019Conclusion L u E := by
  have : IsProbabilityMeasure (LLFPS2009Rho L u (∑' k : ℤ, E k)) := h9.1
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hq : Integrable (LLFPS2009Quantile (LLFPS2009Rho L u (∑' k : ℤ, E k)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := h9.2.2.2.2.1.integrable one_le_two
  refine ⟨fun N => LLFPS3019_quantile_cell_averages_strictMono _ hq N,
    fun N a b hab t ht s hs' => LLFPS3019_openCellAverage_lt _ hq hab ht hs',
    fun N => LLFPS3019_cellMonotone _ hq N, ?_⟩
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), 0 < LLFPS3018NEps E ε :=
    (LLFPS3018_NEps_tendsto_atTop hE hs hM).eventually (eventually_gt_atTop 0)
  filter_upwards [hpos] with ε hε
  exact ⟨hε, LLFPS3019_cellMonotone _ hq _⟩

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S3-019`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5, BK6, through S2-009). -/
theorem LLFPS3019_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS3019Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS3019_of_S2009 L _ E hE (LLFPS2001_hMom_zero hMom) hM (LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM)

/-- **`LLFP-S3-019`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5, BK6, through S2-009). -/
theorem LLFPS3019_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS3019Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS3019_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

/-- The same, with the node's admissibility hypothesis in place of the polynomial moments. -/
theorem LLFPS3019_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS3019Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS3019_of_S2009 L _ E hE0
    (LLFPS2001_hMom_zero fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) hM
    (LLFPS2009_conditional_of_admissible L Φ hB b E hE0 hE θ hM)

end Headline

end LiebLiniger.FixedPeriod.Conditional
