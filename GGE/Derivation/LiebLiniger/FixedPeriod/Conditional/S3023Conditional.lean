/-
CONDITIONAL `LLFP-S3-023` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Assemble the cell-average recovery inequality".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.546-600 (`sp:lem:recovery`, `sp:eq:recovery`):

  `limsup_{ε↓0} F_ε(q̄_ε) <= F_{M,p}(q)`,   `q̄_ε = A_{N_ε} q`  (cell averages on `C_a^ε = ((a-1)/N_ε, a/N_ε)`),

in the S2 setting: `D : Actions` (period `L`, full weight `c`, admissible `E_m >= 0`, `M = ∑ E_m > 0`), `u_E = Φ_L^{-1}(z)`, `|z_{-m}|² = E_m`,
arbitrary phases `θ`, `q = LLFPS2009Q` the increasing quantile of `ρ dr`, `p = LLFPS2011P`, `F_{M,p} = LLFPS2011Functional`,
`F_ε = D.discreteFunctional ε` (literal `(L/2)∫(f-p_ε)² - M_ε ∬ ℓ_ε(|f(t)-f(s)|)` on the physical Bethe cells), `N_ε = D.count ε`.

The generic proof is `S3023Cells` (cell decomposition, finite-ε sum) + `S3023Core` (limits).  Contract fields: the only inputs not provable
from the concrete objects are `q ∈ L²(0,1)` (S2-009), absolute integrability of `log|q(t)-q(s)|` on `(0,1)²` (S2-005), atomlessness/the
Jensen chain (S3-020, via S2-003/S2-009/S2-022) and the identification `F_{M,p}(q) = ` real integral (S2-011); all are BK5 `sobolev` + BK6
`action` of `LLFPExtBirkhoffContract`, nothing else.  `LLFPS3023_of_pieces` takes the S2/S3 conclusions themselves.
Names `LLFPS3023_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3023Core
import LiebLiniger.FixedPeriod.Conditional.S3020Conditional
import LiebLiniger.FixedPeriod.Conditional.S3019Conditional
import LiebLiniger.FixedPeriod.Conditional.S2011Conditional
import LiebLiniger.FixedPeriod.Conditional.S2005Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.DiscreteVariational
  LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal

/-- The period of an action datum is positive (`D.period_pos`); this is the `Fact` the S2 definitions ask for. -/
instance LLFPCond_aux_S3023_instFact (D : Actions) : Fact (0 < D.L) := ⟨D.period_pos⟩

section Headline

/-- **The `LLFP-S3-023` conclusion** for the S2 data `(D, u)` (`q = LLFPS2009Q D.L u M`, `M = ∑ E`):
`limsup_{ε↓0+} F_ε(A_{N_ε} q) <= F_{M,p}(q)` in `EReal` (`N_ε = D.count ε`, `A_N = openCellAverage N`). -/
def LLFPS3023Conclusion (D : Actions) (u : Lp ℂ 2 (volume : Measure (AddCircle D.L))) : Prop :=
  limsup (fun ε : ℝ =>
      ((D.discreteFunctional ε (openCellAverage (D.count ε) (LLFPS2009Q D.L u (∑' k : ℤ, D.E k))) : ℝ) : EReal))
    (𝓝[>] (0 : ℝ)) ≤ LLFPS2011Functional D.L D.E (LLFPS2009Q D.L u (∑' k : ℤ, D.E k))

/-- **Assembly from the S2/S3 conclusions** (no contract here): `q ∈ L²` (S2-009), absolute integrability of the logarithmic
interaction (S2-005), the real-integral form of `F_{M,p}(q)` (S2-011) and the per-pair Jensen/log bounds (S3-020). -/
theorem LLFPS3023_of_pieces (D : Actions) (hM : 0 < D.mass) (u : Lp ℂ 2 (volume : Measure (AddCircle D.L)))
    (h9 : LLFPS2009Conclusion D.L u D.E) (h5 : LLFPS2005Conclusion D.L u D.E)
    (h11 : LLFPS2011Conclusion D.L u D.E) (h20 : LLFPS3020Conclusion D.L u D.E) :
    LLFPS3023Conclusion D u := by
  have hcore := LLFPS3023_core D hM (LLFPS2009Q D.L u (∑' k : ℤ, D.E k)) h9.2.2.2.2.1 h5.2.2
    (fun ε hε N a b hab => le_trans (h20 ε hε N a b hab).2.1 (h20 ε hε N a b hab).1)
  unfold LLFPS3023Conclusion
  rw [h11.2.2.2.2]
  exact hcore

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S3-023`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS3023_of_fields (D : Actions) (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (θ : ℤ → ℝ) (hM : 0 < D.mass) :
    LLFPS3023Conclusion D (LLFPS2001InverseBirkhoff D.L Φ D.E θ) := by
  have hMom : ∀ s : ℝ, 0 ≤ s →
      Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / D.L) ^ 2) ^ s * D.E m) :=
    fun s _ => D.polynomial_summable s
  exact LLFPS3023_of_pieces D hM _ (LLFPS2009_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM)
    (LLFPS2005_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM)
    (LLFPS2011_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM)
    (LLFPS3020_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM)

/-- **`LLFP-S3-023` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`.**  Whole contract; fields really used: BK5 `sobolev`, BK6 `action`
(BK1-BK4 not used).  For the concrete action datum `D` (`M = D.mass > 0`), `u_E = Φ_L^{-1}(z)` with `|z_{-m}|² = E_m` and arbitrary phases `θ`,
and the S2 quantile `q`, the cell averages `q̄_ε = A_{N_ε} q`, `N_ε = D.count ε = ∑_m ⌊E_m/ε⌋`, satisfy
`limsup_{ε↓0} F_ε(q̄_ε) <= F_{M,p}(q)`. -/
theorem LLFPS3023_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) :
    limsup (fun ε : ℝ =>
        ((D.discreteFunctional ε (openCellAverage (D.count ε)
          (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k))) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤
      LLFPS2011Functional D.L D.E
        (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) :=
  LLFPS3023_of_fields Φ D hB.sobolev hB.action θ hM

/-- Source: "`q̄_ε` is an admissible ordered step function" (S3-019), i.e. `A_{N_ε} q` lies in the domain of `F_ε` (`CellMonotone N_ε`,
the nondecreasing equal-cell step functions), for all sufficiently small `ε`; together with the recovery inequality. -/
theorem LLFPS3023_conditional_with_domain (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) :
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < D.count ε ∧
      CellMonotone (D.count ε)
        (openCellAverage (D.count ε) (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)))) ∧
    LLFPS3023Conclusion D (LLFPS2001InverseBirkhoff D.L Φ D.E θ) := by
  refine ⟨?_, LLFPS3023_conditional Φ D hB θ hM⟩
  have hMom : ∀ s : ℝ, 0 ≤ s →
      Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / D.L) ^ 2) ^ s * D.E m) :=
    fun s _ => D.polynomial_summable s
  have h19 := (LLFPS3019_conditional D.L Φ hB D.E D.nonnegative hMom θ hM).2.2.2
  filter_upwards [h19, self_mem_nhdsWithin] with ε hε hε0
  rw [LLFPS3023_count_eq D hε0]
  exact hε

end Headline

end LiebLiniger.FixedPeriod.Conditional
