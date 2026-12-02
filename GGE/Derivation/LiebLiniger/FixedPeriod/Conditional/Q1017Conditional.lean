/-
Pilot conditional theorem for LLFP-Q1-017 (support-only, not rooted; reported as a CONDITIONAL-CLOSED
candidate at most, never EXACT; no ledger/acceptance credit; EXT-BETHE stays OPEN).

Source: `fld:eq:taueigen`, frozen source lines 944-952; atomic record `LLFP-Q1-017`, proposed shape
`theorem bethe_transfer_eigenvector (hz : zeta.im ≠ 0) :
   quantumTransfer L epsilon zeta N psi = transferEigenvalue L epsilon roots zeta • psi`.
Here `quantumTransfer` is `quantumTransferSector L eps zeta N` and `transferEigenvalue` is
`LLFPTransferEigenvalue` (the source scalar `t_{eps,E}`).

WHICH IS WHICH (revised after independent review).
* `LLFPQ1017_of_explicit` is the HEADLINE result.  It has NO provider hypothesis: for the explicit coordinate
  Bethe vector `c • LLFPB4_betheVec` (`LLFPIsBetheVector`) with label-derived roots it proves `‖ψ‖ = 1` and the
  transfer eigenvalue equation with `t(zeta)`, from the CONSULT-0014 chain (piece 79 labels -> lattice, piece 99).
  The transfer calculation of Q1-017 is therefore unconditional on the explicit vector.  (It needs `0 < ε`.)
* The transfer statement `LLFPExtTransferEigenvalueStatement` is a THEOREM
  (`LLFPExtTransferEigenvalue_theorem`), not a provider contract; the conditional theorem does not take it as a
  hypothesis.
* What is genuinely OPEN is whether this explicit vector deserves the name "exact periodic Bethe vector" of the
  source, i.e. that it is the Hamiltonian eigenvector of the common Bethe family (batch-005 completion map E1,
  and the common-family binding GAP-SAME-FAMILY).  `LLFPIsExactBetheVector` records that content: the explicit
  vector AND `Hop psi = (sum_a k_a^2) psi`.  `LLFPQ1017_conditional` takes the Hamiltonian clause
  `LLFPExtBetheHamiltonianContract L ε N Hop` as its ONLY provider hypothesis and concludes that `psi` is an
  exact Bethe vector (normalized `Hop`-eigenvector with eigenvalue `sum_a k_a^2`, from `hH.eigen`) AND a
  transfer eigenvector with eigenvalue `t(zeta)`.  So the statement is conditional on E1 alone (plus the
  `hamOpN` instantiation and the family binding E6); `LLFPExtBetheOpenContract` is not needed (its `complete`
  field, E5, is unused) and its `orthogonal` field is already a theorem (`LLFPExtBethe_orthogonal`).
  Consumers must pass `Hop = EXT.HamN.hamOpN L N eps hε.le`.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Conditional.ProviderContractsNonVacuity

noncomputable section
open MeasureTheory
open scoped LinearPMap
namespace LiebLiniger.FixedPeriod.Conditional

open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral

/-- An **exact** Bethe vector with roots `k` for the Hamiltonian `Hop`: the explicit coordinate Bethe vector
(`LLFPIsBetheVector`) which in addition lies in the domain of `Hop` and satisfies
`Hop psi = (sum_a k_a^2) psi` (the field shape of `LLFPExtBetheHamiltonianContract`; source line 92 and the
atomic record of `LLFP-EXT-BETHE`).  `Hop` must be `EXT.HamN.hamOpN L N eps hε.le`. -/
def LLFPIsExactBetheVector (L : ℝ) [Fact (0 < L)] (ε : ℝ) {N : ℕ}
    (Hop : LLFPCondSector L N →ₗ.[ℂ] LLFPCondSector L N) (k : Fin N → ℝ)
    (ψ : LLFPCondSector L N) : Prop :=
  LLFPIsBetheVector L ε k ψ ∧
    ∃ h : ψ ∈ Hop.domain, Hop ⟨ψ, h⟩ = ((LLFPBetheEnergy k : ℝ) : ℂ) • ψ

/-- **LLFP-Q1-017, conditional on the Hamiltonian clause of EXT-BETHE (E1).**  For `0 < ε`, a Bethe vector `ψ`
(`LLFPIsBetheVector`) with real strictly ordered roots `roots` of an admissible label set `I`, and every nonreal
`ζ`: `ψ` is an exact Bethe vector for `Hop` (a normalized `Hop`-eigenvector with eigenvalue `sum_a roots_a^2`,
from `hH`) and `quantumTransferSector L ε ζ N ψ = t_{ε,E}(ζ) • ψ`.  The hypothesis `hH` is the only provider
assumption.  The node is conditional on E1 alone; neither `complete` (E5) nor any other field is required. -/
theorem LLFPQ1017_conditional (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (Hop : LLFPCondSector L N →ₗ.[ℂ] LLFPCondSector L N)
    (hH : LLFPExtBetheHamiltonianContract L ε N Hop)
    (I roots : Fin N → ℝ) (hI : LLFPBetheLabels I) (hroots : LLFPBetheRoots L ε I roots)
    (ψ : LLFPCondSector L N) (hψ : LLFPIsBetheVector L ε roots ψ)
    (ζ : ℂ) (hz : ζ.im ≠ 0) :
    LLFPIsExactBetheVector L ε Hop roots ψ ∧ ‖ψ‖ = 1 ∧
      quantumTransferSector L ε ζ N ψ = LLFPTransferEigenvalue L ε roots ζ • ψ := by
  obtain ⟨c, hc, rfl⟩ := hψ
  obtain ⟨hdom, hH⟩ := hH.eigen I roots hI hroots
  obtain ⟨-, hn, he⟩ := LLFPExt_transfer_explicit L ε hε I roots hI hroots ζ hz
  refine ⟨⟨⟨c, hc, rfl⟩, Hop.domain.smul_mem c hdom, ?_⟩, by rw [norm_smul, hc, hn, mul_one], ?_⟩
  · have h : (⟨c • LLFPB4_betheVec L ε (fun a => (roots a : ℂ)), Hop.domain.smul_mem c hdom⟩ :
        Hop.domain) = c • ⟨LLFPB4_betheVec L ε (fun a => (roots a : ℂ)), hdom⟩ := rfl
    rw [h, LinearPMap.map_smul, hH, smul_comm]
  · rw [map_smul, he, smul_comm]

/-- **LLFP-Q1-017 for the explicit coordinate Bethe vector, no provider hypothesis** (the headline result).
Same transfer conclusion as `LLFPQ1017_conditional`, proved from pieces 79 and 99 of the CONSULT-0014 chain. -/
theorem LLFPQ1017_of_explicit (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I roots : Fin N → ℝ) (hI : LLFPBetheLabels I) (hroots : LLFPBetheRoots L ε I roots)
    (ψ : LLFPCondSector L N) (hψ : LLFPIsBetheVector L ε roots ψ)
    (ζ : ℂ) (hz : ζ.im ≠ 0) :
    ‖ψ‖ = 1 ∧
      quantumTransferSector L ε ζ N ψ = LLFPTransferEigenvalue L ε roots ζ • ψ := by
  obtain ⟨c, hc, rfl⟩ := hψ
  obtain ⟨-, hn, he⟩ := LLFPExt_transfer_explicit L ε hε I roots hI hroots ζ hz
  refine ⟨by rw [norm_smul, hc, hn, mul_one], ?_⟩
  rw [map_smul, he, smul_comm]

end LiebLiniger.FixedPeriod.Conditional
