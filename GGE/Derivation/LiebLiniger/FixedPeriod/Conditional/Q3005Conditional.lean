/-
CONDITIONAL `LLFP-Q3-005` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Countably many transfer equalities imply discriminant equality".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1088 (end of the proof of `fld:prop:support`):
for `ν`-almost every `u`, `Δ_u(λ) = Δ_{u_E}(λ)` for every complex `λ`.

Carriers.  `Δ_u(λ) = periodRawDiscriminant D.L u λ` (the raw Floquet discriminant of Q1-009:
`τ_ζ(u) = Δ_u(-ζ/2)`, EXACT `transferSymbolSeries_eq_rawDiscriminant`); `ν` the Wigner limit of the Bethe vectors
(`LLFPQ3003_WignerData`, which does NOT mention `ζ`); `u_E ∈ K_E = LLFPQ1024ActionTorus Φ D.L D.E`.

Proof (the four steps of the record).  (1) Q3-004 at `ζ_n = i + 1/(n+1)` for ONE fixed pair `(φ, ν)` carrying the Wigner data:
`∫ ‖τ_{ζ_n}(u) - τ_{ζ_n}(u_E)‖² dν = 0`; integrability of the integrand on the mass ball is proved (`Q3005Core`), so the
integral of the nonnegative integrand vanishes iff it vanishes a.e.  (2) Countable intersection (`ae_all_iff`) over `n`.
(3) Identity theorem for the two entire functions `ζ ↦ τ_ζ(u)`, `ζ ↦ τ_ζ(u_E)` (Q1-025) agreeing along `ζ_n → i`.
(4) `τ_ζ = Δ(-ζ/2)` with the bijective parameter change `ζ = -2λ` (Q1-009).

Contract: `hB : LLFPExtBirkhoffContract Φ`, `u_E ∈ K_E`, ONLY through Q3-004 → Q3-003 → Q1-024; no new field.  The added
hypothesis `hψB` (ψ_l is the Bethe vector for `D.roots ε_l`) is the Q3-004 hypothesis on the object `ψ`, not a contract field.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3004Conditional
import LiebLiniger.FixedPeriod.Conditional.Q3005Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

/-- Contract-free core: given Wigner data `(φ, ν)` and the scalar limits `t_{ε_{φ l},E}(ζ_n) → τ_{ζ_n}(u_E)` for the countably
many `ζ_n = i + 1/(n+1)` (Q1-024, kept as hypothesis), `ν`-a.e. `u` has `Δ_u = Δ_{u_E}` on all of `ℂ`. -/
theorem LLFPQ3005_of_tendsto (D : Actions) {uE : LLFPPeriodPhysicalL2 D.L}
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν)
    (ht : ∀ n : ℕ, Tendsto (fun l => quantumTransferEigenvalue D (ε (φ l)) (LLFPQ3005.zetaSeq n)) atTop
      (nhds (transferSymbolSeries D.L (LLFPQ3005.zetaSeq n) uE))) :
    ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
      ∀ lam : ℂ, periodRawDiscriminant D.L u lam = periodRawDiscriminant D.L uE lam := by
  have hall := LLFPQ3005.ae_forall_transfer_eq D.L uE
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) D.mass hdata.1
    (fun n => LLFPQ3004_of_tendsto D (LLFPQ3005.zetaSeq n) (LLFPQ3005.zetaSeq_im n) ε hε hε0 ψ hψ hψB φ hφ ν
      hdata (ht n))
  filter_upwards [hall] with u hu lam
  exact LLFPQ3005.discriminant_eq_of_transfer_eq D.L u uE hu lam

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q3-005` for every Wigner subsequence** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` only through Q3-004/Q3-003/Q1-024):
for any `(φ, ν)` carrying the Wigner data of the accepted Q2-018 for the Bethe vectors `ψ_l` of `D`, and `u_E ∈ K_E`,
`ν`-a.e. `u` has `Δ_u(λ) = Δ_{u_E}(λ)` for every complex `λ` (one `ν`-null set for all `λ`). -/
theorem LLFPQ3005_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
      ∀ lam : ℂ, periodRawDiscriminant D.L u lam = periodRawDiscriminant D.L uE lam := by
  have hall := LLFPQ3005.ae_forall_transfer_eq D.L uE
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) D.mass hdata.1
    (fun n => LLFPQ3004_of_wigner Φ D hB hu (LLFPQ3005.zetaSeq n) (LLFPQ3005.zetaSeq_im n) ε hε hε0 ψ hψ hψB
      φ hφ ν hdata)
  filter_upwards [hall] with u hu' lam
  exact LLFPQ3005.discriminant_eq_of_transfer_eq D.L u uE hu' lam

/-- **`LLFP-Q3-005`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through Q3-004/Q3-003/Q1-024; no new field): for the
Bethe vectors `ψ_l` of `D` (`ψ_l` a unit Bethe vector for the roots `D.roots ε_l`, `ε_l ↓ 0`) and `u_E ∈ K_E` there are a Wigner
subsequence `φ` and law `ν` (the data of Q3-003 / Q2-018; `(φ, ν)` independent of `ζ` and of `λ`) such that `ν`-almost every `u`
satisfies `Δ_u(λ) = Δ_{u_E}(λ)` for every complex `λ`. -/
theorem LLFPQ3005_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
          ∀ lam : ℂ, periodRawDiscriminant D.L u lam = periodRawDiscriminant D.L uE lam := by
  obtain ⟨φ, hφ, ν, hdata, -⟩ := LLFPQ3003_conditional Φ D hB hu Complex.I (by simp) ε hε hε0 ψ hψ
  exact ⟨φ, hφ, ν, hdata, LLFPQ3005_of_wigner Φ D hB hu ε hε hε0 ψ hψ hψB φ hφ ν hdata⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
