/-
CONDITIONAL `LLFP-Q3-004` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Remove the variance truncation on the classical mass ball".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1082-1087 (`fld:eq:variance`,
proof of `fld:prop:support`).  Statement of the record: for every fixed nonreal `ζ`,
`∫ |τ_ζ(u) - τ_ζ(u_E)|² dν = 0`, `ν` the Wigner limit of the Bethe vectors `ψ_l = Ψ_{ε_l,E}`.

Proof (the three steps of the record):
1. Q3-003 for every `R` (`LLFPQ3003_of_wigner`, which carries `hB` through Q1-024): the variance of `τ̂_{≤R}` along the
   Wigner subsequence tends to `I_R = ∫ ‖τ_{≤R}(u) - τ_ζ(u_E)‖² dν`.  The exact variance of the Bethe vector is `0`
   (`LLFPQ3004_variance_exact_zero`: Bethe vector = eigenvector of `τ̂` with eigenvalue `t_{ε,E}`, accepted Q1-017,
   after the same-family binding `LLFPQ3004_roots_ok`), so by the accepted Q3-002 (`LLFPQ3004_quantum_bound`)
   `‖variance_R‖ ≤ η_R (4C + η_R)`; passing to the limit `0 ≤ I_R ≤ η_R (4C + η_R)`.
2./3. Q1-008 majorant on the mass ball + dominated convergence (`tendsto_integral_trunc_sub_const`):
   `I_R → ∫ ‖τ_ζ(u) - τ_ζ(u_E)‖² dν`; `η_R → 0` forces the limit to be `0`.

Contract: `hB : LLFPExtBirkhoffContract Φ`, `u_E ∈ K_E`, ONLY through Q3-003 / Q1-024 (BK5/BK6, BK1/BK3); no new field.
The one added hypothesis beyond the Q3-003 data is `hψB`: `ψ_l` IS a Bethe vector for the roots `D.roots ε_l`
(the source's `ψ_l = Ψ_{ε_l,E}`), a definition of the object, not a contract field and not the conclusion.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3003Conditional
import LiebLiniger.FixedPeriod.Conditional.Q3004Binding
import LiebLiniger.FixedPeriod.Conditional.Q3004Classical

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

/-- Contract-free core: given Wigner data `(φ, ν)` for the Bethe vectors of `D` and the scalar limit
`t_{ε_{φ l},E}(ζ) → τ_ζ(u_E)` (Q1-024, kept as a hypothesis), the classical variance is zero. -/
theorem LLFPQ3004_of_tendsto (D : Actions) (ζ : ℂ) (hζ : ζ.im ≠ 0) {uE : LLFPPeriodPhysicalL2 D.L}
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν)
    (ht : Tendsto (fun l => quantumTransferEigenvalue D (ε (φ l)) ζ) atTop
      (nhds (transferSymbolSeries D.L ζ uE))) :
    ∫ u, ‖transferSymbolSeries D.L ζ u - transferSymbolSeries D.L ζ uE‖ ^ 2
      ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 := by
  have hεφ : Tendsto (fun l => ε (φ l)) atTop (nhds 0) := hε0.comp hφ.tendsto_atTop
  obtain ⟨C, η, hC0, hη, hbd⟩ := LLFPQ3004_quantum_bound D ζ hζ
  set νm : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))) :=
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) with hνm
  haveI : IsProbabilityMeasure νm := inferInstance
  have hW := LLFPQ3003_wignerLimit_of_data D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν hdata
  -- Step 1: `0 ≤ I_R ≤ η_R (4C + η_R)`.
  have hIR : ∀ R : ℕ, ∫ u, ‖LLFPQ3003.ClassicalTrunc D.L ζ R u - transferSymbolSeries D.L ζ uE‖ ^ 2 ∂νm
      ≤ η R * (4 * C + η R) := by
    intro R
    have h3 := LLFPQ3003.variance_trunc_tendsto_of_wigner ε (fun l => D.count (ε l)) ψ φ νm
      (fun l => hε (φ l)) hεφ hW (fun l => hψ (φ l)) ζ R
      (fun l => quantumTransferEigenvalue D (ε (φ l)) ζ) _ ht
    have h4 := le_of_tendsto h3.norm (Eventually.of_forall fun l =>
      hbd (ε (φ l)) (hε (φ l)) (ψ (φ l)) (hψB (φ l)) R)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u => sq_nonneg _)] at h4
  -- Steps 2-3: the truncation is removed on the mass ball.
  have hlim := LLFPQ3003.tendsto_integral_trunc_sub_const D.L ζ (transferSymbolSeries D.L ζ uE) νm D.mass hdata.1
  have hB0 : Tendsto (fun R => η R * (4 * C + η R)) atTop (nhds 0) := by
    simpa using hη.mul ((tendsto_const_nhds (x := 4 * C)).add hη)
  have hle : ∫ u, ‖transferSymbolSeries D.L ζ u - transferSymbolSeries D.L ζ uE‖ ^ 2 ∂νm ≤ 0 :=
    le_of_tendsto_of_tendsto hlim hB0 (Eventually.of_forall hIR)
  exact le_antisymm hle (integral_nonneg fun u => sq_nonneg _)

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q3-004` for every Wigner subsequence** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` only through Q3-003/Q1-024):
for any `(φ, ν)` carrying the Wigner data of the accepted Q2-018 for the Bethe vectors `ψ_l` of `D`, every nonreal `ζ`
and `u_E ∈ K_E`, `∫ ‖τ_ζ(u) - τ_ζ(u_E)‖² dν = 0`. -/
theorem LLFPQ3004_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    ∫ u, ‖transferSymbolSeries D.L ζ u - transferSymbolSeries D.L ζ uE‖ ^ 2
      ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 := by
  have hεφ : Tendsto (fun l => ε (φ l)) atTop (nhds 0) := hε0.comp hφ.tendsto_atTop
  have hεIoi : Tendsto (fun l => ε (φ l)) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hεφ, Eventually.of_forall fun l => hε (φ l)⟩
  have hQ := (LLFPQ1024_conditional Φ D hB hu).tendsto_at (show ζ ∈ {z : ℂ | z.im ≠ 0} from hζ)
  exact LLFPQ3004_of_tendsto D ζ hζ ε hε hε0 ψ hψ hψB φ hφ ν hdata (hQ.comp hεIoi)

/-- **`LLFP-Q3-004`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through Q3-003/Q1-024; no new field): for the
Bethe vectors `ψ_l` of `D` (`ψ_l` a unit Bethe vector for the roots `D.roots ε_l`, `ε_l ↓ 0`) there are a Wigner
subsequence `φ` and law `ν` (the data of Q3-003 / Q2-018) such that for every nonreal `ζ` and `u_E ∈ K_E`
`∫ ‖τ_ζ(u) - τ_ζ(u_E)‖² dν = 0`. -/
theorem LLFPQ3004_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        ∫ u, ‖transferSymbolSeries D.L ζ u - transferSymbolSeries D.L ζ uE‖ ^ 2
          ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 := by
  obtain ⟨φ, hφ, ν, hdata, -⟩ := LLFPQ3003_conditional Φ D hB hu ζ hζ ε hε hε0 ψ hψ
  exact ⟨φ, hφ, ν, hdata, LLFPQ3004_of_wigner Φ D hB hu ζ hζ ε hε hε0 ψ hψ hψB φ hφ ν hdata⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
