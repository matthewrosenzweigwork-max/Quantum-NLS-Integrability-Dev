/-
CONDITIONAL `LLFP-Q4-013` application to the Wigner laws (K_E-instance corollary of the abstract headline `Q4013Headline`).
Providers EXT-BIRKHOFF / NLS-UNIT stay OPEN; no ledger credit.

The abstract statement (record l.1142: `ν` supported on compact `K`, `τ ∈ C¹`, `b_j → b` in `C¹` uniformly on `K` ⟹
`∫{τ,b_j}dν → ∫{τ,b}dν`) is CONTRACT-FREE (`LLFPQ4013_poisson_integral_C1_limit`, file `Q4013Headline`).  Its graph edge to Q3-008 is the
application: for every Wigner subsequential law `ν` (Q3-008), `ν(K_E) = 1` and `K_E` is compact, so the abstract statement applies
with `K := K_E`.  The only contract used is `hB : LLFPExtBirkhoffContract Φ`, taken whole, through Q3-008 (BK1 compactness; BK1/BK3/BK5/BK6
through Q3-005/Q3-006).  No new field.
-/
import LiebLiniger.FixedPeriod.Conditional.Q4013Headline
import LiebLiniger.FixedPeriod.Conditional.Q3008Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

section Application

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q4-013` for every Wigner subsequential law `ν`** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` via Q3-008): for ANY `(φ, ν)`
carrying the Wigner data of the Bethe vectors of the admissible `D`, any `C¹` observable `τ` and `C¹` functions `b_j → b` in `C¹`
uniformly on `K_E`, `∫ {τ, b_j} dν → ∫ {τ, b} dν`.  (`sup_{K_E} ‖Dτ‖ < ∞` is automatic: `K_E` is compact.) -/
theorem LLFPQ4013_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν)
    {τ : Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ} (hτ : ContDiff ℝ 1 τ)
    {bseq : ℕ → Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ}
    {b : Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ}
    (hbseq : ∀ j, ContDiff ℝ 1 (bseq j)) (hb : ContDiff ℝ 1 b)
    (hconv : LLFPQ4013UniformC1ConvergesOn (volume : Measure (AddCircle D.L)) bseq b
      (LLFPQ1024ActionTorus Φ D.L D.E)) :
    Tendsto (fun j => ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L)) τ (bseq j) u
        ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))) atTop
      (nhds (∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L)) τ b u
        ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))))) := by
  have h8 := LLFPQ3008_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata
  have hK := LLFPQ3008_actionTorus_isCompact D.L Φ D.E hB D.nonnegative D.mass_summable
  exact LLFPQ4013_poisson_integral_C1_limit_of_compact (volume : Measure (AddCircle D.L)) h8.1 hK hτ hbseq hb hconv

/-- **`LLFP-Q4-013`, existence form** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): there are a Wigner subsequence `φ` and law `ν`
carrying the Wigner data such that the bracket-integral limit holds for all `C¹` `τ` and all `C¹` `b_j → b` in `C¹` uniformly on `K_E`. -/
theorem LLFPQ4013_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        ∀ (τ : Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ), ContDiff ℝ 1 τ →
        ∀ (bseq : ℕ → Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ)
          (b : Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ),
          (∀ j, ContDiff ℝ 1 (bseq j)) → ContDiff ℝ 1 b →
          LLFPQ4013UniformC1ConvergesOn (volume : Measure (AddCircle D.L)) bseq b
            (LLFPQ1024ActionTorus Φ D.L D.E) →
          Tendsto (fun j => ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L)) τ (bseq j) u
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))) atTop
            (nhds (∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L)) τ b u
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))))) := by
  obtain ⟨φ, hφ, ν, hdata, -⟩ := LLFPQ3008_conditional Φ D hB hM ε hε hε0 ψ hψ hψB
  exact ⟨φ, hφ, ν, hdata, fun _ hτ _ _ hbseq hb hconv =>
    LLFPQ4013_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata hτ hbseq hb hconv⟩

end Application

end LiebLiniger.FixedPeriod.Conditional
