/-
CONDITIONAL `LLFP-Q4-014` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Extend stationarity to all global C1 tests".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.1125-1143 (`fld:prop:stationarity`, `fld:eq:stationarity`), record `LLFP-Q4-014`:
"For every nonreal zeta and every complex-valued global C1 function b on H, int {tau_zeta, b} dnu = 0"
(`ν` = a Wigner subsequential law of the Bethe vectors, as in Q3-008 / Q4-013).

Proof (the three steps of the record; all in `Q4014Core`, contract-free): accepted Q4-009 approximates `b` and `Db` on `K_E` by `b∘P_N`; for fixed `N`
the accepted Bernstein/Q4-011 + Q4-012 chain approximates `b∘P_N` in `C¹` uniformly on `K_E` (a cube containing the bounded `K_E`) by finite-mode
`z/z̄`-polynomials of the Fourier coordinates; accepted Q4-008 gives `∫ {τ_ζ, p} dν = 0` for each such polynomial; accepted Q4-013 passes first the
polynomial degree limit and then `N → ∞`.

This file: instance for every Wigner law.  Inputs.  (i) Q4-008 `stationary_of_wigner` for the Bethe vectors of `D` (labels `LLFPQ3004_labels`, roots
`D.roots`, no contract): needs only the Bethe-vector hypothesis `hψB` (carried by Q3-004/Q3-005/Q3-006/Q3-008/Q4-013 on the same object),
`ν{‖u‖² ≤ M} = 1` and the compact-kernel Wick limit, both fields of `LLFPQ3003_WignerData`, and `ε_l N_l → M` (accepted `Actions.quantumMass_tendsto`).
(ii) Q3-008 (`LLFPQ3008_of_wigner`): `ν(K_E) = 1` and `K_E` compact, the ONLY contract use: `hB : LLFPExtBirkhoffContract Φ`, taken whole, no new field.
-/
import LiebLiniger.FixedPeriod.Conditional.Q4014Core
import LiebLiniger.FixedPeriod.Conditional.Q4013Conditional
import LiebLiniger.FixedPeriod.Conditional.Q3004Binding

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum.LLFPQ4008
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

section Application

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Q4-008 for the Bethe vectors of `D` (NO contract): every Wigner law `ν` of the data is stationary for all finite-mode polynomials. -/
theorem LLFPQ4014_stationaryLaw_of_wigner (D : Actions) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    StationaryLaw D.L (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) := by
  have hεIoi : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have hM : Tendsto (fun l => ε l * ((D.count (ε l) : ℕ) : ℝ)) atTop (nhds D.mass) := by
    have h := D.quantumMass_tendsto.comp hεIoi
    exact h.congr (fun l => D.quantumMass_eq (ε l))
  exact stationary_of_wigner D.L ε hε hε0 (fun l => D.count (ε l)) D.mass hM
    (fun l => LLFPQ3004_labels D (ε l)) (fun l => D.roots (ε l) (hε l))
    (fun l => LLFPQ3004_labels_ok D (ε l)) (fun l => LLFPQ3004_roots_ok D (hε l)) ψ hψB φ hφ ν
    hdata.1 (fun p q A hA => hdata.2.2.2 p q A hA)

/-- **`LLFP-Q4-014` for every Wigner subsequential law `ν`** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` via Q3-008): for ANY `(φ, ν)` carrying
the Wigner data of the Bethe vectors `ψ_l` of the admissible `D` (with `M = D.mass > 0`), every nonreal `ζ` and EVERY globally `C¹`
(real Fréchet) complex function `b` on `H = L²(T_L)`, the Poisson bracket `{τ_ζ, b}` is `ν`-integrable and `∫ {τ_ζ, b} dν = 0`. -/
theorem LLFPQ4014_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν)
    (ζ : ℂ) (hζ : ζ.im ≠ 0)
    {b : Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ} (hb : ContDiff ℝ 1 b) :
    Integrable (q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L))
        (transferSymbolSeries D.L ζ) b) (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) ∧
      ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L)) (transferSymbolSeries D.L ζ) b u
        ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 := by
  have h8 := LLFPQ3008_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata
  have hK := LLFPQ3008_actionTorus_isCompact D.L Φ D.E hB D.nonnegative D.mass_summable
  exact q4014_of_stationary_support h8.1 hK
    (LLFPQ4014_stationaryLaw_of_wigner D ε hε hε0 ψ hψ hψB φ hφ ν hdata) hζ hb

/-- **`LLFP-Q4-014`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`; no new field): for the Bethe vectors `ψ_l` of the admissible `D`
with `M = D.mass > 0` there are a Wigner subsequence `φ` and law `ν` (carrying the Wigner data) such that for every nonreal `ζ` and
every global `C¹` function `b` on `H`, `{τ_ζ, b}` is `ν`-integrable with `∫ {τ_ζ, b} dν = 0`. -/
theorem LLFPQ4014_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        ∀ ζ : ℂ, ζ.im ≠ 0 → ∀ b : Lp ℂ 2 (volume : Measure (AddCircle D.L)) → ℂ, ContDiff ℝ 1 b →
          Integrable (q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L))
              (transferSymbolSeries D.L ζ) b) (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) ∧
            ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle D.L)) (transferSymbolSeries D.L ζ) b u
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 := by
  obtain ⟨φ, hφ, ν, hdata, -⟩ := LLFPQ3008_conditional Φ D hB hM ε hε hε0 ψ hψ hψB
  exact ⟨φ, hφ, ν, hdata, fun ζ hζ b hb =>
    LLFPQ4014_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata ζ hζ hb⟩

end Application

end LiebLiniger.FixedPeriod.Conditional
