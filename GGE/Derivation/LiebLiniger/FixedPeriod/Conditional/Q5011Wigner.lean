/-
CONDITIONAL `LLFP-Q5-011`, part 3: the hypothesis `nu(K_E) = 1` of the node is supplied by `LLFP-Q3-008` for every Wigner subsequential law
(Q3-008 `LLFPQ3008_of_wigner`, itself CONDITIONAL on `hB : LLFPExtBirkhoffContract Φ`, EXT-BIRKHOFF open).  This module only composes the
Q3-008 theorem (Q1-024 form of `K_E`) with the node headline (F0-019 form of `K_E`) through `LLFPQ3008_actionTorus_eq`; it adds no hypothesis.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3008Conditional
import LiebLiniger.FixedPeriod.Conditional.Q5011Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.FiniteRotations
open scoped Topology

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Every Wigner subsequential law `nu` of the Bethe vectors of the admissible `D` satisfies `nu(K_E) = 1` with `K_E` in the F0-019 / Q3-007
form `LLFPActionTorus` (Q3-008 gives the Q1-024 form; they are equal, `LLFPQ3008_actionTorus_eq`). -/
theorem LLFPQ5011_wigner_support (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) (LLFPActionTorus D.L Φ D.E) = 1 := by
  rw [← LLFPQ3008_actionTorus_eq]
  exact (LLFPQ3008_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata).1

/-- **`LLFP-Q5-011` for every Wigner subsequential law** (CONDITIONAL on `hB`): for any `(φ, nu)` carrying the Wigner data of `D`, there is a
unique Borel probability `rho` on the active phase product with `angle_* rho = nu`
(`LLFPQ5011Conditional_headline` supplies the inverse-homeomorphism formula and the character identities for the same `nu`). -/
theorem LLFPQ5011Conditional_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    ∃! ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action D.E)),
      Measure.map (LLFPAngleMap D.L Φ D.E D.nonnegative D.mass_summable)
          (ρ : Measure (ActionPhases (LLFPF19_action D.E))) =
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) :=
  LLFPQ5011Conditional_activePhase_transport D.L Φ hB D.E D.nonnegative D.mass_summable ν
    (LLFPQ5011_wigner_support Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata)

end LiebLiniger.FixedPeriod.Conditional
