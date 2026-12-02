/-
CONDITIONAL `LLFP-Q5-014` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Every Wigner subsequential law `nu` of the admissible Bethe sequence equals `lambda_E`, without any nonresonance assumption and allowing arbitrarily many zero
actions."  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1165-1183 (`fld:prop:Haar`), record `LLFP-Q5-014`.

Proof (the three steps of the record):
1. Q5-011 (`LLFPQ5011Conditional_of_wigner`): the Wigner law `nu` is carried by `K_E` (Q3-008) and has a unique transported law `rho` on the active phase product with
   `angle_* rho = nu`.
2. Q5-010 (`LLFPQ5010_of_wigner`): every nonzero finite active-phase character has `rho`-expectation `0` (finite active set, integer vector extended by zero).
3. Q5-012 / Q5-013 (contract-free, `Q5014Assemble`): zero character expectations force the uniform finite marginals and then `rho = countableCircleHaar`.
   Hence `nu = angle_* rho = angle_* countableCircleHaar = lambda_E` (`LLFPAngleLaw`, F0-019).

No contract field is added: `hB : LLFPExtBirkhoffContract Φ` is taken whole (shared provider hypothesis) and consumed only through the conditional parents Q5-010 / Q5-011
(and through them Q3-008, Q4-014, Q5-005, Q5-006, Q5-009).  `hψB` (Bethe-eigenvector property of the quantum states) and `hM : 0 < D.mass` are the object hypotheses
of Q3-004..Q3-008, Q4-013, Q4-014, Q5-010.  The assembly Q5-012/Q5-013 is unconditional (`Q5014Assemble`).
-/
import LiebLiniger.FixedPeriod.Conditional.Q5014Assemble
import LiebLiniger.FixedPeriod.Conditional.Q5010Conditional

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

/-- **`LLFP-Q5-014`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through `hB`, taken whole; no new contract field and no hypothesis beyond the Wigner data,
`hψB`, `hM` and the original statement): every Wigner subsequential law `ν` of the Bethe vectors of the admissible `D` equals the angle law `λ_E`
(`LLFPAngleLaw`: the image of the countable product of uniform circle laws over the ACTIVE indices under the angle map `θ ↦ Φ_L⁻¹((√E_{-n} θ_n)_n)`),
with no nonresonance assumption and for arbitrarily many zero actions. -/
theorem LLFPQ5014_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) =
      LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable := by
  obtain ⟨ρ, hρ, -⟩ := LLFPQ5011Conditional_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata
  have hchar : ∀ ell : ℤ →₀ ℤ, ell ≠ 0 → (∀ n ∈ ell.support, 0 < LLFPF19_action D.E n) →
      ∫ θ, LLFPPhaseCharacter (LLFPF19_action D.E) ell θ ∂(ρ : Measure (ActionPhases (LLFPF19_action D.E))) = 0 :=
    fun ell hell hactive =>
      (LLFPQ5010_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata ell hell hactive).2.2 ρ hρ
  have hρH := LLFPQ5014_phaseLaw_eq_haar (LLFPF19_action D.E) ρ hchar
  rw [← hρ, hρH]
  rfl

/-- **`LLFP-Q5-014`, uniqueness**: any two Wigner subsequential laws of the same admissible Bethe data coincide (both are `λ_E`); no subsequence is needed once the
law is identified. -/
theorem LLFPQ5014_wigner_unique (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ₁ φ₂ : ℕ → ℕ) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂)
    (ν₁ ν₂ : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata₁ : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ₁ ν₁)
    (hdata₂ : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ₂ ν₂) :
    ν₁ = ν₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [LLFPQ5014_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ₁ hφ₁ ν₁ hdata₁,
    LLFPQ5014_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ₂ hφ₂ ν₂ hdata₂]

/-- **`LLFP-Q5-014`, existence form** (non-vacuity of the Wigner pair, from Q3-008): for the Bethe vectors `ψ_l` of the admissible `D` (`M = D.mass > 0`) there are
a Wigner subsequence `φ` and a law `ν` carrying the Wigner data, and every such `ν` equals `λ_E`. -/
theorem LLFPQ5014_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) =
          LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable := by
  obtain ⟨φ, hφ, ν, hdata, -⟩ := LLFPQ3008_conditional Φ D hB hM ε hε hε0 ψ hψ hψB
  exact ⟨φ, hφ, ν, hdata, LLFPQ5014_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata⟩

end LiebLiniger.FixedPeriod.Conditional
