/-
CONDITIONAL `LLFP-Q3-003` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Finite transfer-polynomial variance passes to its classical integral".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1084 (proof of `fld:prop:support`;
statement of the record: "For fixed truncation R, the variance expectation with tauhat_(<=R) and t_epsilon tends along a
Wigner subsequence to int |tau_(<=R)(u)-tau_zeta(u_E)|^2 dnu").

Carrier identification.
* `tauhat_(<=R)` on the `N`-particle sector is `quantumTransferSectorTruncation L eps zeta N R` (accepted Q1-012: degrees
  `0..R`, scalar `r = 0` retained, positive degrees the actual Wick maps of the compact coefficient operators);
* the variance expectation is `⟪psi, (T - t)^* (T - t) psi⟫` (`LLFPQ3003.VarianceExpectation`, adjoint form, conjugate-linear
  first entry), `t = t_{eps,E}(zeta) = quantumTransferEigenvalue D eps zeta` (Q1-022 carrier);
* `tau_(<=R)(u) = sum_{r<=R} transferSymbolCoefficient L zeta r u` (`LLFPQ3003.ClassicalTrunc`), `tau_zeta(u_E) = transferSymbolSeries`
  (Q1-009 carrier), `nu` the Wigner law of the accepted Q2-018 (`llfpQ2018_physical`), `psi_l` unit vectors of the
  `N_l = D.count eps_l`-particle sectors (the Bethe vectors are a special case: no eigenvector property is used).
* The Wigner subsequence data is `LLFPQ3003_WignerData`: exactly the clauses of `llfpQ2018_physical` (support in the
  mass ball `‖u‖² <= M = D.mass`, `nu = physicalLaw`, the Husimi marginals, the compact-kernel Wick limit).

Contract: `hB : LLFPExtBirkhoffContract Phi`, entering ONLY through Q1-024 (`LLFPQ1024_conditional`: `t_eps -> tau_zeta(u_E)`);
no new field.  Everything else is exact (Q1-010, Q2-018, Q2-027 and the contract-free modules `Q3003*`).
-/
import LiebLiniger.FixedPeriod.Conditional.Q1024Conditional
import LiebLiniger.FixedPeriod.Conditional.Q3003Transfer

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

section Data

/-- The Wigner-subsequence data of the accepted Q2-018 (`llfpQ2018_physical`) for the data
`(ε_l, N_l, ψ_l)`: support of `ν` in the mass ball `{‖u‖² ≤ M}`, `ν` the physical law, the Husimi marginals of `ν`
along `φ`, and the compact-kernel Wick limit `⟨ψ_{φ l}, Wick_{ε_{φ l}}(A) ψ_{φ l}⟩ → ∫ b_A dν`. -/
def LLFPQ3003_WignerData (L : ℝ) [Fact (0 < L)] (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (N : ℕ → ℕ) (M : ℝ)
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (φ : ℕ → ℕ) (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L)))) : Prop :=
  (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1 ∧
  (∃ μ0 : ProbabilityMeasure (ℕ → ℂ), ν = LLFPQ2013.physicalLaw L μ0) ∧
  (∀ d : ℕ, 1 ≤ d → ∃ νd : ProbabilityMeasure (Fin d → ℂ),
    Tendsto (fun l => llfpQ2008HusimiProb (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l))
      (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) atTop (nhds νd) ∧
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (LLFPQ2013.frameCoord L d) =
      (νd : Measure (Fin d → ℂ))) ∧
  ∀ (p q : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q), IsCompactOperator A →
    Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
      Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
          (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
        (nhds (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
          ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))))

/-- The accepted Q2-018 produces such a subsequence and law. -/
theorem LLFPQ3003_wignerData_exists (L : ℝ) [Fact (0 < L)] (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (nhds 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (nhds M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
      LLFPQ3003_WignerData L ε hε N M ψ hψ φ ν := by
  obtain ⟨φ, hφ, ν, hsupp, hlaw, hmarg, hfin⟩ :=
    LLFPQ2018.llfpQ2018_physical L ε hε hε0 N M hM ψ hψ
  exact ⟨φ, hφ, ν, hsupp, hlaw, hmarg, fun p q A hA => (hfin p q A hA).1⟩

theorem LLFPQ3003_wignerLimit_of_data (L : ℝ) [Fact (0 < L)] (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (N : ℕ → ℕ) (M : ℝ) (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l))
    (hψ : ∀ l, ‖ψ l‖ = 1) (φ : ℕ → ℕ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    (h : LLFPQ3003_WignerData L ε hε N M ψ hψ φ ν) :
    LLFPQ3003.WignerLimit L ε N ψ φ (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) :=
  fun r A hA => h.2.2.2 r r A hA

end Data

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q3-003` for every Wigner subsequence** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` only through Q1-024): for any
`φ, ν` carrying the Wigner data of the accepted Q2-018, every fixed truncation `R`, `ζ` nonreal and `u_E ∈ K_E`,
`⟨ψ_{φ l}, (τ̂_{≤R} - t_ε)^*(τ̂_{≤R} - t_ε) ψ_{φ l}⟩ → ∫ ‖τ_{≤R}(u) - τ_ζ(u_E)‖² dν`. -/
theorem LLFPQ3003_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) (R : ℕ) :
    Tendsto (fun l => LLFPQ3003.VarianceExpectation (ψ (φ l))
        (quantumTransferSectorTruncation D.L (ε (φ l)) ζ (D.count (ε (φ l))) R)
        (quantumTransferEigenvalue D (ε (φ l)) ζ)) atTop
      (nhds ((∫ u, ‖LLFPQ3003.ClassicalTrunc D.L ζ R u - transferSymbolSeries D.L ζ uE‖ ^ 2
        ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) : ℝ) : ℂ)) := by
  have hεφ : Tendsto (fun l => ε (φ l)) atTop (nhds 0) := hε0.comp hφ.tendsto_atTop
  have hεIoi : Tendsto (fun l => ε (φ l)) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hεφ, Eventually.of_forall fun l => hε (φ l)⟩
  have hQ := (LLFPQ1024_conditional Φ D hB hu).tendsto_at (show ζ ∈ {z : ℂ | z.im ≠ 0} from hζ)
  have ht := hQ.comp hεIoi
  exact LLFPQ3003.variance_trunc_tendsto_of_wigner ε (fun l => D.count (ε l)) ψ φ
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (fun l => hε (φ l)) hεφ
    (LLFPQ3003_wignerLimit_of_data D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν hdata)
    (fun l => hψ (φ l)) ζ R (fun l => quantumTransferEigenvalue D (ε (φ l)) ζ)
    (transferSymbolSeries D.L ζ uE) ht

/-- **`LLFP-Q3-003`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through Q1-024; no new field): for an
arbitrary sequence `ε_l ↓ 0` and unit vectors `ψ_l` of the `N_l = N_{ε_l}`-particle sectors there are a Wigner subsequence
`φ` and law `ν` (the data of the accepted Q2-018: `ν{‖u‖² ≤ M} = 1`, `ν` the physical law, Husimi marginals, compact-kernel
Wick limits) such that for every truncation `R`, nonreal `ζ` and `u_E ∈ K_E`
`⟨ψ_{φ l}, (τ̂_{≤R} - t_ε)^*(τ̂_{≤R} - t_ε) ψ_{φ l}⟩ → ∫ ‖τ_{≤R}(u) - τ_ζ(u_E)‖² dν`. -/
theorem LLFPQ3003_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        ∀ R : ℕ, Tendsto (fun l => LLFPQ3003.VarianceExpectation (ψ (φ l))
            (quantumTransferSectorTruncation D.L (ε (φ l)) ζ (D.count (ε (φ l))) R)
            (quantumTransferEigenvalue D (ε (φ l)) ζ)) atTop
          (nhds ((∫ u, ‖LLFPQ3003.ClassicalTrunc D.L ζ R u - transferSymbolSeries D.L ζ uE‖ ^ 2
            ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) : ℝ) : ℂ)) := by
  have hεIoi : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have hM : Tendsto (fun l => ε l * ((D.count (ε l) : ℕ) : ℝ)) atTop (nhds D.mass) := by
    have h := D.quantumMass_tendsto.comp hεIoi
    exact h.congr (fun l => D.quantumMass_eq (ε l))
  obtain ⟨φ, hφ, ν, hdata⟩ := LLFPQ3003_wignerData_exists D.L ε hε hε0 (fun l => D.count (ε l)) D.mass
    hM ψ hψ
  exact ⟨φ, hφ, ν, hdata, fun R => LLFPQ3003_of_wigner Φ D hB hu ζ hζ ε hε hε0 ψ hψ φ hφ ν hdata R⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
end
