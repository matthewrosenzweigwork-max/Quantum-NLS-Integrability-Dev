/-
CONDITIONAL `LLFP-Q3-008` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Isospectral support and exact mass".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.1069-1089 (`fld:prop:support`, `fld:eq:noloss`, `fld:eq:parseval`): every Wigner subsequential law `ν` of the Bethe vectors of an
admissible `E` with `M > 0` satisfies `ν(K_E) = 1` and `‖u‖² = M` for `ν`-almost every `u`.

Proof (the three steps of the record).  (1) `ν`-a.e. `u` lies in `K_E` (CONDITIONAL Q3-006, composed with Q3-005).  (2) `K_E` is compact
(Q3-007 / F0-019, BK1) hence closed hence measurable, so the a.e. membership gives the genuine measure statement `ν(K_E) = 1`.
(3) On `K_E`, F0-012 (BK2 `mass` through F0-006, BK6 `action`) gives `HasSum E ‖u‖²` (`‖u‖² = Σ_n I_n(u)`), reindexed `n = -m`;
hence `‖u‖² = Σ' m, E m = M`.

Contract: `hB : LLFPExtBirkhoffContract Φ` taken whole, no new field (used through Q3-005/Q3-006 [BK1/BK3/BK5/BK6], Q3-007 [BK1], F0-012 [BK2/BK6]).
The reference point `u_E ∈ K_E` of Q3-005/Q3-006 is not a hypothesis here: it is the inverse-Birkhoff field of zero phases
(`LLFPQ1024_inverseBirkhoff_mem`, no contract), so it is produced inside the headline.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3006Conditional
import LiebLiniger.FixedPeriod.Conditional.Q3007Conditional
import LiebLiniger.FixedPeriod.Conditional.F0012Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

section Torus

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ)

/-- The Birkhoff form `K_E = {u | ∀ n, ‖Φ_L(u)_n‖² = E_{-n}}` (Q1-024) is the image form
`{Φ_L⁻¹ z | ∀ m, ‖z_{-m}‖² = E_m}` (F0-019 / Q3-007) (no contract). -/
theorem LLFPQ3008_actionTorus_eq : LLFPQ1024ActionTorus Φ L E = LLFPActionTorus L Φ E := by
  ext u
  constructor
  · intro hu
    refine ⟨LLFPBirkhoffPeriodMap L Φ u, fun m => ?_, LLFPCond_aux_F6_left_inv L Φ u⟩
    have := hu (-m)
    rwa [neg_neg] at this
  · rintro ⟨z, hz, rfl⟩ n
    rw [LLFPCond_aux_F6_right_inv L Φ z]
    have := hz (-n)
    rwa [neg_neg] at this

/-- **Closedness / measurability of `K_E`** from the compactness of Q3-007 (`E ≥ 0` summable; BK1 through `hB`). -/
theorem LLFPQ3008_actionTorus_isCompact (hB : LLFPExtBirkhoffContract Φ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E) :
    IsCompact (LLFPQ1024ActionTorus Φ L E) := by
  rw [LLFPQ3008_actionTorus_eq]
  exact (LLFPQ3007Conditional_proposedShape L Φ hB E hE0 hE).2

theorem LLFPQ3008_actionTorus_measurableSet (hB : LLFPExtBirkhoffContract Φ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable E) : MeasurableSet (LLFPQ1024ActionTorus Φ L E) :=
  (LLFPQ3008_actionTorus_isCompact L Φ E hB hE0 hE).isClosed.measurableSet

/-- **Exact mass on `K_E`** (source `fld:eq:parseval`, `‖u‖² = Σ_n I_n(u) = Σ_m E_m`): every `u ∈ K_E` has `HasSum E ‖u‖²`
(F0-012 core: BK2 `mass` via F0-006, BK6 `action`), reindexed `n = -m`; no summability hypothesis on `E` is needed. -/
theorem LLFPQ3008_hasSum_of_mem (hB : LLFPExtBirkhoffContract Φ) {u : LLFPPeriodPhysicalL2 L}
    (hu : u ∈ LLFPQ1024ActionTorus Φ L E) : HasSum E (‖u‖ ^ 2) :=
  (LLFPF0012_conditional L Φ hB u E (LLFPQ1024_label_of_mem Φ hu)).2.1

theorem LLFPQ3008_normSq_eq_tsum_of_mem (hB : LLFPExtBirkhoffContract Φ) {u : LLFPPeriodPhysicalL2 L}
    (hu : u ∈ LLFPQ1024ActionTorus Φ L E) : ‖u‖ ^ 2 = ∑' m : ℤ, E m :=
  (LLFPQ3008_hasSum_of_mem L Φ E hB hu).tsum_eq.symm

end Torus

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q3-008` for every Wigner subsequential law** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): for ANY `(φ, ν)` carrying the Wigner
data of the Bethe vectors `ψ_l` of the admissible `D` (with `M = D.mass > 0`), `ν(K_E) = 1` (genuine measure of the measurable
set `K_E`) and `‖u‖² = M = Σ' m, E m` for `ν`-almost every `u`. -/
theorem LLFPQ3008_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (_hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) (LLFPQ1024ActionTorus Φ D.L D.E) = 1 ∧
      ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
        ‖u‖ ^ 2 = ∑' m : ℤ, D.E m := by
  have hu := LLFPQ1024_inverseBirkhoff_mem Φ D (fun _ => 0)
  have hae := LLFPQ3006_of_wigner Φ D hB hu ε hε hε0 ψ hψ hψB φ hφ ν hdata
  have hK : ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
      u ∈ LLFPQ1024ActionTorus Φ D.L D.E := by
    filter_upwards [hae] with u h using h.2.2
  have hmeas := LLFPQ3008_actionTorus_measurableSet D.L Φ D.E hB D.nonnegative D.mass_summable
  refine ⟨?_, ?_⟩
  · have h1 : (LLFPQ1024ActionTorus Φ D.L D.E : Set (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) =ᵐ[
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))] Set.univ := by
      rw [ae_eq_univ]; exact ae_iff.1 hK
    rw [measure_congr h1]; exact measure_univ
  · filter_upwards [hK] with u h using LLFPQ3008_normSq_eq_tsum_of_mem D.L Φ D.E hB h

/-- Same, stated with `M = D.mass`. -/
theorem LLFPQ3008_of_wigner_mass (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) (LLFPQ1024ActionTorus Φ D.L D.E) = 1 ∧
      ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))), ‖u‖ ^ 2 = D.mass :=
  LLFPQ3008_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata

/-- **`LLFP-Q3-008`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`; no new field): for the Bethe vectors `ψ_l` of the admissible
`D` with `M = D.mass > 0` there are a Wigner subsequence `φ` and law `ν` (carrying the Wigner data) such that `ν(K_E) = 1`
and `‖u‖² = M = Σ' m, E m` for `ν`-almost every `u`. -/
theorem LLFPQ3008_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) (LLFPQ1024ActionTorus Φ D.L D.E) = 1 ∧
        ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
          ‖u‖ ^ 2 = ∑' m : ℤ, D.E m := by
  have hu := LLFPQ1024_inverseBirkhoff_mem Φ D (fun _ => 0)
  obtain ⟨φ, hφ, ν, hdata, -⟩ := LLFPQ3006_conditional Φ D hB hu ε hε hε0 ψ hψ hψB
  exact ⟨φ, hφ, ν, hdata, LLFPQ3008_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
