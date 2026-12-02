/-
CONDITIONAL `LLFP-Q3-006` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Discriminant equality identifies every action coordinate".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1088 (labels `fld:eq:actioncontour`,
`fld:eq:torus`): if the entire discriminants of `u` and `u_E` agree, then `I_n(u) = I_n(u_E) = E_{-n}` for every integer `n`
(closed gaps = zero actions included), hence `u ∈ K_E`.

Carriers.  `Δ_u(λ) = periodRawDiscriminant L u λ` (F0-005/Q1-009); `I_n(u) = periodGapAction L u n` (F0-007, the contour/height action,
which is `0` on a closed gap) and, in Birkhoff form, `I_n(u) = ‖Φ_L(u)_n‖²` (`LLFPBirkhoffPeriodMap`, BK6);
`K_E = LLFPQ1024ActionTorus Φ L E = {u | ∀ n, ‖Φ_L(u)_n‖² = E (-n)}` (Q1-024).

Proof (the two steps of the record).  (1) The discriminant/action-fibre equivalence of F0-017
(`LLFPF0017_conditional_birkhoff`, stated for ALL `L²` potentials `u, v`, no regularity) applied to the entire equality gives
`I_n(u) = I_n(u_E)`; its converse half `LLFPF0017_actions_eq_of_discriminant_eq` is contract-free.  (2) `I_n(u_E) = E_{-n}` is the
membership `u_E ∈ K_E`; unfold the definition of `K_E`.  The headline composes with the CONDITIONAL Q3-005 (the entire equality for
`ν`-a.e. `u`): `ν`-a.e. `u` is in `K_E`.

Contract: `hB : LLFPExtBirkhoffContract Φ` only through F0-017 (BK1/BK3/BK6) and Q3-005 (Q3-004/Q3-003/Q1-024); no new field.
The contract-free core `LLFPQ3006_gapAction_eq_of_discriminant_eq` (labelled gap actions agree) needs none.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3005Conditional
import LiebLiniger.FixedPeriod.Conditional.F0017Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.Conditional.F0017 LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped Topology

/-- **Contract-free core.**  Equality of the ENTIRE discriminants (all `λ ∈ ℂ`) of two `L²` potentials gives equality of every
labelled gap action `I_n`, `n ∈ ℤ` (closed gaps included).  No Birkhoff contract, no regularity of `u, v`. -/
theorem LLFPQ3006_gapAction_eq_of_discriminant_eq (L : ℝ) [Fact (0 < L)] (u v : LLFPPeriodPhysicalL2 L)
    (hΔ : ∀ lam : ℂ, periodRawDiscriminant L u lam = periodRawDiscriminant L v lam) (n : ℤ) :
    periodGapAction L u n = periodGapAction L v n :=
  LLFPF0017_actions_eq_of_discriminant_eq L u v hΔ n

section Core

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q3-006`, core implication, Birkhoff form** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through F0-017: BK1/BK3/BK6): for
`u_E ∈ K_E` and any `u` with `Δ_u = Δ_{u_E}` on all of `ℂ`, `I_n(u) = I_n(u_E) = E_{-n}` for every integer `n`, where
`I_n = ‖Φ_L(·)_n‖²`. -/
theorem LLFPQ3006_actions_eq (L : ℝ) [Fact (0 < L)] (E : ℤ → ℝ) (hB : LLFPExtBirkhoffContract Φ)
    {u uE : LLFPPeriodPhysicalL2 L} (huE : uE ∈ LLFPQ1024ActionTorus Φ L E)
    (hΔ : ∀ lam : ℂ, periodRawDiscriminant L u lam = periodRawDiscriminant L uE lam) :
    ∀ n : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2 = ‖(LLFPBirkhoffPeriodMap L Φ uE : ℤ → ℂ) n‖ ^ 2 ∧
      ‖(LLFPBirkhoffPeriodMap L Φ uE : ℤ → ℂ) n‖ ^ 2 = E (-n) := fun n =>
  ⟨(LLFPF0017_conditional_birkhoff L Φ hB u uE).1 hΔ n, huE n⟩

/-- The same in terms of the contour/height gap actions: `I_n(u) = I_n(u_E) = E_{-n}` with `I_n = periodGapAction L · n`
(`I_n(u_E) = E_{-n}` by BK6, `gapAction_eq_normSq`).  The first equality is contract-free
(`LLFPQ3006_gapAction_eq_of_discriminant_eq`). -/
theorem LLFPQ3006_gapAction_eq_torus (L : ℝ) [Fact (0 < L)] (E : ℤ → ℝ) (hB : LLFPExtBirkhoffContract Φ)
    {u uE : LLFPPeriodPhysicalL2 L} (huE : uE ∈ LLFPQ1024ActionTorus Φ L E)
    (hΔ : ∀ lam : ℂ, periodRawDiscriminant L u lam = periodRawDiscriminant L uE lam) :
    ∀ n : ℤ, periodGapAction L u n = periodGapAction L uE n ∧ periodGapAction L uE n = E (-n) := fun n =>
  ⟨LLFPQ3006_gapAction_eq_of_discriminant_eq L u uE hΔ n, by
    rw [← gapAction_eq_normSq L hB uE n]; exact huE n⟩

/-- **`LLFP-Q3-006`, core, source form** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through F0-017): if the entire discriminants of `u`
and `u_E ∈ K_E` agree then `u ∈ K_E`.  Stated for every `L²` potential `u` (no smoothness). -/
theorem LLFPQ3006_discriminant_eq_implies_actionTorus (L : ℝ) [Fact (0 < L)] (E : ℤ → ℝ)
    (hB : LLFPExtBirkhoffContract Φ) {u uE : LLFPPeriodPhysicalL2 L} (huE : uE ∈ LLFPQ1024ActionTorus Φ L E)
    (hΔ : ∀ lam : ℂ, periodRawDiscriminant L u lam = periodRawDiscriminant L uE lam) :
    u ∈ LLFPQ1024ActionTorus Φ L E := fun n => by
  rw [(LLFPQ3006_actions_eq Φ L E hB huE hΔ n).1]; exact huE n

/-- Pointwise corollary on the a.e. set: the set of `u` with `Δ_u ≡ Δ_{u_E}` lies in `K_E`. -/
theorem LLFPQ3006_discriminantFibre_subset (L : ℝ) [Fact (0 < L)] (E : ℤ → ℝ)
    (hB : LLFPExtBirkhoffContract Φ) {uE : LLFPPeriodPhysicalL2 L} (huE : uE ∈ LLFPQ1024ActionTorus Φ L E) :
    {u : LLFPPeriodPhysicalL2 L | ∀ lam : ℂ, periodRawDiscriminant L u lam = periodRawDiscriminant L uE lam} ⊆
      LLFPQ1024ActionTorus Φ L E :=
  fun _ hu => LLFPQ3006_discriminant_eq_implies_actionTorus Φ L E hB huE hu

end Core

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q3-006` for every Wigner subsequence** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): for any `(φ, ν)` carrying the Wigner
data, `ν`-a.e. `u` has `I_n(u) = I_n(u_E) = E_{-n}` for all `n` and lies in `K_E`.  `ν`-almost-everywhere membership (no
measurability of `K_E` is needed for an a.e. statement). -/
theorem LLFPQ3006_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
      (∀ n : ℤ, periodGapAction D.L u n = periodGapAction D.L uE n ∧ periodGapAction D.L uE n = D.E (-n)) ∧
      (∀ n : ℤ, ‖(LLFPBirkhoffPeriodMap D.L Φ u : ℤ → ℂ) n‖ ^ 2 = D.E (-n)) ∧
        u ∈ LLFPQ1024ActionTorus Φ D.L D.E := by
  filter_upwards [LLFPQ3005_of_wigner Φ D hB hu ε hε hε0 ψ hψ hψB φ hφ ν hdata] with u hΔ
  exact ⟨LLFPQ3006_gapAction_eq_torus Φ D.L D.E hB hu hΔ,
    LLFPQ3006_discriminant_eq_implies_actionTorus Φ D.L D.E hB hu hΔ,
    LLFPQ3006_discriminant_eq_implies_actionTorus Φ D.L D.E hB hu hΔ⟩

/-- **`LLFP-Q3-006`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through F0-017 and Q3-005; no new field): for the Bethe
vectors `ψ_l` of `D` and `u_E ∈ K_E` there are a Wigner subsequence `φ` and law `ν` such that `ν`-almost every `u` lies in
`K_E = {u | ∀ n, ‖Φ_L(u)_n‖² = E_{-n}}`, i.e. `I_n(u) = E_{-n}` for all `n` (`ν` is supported on `K_E`). -/
theorem LLFPQ3006_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
          u ∈ LLFPQ1024ActionTorus Φ D.L D.E := by
  obtain ⟨φ, hφ, ν, hdata, h⟩ := LLFPQ3005_conditional Φ D hB hu ε hε hε0 ψ hψ hψB
  exact ⟨φ, hφ, ν, hdata, by
    filter_upwards [h] with u hΔ
    exact LLFPQ3006_discriminant_eq_implies_actionTorus Φ D.L D.E hB hu hΔ⟩

/-- The measure statement `ν(K_E) = 1` for the Wigner law (value of the outer measure `ν`; `MeasureTheory.measure_congr` needs no
measurability of `K_E`). -/
theorem LLFPQ3006_measure_eq_one (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    {uE : LLFPPeriodPhysicalL2 D.L} (hu : uE ∈ LLFPQ1024ActionTorus Φ D.L D.E)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν) :
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) (LLFPQ1024ActionTorus Φ D.L D.E) = 1 := by
  have hae : ∀ᵐ u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))),
      u ∈ LLFPQ1024ActionTorus Φ D.L D.E := by
    filter_upwards [LLFPQ3006_of_wigner Φ D hB hu ε hε hε0 ψ hψ hψB φ hφ ν hdata] with u h using h.2.2
  have h1 : (LLFPQ1024ActionTorus Φ D.L D.E : Set (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) =ᵐ[
      (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))] Set.univ := by
    rw [ae_eq_univ]; exact ae_iff.1 hae
  rw [measure_congr h1]; exact measure_univ

end Headline

end LiebLiniger.FixedPeriod.Conditional
