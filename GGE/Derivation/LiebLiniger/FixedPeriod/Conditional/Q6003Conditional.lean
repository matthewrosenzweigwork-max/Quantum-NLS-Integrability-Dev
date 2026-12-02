/-
CONDITIONAL `LLFP-Q6-003` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"For admissible `E` and every `f ∈ H`, `⟨Ψ_{ε,E}, B_ε(f) Ψ_{ε,E}⟩ → ∫ e^{2i Re⟨f,u⟩} λ_E(du)` as `ε ↓ 0`" (FULL `ε ↓ 0` limit).
Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1188-1189 (`fld:eq:eigenWeyl`),
record `LLFP-Q6-003`.

Proof (the four steps of the record):
* `ε N_ε → M` (`Actions.quantumMass_tendsto`, `quantumMass_eq`);
* `M > 0`: for every positive null sequence `ε_n`, Q2-018/Q2-020 (`LLFPQ3003_wignerData_exists`, `llfpQ2020_characteristic_convergence_aux`,
  as assembled in Q2-022) give a subsequence `φ` and a law `ν` with the Weyl convergence `⟨ψ, B f ψ⟩ → ∫ e^{2i Re⟨f,u⟩} dν`; Q5-014
  (`LLFPQ5014_of_wigner`, which uses Q3-008 through Q5-010/Q5-011) identifies `ν = λ_E` (`LLFPAngleLaw`); Q6-002
  (`SubsequenceCriterion.tendsto_zero_right_of_subsequence`) upgrades "every sequence has a subsequence converging to the same limit" to the
  `𝓝[>] 0` limit;
* `M = 0`: Q6-001 (`LLFPQ6001_conditional`, the vacuum branch), with `λ_0 = δ_0` on both sides.

No contract field is added: `hB : LLFPExtBirkhoffContract Φ` is taken whole and consumed only through Q5-014 (via Q5-010/Q5-011/Q3-008) and
Q6-001 (BK2); the Bethe vectors are those of the Q6-001 carrier (`LLFPQ6_weylExpectation`).  No `hψB`-type hypothesis remains: the vector is
constructed (`Q6003Bridge`) and shown to be a Bethe vector with the roots `D.roots ε`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q6003Bridge
import LiebLiniger.FixedPeriod.Conditional.Q5014Conditional
import LiebLiniger.FixedPeriod.SubsequenceCriterion

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology InnerProductSpace

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `ε_n N_{ε_n} → M` along every positive null sequence (frozen `ε N_ε → M`). -/
theorem LLFPQ6003_mass_tendsto (D : Actions) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun l => ε l * (D.count (ε l) : ℝ)) atTop (nhds D.mass) := by
  have hεIoi : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have h := (D.quantumMass_tendsto).comp hεIoi
  refine h.congr fun l => ?_
  exact D.quantumMass_eq (ε l)

/-- **Wigner step** (`M > 0`): along every positive null sequence the Weyl expectation of the Bethe vectors has a subsequence converging to
`∫ e^{2i Re⟨f,u⟩} dλ_E`.  Contract `hB` is consumed whole through Q5-014. -/
theorem LLFPQ6003_subsequence (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (f : Lp ℂ 2 (volume : Measure (AddCircle D.L))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun l => LLFPQ6_weylExpectation D.bounds D.L (ε (φ l)) D.E f) atTop
        (nhds (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
          ∂(LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable))) := by
  have hMN := LLFPQ6003_mass_tendsto D ε hε hε0
  set ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)) :=
    fun l => LLFPQ6003_vec D (ε l) (hε l) with hψdef
  have hψ : ∀ l, ‖ψ l‖ = 1 := fun l => LLFPQ6003_vec_norm D (ε l) (hε l)
  have hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l) :=
    fun l => LLFPQ6003_vec_isBethe D (ε l) (hε l)
  obtain ⟨φ, hφ, ν, hdata⟩ :=
    LLFPQ3003_wignerData_exists D.L ε hε hε0 (fun l => D.count (ε l)) D.mass hMN ψ hψ
  have hν := LLFPQ5014_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata
  choose νd hlim hmarg using fun (d : ℕ) (hd : 1 ≤ d) => hdata.2.2.1 d hd
  have hconv := llfpQ2020_characteristic_convergence_aux D.L ε hε hε0 (fun l => D.count (ε l)) D.mass
    hMN ψ hψ φ hφ νd hlim ν hdata.1 hmarg f
  refine ⟨φ, hφ, ?_⟩
  rw [← hν]
  refine hconv.congr fun l => ?_
  exact (LLFPQ6003_weylExpectation_eq D (ε (φ l)) (hε (φ l)) f).symm

/-- **`LLFP-Q6-003`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through `hB`, taken whole; no new contract field and no hypothesis beyond the
original statement): for the admissible action data `D : Actions` (`E_m ≥ 0`, source weighted summability; `M = ∑ E_m ≥ 0` arbitrary, the cases
`M = 0` and `M > 0` are both covered) and every `f ∈ L²(T_L)`,
`⟨Ψ_{ε,E}, B_ε(f) Ψ_{ε,E}⟩ → ∫ exp(2 i Re⟨f,u⟩) λ_E(du)` as `ε → 0+` (the FULL one-sided limit along `𝓝[>] 0`), where `Ψ_{ε,E}` is the Bethe
eigenvector at the floor occupations (`LLFPQ6_fockEigenstate`), `B_ε(f) = exponentialWeyl ε f` and `λ_E = LLFPAngleLaw` (F0-019). -/
theorem LLFPQ6003_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    (f : Lp ℂ 2 (volume : Measure (AddCircle D.L))) :
    Tendsto (fun ε : ℝ => LLFPQ6_weylExpectation D.bounds D.L ε D.E f) (𝓝[>] 0)
      (nhds (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂(LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable))) := by
  by_cases hM0 : D.mass = 0
  · -- vacuum branch (Q6-001); `λ_E = δ_0` on both sides
    have hE : D.E = 0 := LLFPQ6_E_eq_zero D.nonnegative D.mass_summable hM0
    have h1 := (LLFPQ6001_conditional D.bounds D.L hB D.E (LLFPQ1024_mem_admissibleActionSet D) hM0).1 f
    have h2 : LLFPQ6_angleLaw D.L Φ D.E = Measure.dirac 0 := by
      rw [hE]; exact LLFPQ6_angleLaw_zero D.L hB.toCanonicalMap.mass
    have h3 : LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable = Measure.dirac 0 :=
      LLFPF0019Conditional_zero D.L Φ hB D.E D.nonnegative D.mass_summable (fun m => by rw [hE]; rfl)
    rw [h3]
    rw [h2] at h1
    exact h1
  · have hM : 0 < D.mass := lt_of_le_of_ne (tsum_nonneg D.nonnegative) (Ne.symm hM0)
    refine SubsequenceCriterion.tendsto_zero_right_of_subsequence
      (fun ε : ℝ => LLFPQ6_weylExpectation D.bounds D.L ε D.E f) _ ?_
    intro e he he0
    exact LLFPQ6003_subsequence Φ D hB hM e he he0 f

end LiebLiniger.FixedPeriod.Conditional
