/-
CONDITIONAL `LLFP-Q6-004` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"For admissible `E` and every compact `A : Sym^p H -> Sym^q H`, the full-family Wick expectation in `Psi_{eps,E}` tends to
`int b_A d lambda_E`" (FULL `eps -> 0+` limit).  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.1189-1196, record `LLFP-Q6-004`.

Carrier: `Wick_eps(A)` on the sector `N_eps = D.count eps` is `wickSectorMap` (accepted Q2-015; zero for `N < p`, coefficient
`eps^((p+q)/2) sqrt(N!(N+q-p)!)/(N-p)!`, output symmetrisation of `A (x) id`), and the expectation is `fixedNSectorWickExpectation`
(`<single N psi, single (N+q-p) (wickSectorMap psi)>` in the Fock space), exactly the expression whose Wigner limit is the compact-kernel clause of
Q2-018/Q2-022.  `psi = Psi_{eps,E}` is the Q6-001/G-chain Bethe vector at the floor occupations (`LLFPQ6003_vec`).  `b_A = wickKernelPolynomial`.

Proof: Q6-002 (`SubsequenceCriterion.tendsto_zero_right_of_subsequence`) reduces to positive null sequences; for each, `LLFPQ3003_wignerData_exists`
(= the clauses of Q2-018/Q2-022 incl. compact Wick convergence along the same `phi` as the law `nu`) gives `phi, nu`; `nu = lambda_E`:
* `M > 0`: Q5-014 (`LLFPQ5014_of_wigner`, uses `hB`);
* `M = 0`: support of `nu` in the ball `{||u||^2 <= 0} = {0}` gives `nu = delta_0` (equivalently the vacuum sector, `b_A(0)`, including the scalar
  case `p = q = 0`), and `lambda_E = delta_0` (F0-019, `hB.toCanonicalMap.mass`).
No contract field is added; `hB` is taken whole.
-/
import LiebLiniger.FixedPeriod.Conditional.Q6003Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology InnerProductSpace

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `⟨Ψ_{ε,E}, Wick_ε(A) Ψ_{ε,E}⟩`: the Wick expectation of `A : Sym^p H → Sym^q H` in the Bethe eigenvector of the sector
`N_ε = D.count ε` (value `0` for `ε ≤ 0`, never used). -/
def LLFPQ6004_wickExpectation (D : Actions) {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle D.L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) q) (ε : ℝ) : ℂ :=
  if hε : 0 < ε then
    fixedNSectorWickExpectation (volume : Measure (AddCircle D.L)) ε A (D.count ε) (LLFPQ6003_vec D ε hε)
  else 0

/-- The expectation is the Fock-space pairing of the Q6-001 carrier vector `Ψ_{ε,E}` with the sector Wick image. -/
theorem LLFPQ6004_wickExpectation_eq_fock (D : Actions) {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle D.L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) q) (ε : ℝ) (hε : 0 < ε) :
    LLFPQ6004_wickExpectation D A ε =
      inner ℂ (LLFPQ6_fockEigenstate D.bounds D.L ε hε D.E)
        (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle D.L)) n) 2
          (D.count ε + q - p)
          (wickSectorMap (volume : Measure (AddCircle D.L)) ε A (D.count ε) (LLFPQ6003_vec D ε hε))) := by
  unfold LLFPQ6004_wickExpectation fixedNSectorWickExpectation
  rw [dif_pos hε, LLFPQ6003_fock_eq D ε hε]

/-- A probability measure carried by the closed ball `{‖u‖² ≤ 0}` is the Dirac mass at `0`. -/
theorem LLFPQ6004_eq_dirac_of_ball_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [IsProbabilityMeasure ν] (h : ν {u : H | ‖u‖ ^ 2 ≤ 0} = 1) :
    ν = Measure.dirac 0 := by
  have hset : {u : H | ‖u‖ ^ 2 ≤ 0} = {0} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hu
      have : ‖u‖ ^ 2 = 0 := le_antisymm hu (sq_nonneg _)
      exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
    · rintro rfl; simp
  rw [hset] at h
  have hc : ν ({0} : Set H)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.singleton 0)]
    exact h
  ext s hs
  rw [← measure_inter_conull hc, Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : H) ∈ s
  · have : s ∩ {0} = {0} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · exact fun hx => hx.2
      · rintro rfl; exact ⟨h0, rfl⟩
    rw [this, h, Set.indicator_of_mem h0]; rfl
  · have : s ∩ {0} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, rfl⟩; exact h0 hx
    rw [this, measure_empty, Set.indicator_of_notMem h0]

/-- **Wigner step.**  Along every positive null sequence the Wick expectations of the Bethe vectors have a subsequence converging to
`∫ b_A dλ_E` (both mass cases; contract `hB` consumed whole, through Q5-014 when `M > 0`). -/
theorem LLFPQ6004_subsequence (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0)) {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle D.L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) q) (hA : IsCompactOperator A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun l => LLFPQ6004_wickExpectation D A (ε (φ l))) atTop
        (nhds (∫ u, wickKernelPolynomial (volume : Measure (AddCircle D.L)) A u
          ∂(LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable))) := by
  have hMN := LLFPQ6003_mass_tendsto D ε hε hε0
  set ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)) :=
    fun l => LLFPQ6003_vec D (ε l) (hε l) with hψdef
  have hψ : ∀ l, ‖ψ l‖ = 1 := fun l => LLFPQ6003_vec_norm D (ε l) (hε l)
  have hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l) :=
    fun l => LLFPQ6003_vec_isBethe D (ε l) (hε l)
  obtain ⟨φ, hφ, ν, hdata⟩ :=
    LLFPQ3003_wignerData_exists D.L ε hε hε0 (fun l => D.count (ε l)) D.mass hMN ψ hψ
  have hν : (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) =
      LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable := by
    by_cases hM0 : D.mass = 0
    · have hE : D.E = 0 := LLFPQ6_E_eq_zero D.nonnegative D.mass_summable hM0
      have h3 : LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable = Measure.dirac 0 :=
        LLFPF0019Conditional_zero D.L Φ hB D.E D.nonnegative D.mass_summable
          (fun m => by rw [hE]; rfl)
      rw [h3]
      have hsupp := hdata.1
      rw [hM0] at hsupp
      exact LLFPQ6004_eq_dirac_of_ball_zero _ hsupp
    · have hM : 0 < D.mass := lt_of_le_of_ne (tsum_nonneg D.nonnegative) (Ne.symm hM0)
      exact LLFPQ5014_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata
  refine ⟨φ, hφ, ?_⟩
  rw [← hν]
  have hw := (hdata.2.2.2 p q A hA).2
  refine hw.congr fun l => ?_
  unfold LLFPQ6004_wickExpectation
  rw [dif_pos (hε (φ l))]

/-- **`LLFP-Q6-004`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through `hB`, taken whole; no new contract field, no hypothesis beyond the
original statement): for admissible action data `D : Actions` (`E_m ≥ 0`, source weighted summability; `M = ∑ E_m ≥ 0` arbitrary) and every
compact `A : Sym^p H → Sym^q H` (all `p q : ℕ`, including `p = q = 0`),
`⟨Ψ_{ε,E}, Wick_ε(A) Ψ_{ε,E}⟩ → ∫ b_A dλ_E` as `ε → 0+` (the FULL one-sided limit along `𝓝[>] 0`), `b_A(u) = ⟨u^{⊗q}, A u^{⊗p}⟩`,
`λ_E = LLFPAngleLaw` (F0-019). -/
theorem LLFPQ6004_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle D.L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) q) (hA : IsCompactOperator A) :
    Tendsto (fun ε : ℝ => LLFPQ6004_wickExpectation D A ε) (𝓝[>] 0)
      (nhds (∫ u, wickKernelPolynomial (volume : Measure (AddCircle D.L)) A u
        ∂(LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable))) := by
  refine SubsequenceCriterion.tendsto_zero_right_of_subsequence
    (fun ε : ℝ => LLFPQ6004_wickExpectation D A ε) _ ?_
  intro e he he0
  exact LLFPQ6004_subsequence Φ D hB e he he0 A hA

end LiebLiniger.FixedPeriod.Conditional
