/-
CONDITIONAL `LLFP-Q5-010` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Every nontrivial finite phase character has zero expectation".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.1182 (end of the proof of `fld:prop:Haar`), record `LLFP-Q5-010`: "For every nonzero finite ell supported on positive actions, the expectation
under nu of the corresponding active-phase character is zero."

Proof (the four steps of the record):
1. Q5-005 (`LLFPQ5005_conditional`) gives a nonreal `zeta` with `h_ell(zeta) != 0`.  Its extra hypothesis `K_E nonempty` is NOT assumed here:
   a Wigner law `nu` has `nu(K_E) = 1` (Q3-008, via `LLFPQ5011_wigner_support`), so `K_E` is nonempty (`ν ∅ = 0`).
2. Q4-014 (`LLFPQ4014_of_wigner`) applied to the global `C^1` test `b = F_ell` (Q5-006 `LLFPQ5006Conditional_birkhoffCharacter_C1`):
   `∫ {tau_zeta, F_ell} dnu = 0`.
3. Q5-009 (`LLFPQ5009_conditional`): `{tau_zeta, F_ell} = i h_ell(zeta) F_ell` on `K_E`, and `nu`-a.e. point lies in `K_E` (a closed hence measurable set,
   `nu(K_E) = 1`), so `i h_ell(zeta) ∫ F_ell dnu = 0`, hence `∫ F_ell dnu = 0` (division by the nonzero scalar `i h_ell(zeta)`).
4. Q5-007/Q5-011: on `K_E`, `F_ell = C_ell * (phase character)` with `C_ell > 0`; for the transported law `rho` (`angle_* rho = nu`, Q5-011) one gets
   `C_ell * ∫ phase character d rho = ∫ F_ell dnu = 0`, hence `∫ phase character d rho = 0`.

No contract field is added: `hB : LLFPExtBirkhoffContract Φ` is taken whole (the shared provider hypothesis) and consumed only through the used conditional parents
(Q3-008, Q4-014 [via Q3-008], Q5-005, Q5-006, Q5-009, Q5-011).  `hψB` (the Bethe-eigenvector property of the quantum states) is an object hypothesis, as in
Q3-004..Q3-008, Q4-013, Q4-014.  The bridge `LLFPhEll` (Q5-009, finsupp form) = `LLFPHEll` (Q5-004/Q5-005, function + finiteness form) is proved here
(`LLFPQ5010_hEll_eq`).
-/
import LiebLiniger.FixedPeriod.Conditional.Q5005
import LiebLiniger.FixedPeriod.Conditional.Q5009Headline
import LiebLiniger.FixedPeriod.Conditional.Q4014Conditional
import LiebLiniger.FixedPeriod.Conditional.Q5011Wigner

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.FiniteRotations
open scoped Topology

section Abstract

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The function support of a finsupp is finite. -/
theorem LLFPQ5010_finite_support (ell : ℤ →₀ ℤ) : (Function.support (⇑ell)).Finite :=
  ell.support.finite_toSet.subset fun _ hn => Finsupp.mem_support_iff.mpr hn

/-- The finsupp form `LLFPhEll` (Q5-009) and the function-plus-finiteness form `LLFPHEll` (Q5-004/Q5-005) of `h_ell` agree. -/
theorem LLFPQ5010_hEll_eq (ζ : ℂ) (E : ℤ → ℝ) (ell : ℤ →₀ ℤ) :
    LLFPhEll L Φ ζ E ell = LLFPHEll L Φ E (⇑ell) (LLFPQ5010_finite_support ell) ζ := by
  unfold LLFPhEll LLFPHEll
  have : (LLFPQ5010_finite_support ell).toFinset = ell.support := by
    ext _; simp
  rw [this]

/-- Every point of `ActionTorus` (F0-019 form of `K_E`) lies in `K_E` in the `LLFPInKE` form of Q5-002/Q5-009. -/
theorem LLFPQ5010_actionTorus_inKE (E : ℤ → ℝ) {u : LLFPPeriodPhysicalL2 L} (hu : u ∈ LLFPActionTorus L Φ E) :
    LLFPInKE L Φ E u := by
  rw [← LLFPQ3008_actionTorus_eq L Φ E] at hu
  exact fun n => hu n

/-- **Steps 2-3 (contract-free given the stationarity integral)**: if `nu` is carried by the measurable set `K_E`, `h_ell(zeta) != 0`, and the
stationarity integral `∫ {tau_zeta, F_ell} dnu` vanishes, then `∫ F_ell dnu = 0`. -/
theorem LLFPQ5010_integral_zero_of_stationary (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (ν : Measure (LLFPPeriodPhysicalL2 L)) (hν : ν (LLFPActionTorus L Φ E)ᶜ = 0)
    (ell : ℤ →₀ ℤ) (ζ : ℂ) (hh : LLFPhEll L Φ ζ E ell ≠ 0)
    (hstat : ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
      (LLFPBirkhoffCharacter L Φ ell) u ∂ν = 0) :
    ∫ u, LLFPBirkhoffCharacter L Φ ell u ∂ν = 0 := by
  have hae : ∀ᵐ u ∂ν, u ∈ LLFPActionTorus L Φ E := by
    rw [ae_iff]; exact hν
  have hint : ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
      (LLFPBirkhoffCharacter L Φ ell) u ∂ν =
      (Complex.I * LLFPhEll L Φ ζ E ell) * ∫ u, LLFPBirkhoffCharacter L Φ ell u ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hae.mono fun u hu => ?_)
    rw [LLFPQ5009_conditional L Φ hB ζ E ell u (LLFPQ5010_actionTorus_inKE L Φ E hu)]
  rw [hint] at hstat
  exact (mul_eq_zero.mp hstat).resolve_left (mul_ne_zero Complex.I_ne_zero hh)

end Abstract

section Wigner

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q5-010`, field-character form** (CONDITIONAL on `hB`; no new hypothesis, in particular NOT `K_E ≠ ∅`): for any Wigner pair `(φ, ν)` of the
admissible `D` and every nonzero finitely supported integer `ell` supported on positive actions `I_n^E = E_{-n} > 0`, `∫ F_ell dν = 0`, where
`F_ell(u) = ∏ Φ_L(u)_n^(ell_n^+) conj(Φ_L(u)_n)^(ell_n^-)` (Q5-006). -/
theorem LLFPQ5010_field_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν)
    (ell : ℤ →₀ ℤ) (hell : ell ≠ 0) (hactive : ∀ n ∈ ell.support, 0 < D.E (-n)) :
    ∫ u, LLFPBirkhoffCharacter D.L Φ ell u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 := by
  have hsupp := LLFPQ5011_wigner_support Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata
  have hmeas : MeasurableSet (LLFPActionTorus D.L Φ D.E) :=
    LLFPF19_torus_measurableSet D.L Φ D.E D.nonnegative D.mass_summable hB.toCanonicalMap
  have hcompl : (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) (LLFPActionTorus D.L Φ D.E)ᶜ = 0 :=
    (prob_compl_eq_zero_iff hmeas).2 hsupp
  -- `K_E` is nonempty because `ν(K_E) = 1` (discharges Q5-005's extra hypothesis)
  have hKE : ∃ u0 : LLFPPeriodPhysicalL2 D.L, LLFPInKE D.L Φ D.E u0 := by
    by_contra hcon
    have hempty : LLFPActionTorus D.L Φ D.E = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u hu => hcon ⟨u, LLFPQ5010_actionTorus_inKE D.L Φ D.E hu⟩
    rw [hempty] at hsupp
    simp at hsupp
  have hfun : ∀ n, D.E (-n) = 0 → (⇑ell : ℤ → ℤ) n = 0 := by
    intro n hn
    by_contra hne
    have := hactive n (Finsupp.mem_support_iff.mpr hne)
    rw [hn] at this
    exact lt_irrefl _ this
  have hne : (⇑ell : ℤ → ℤ) ≠ 0 := fun h => hell (Finsupp.ext (congrFun h))
  obtain ⟨-, ζ, hζ, hζne⟩ := LLFPQ5005_conditional D.L Φ hB D.E hKE (⇑ell) (LLFPQ5010_finite_support ell) hne hfun
  rw [← LLFPQ5010_hEll_eq D.L Φ ζ D.E ell] at hζne
  have hC1 := LLFPQ5006Conditional_birkhoffCharacter_C1 D.L Φ hB ell
  have h14 := LLFPQ4014_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata ζ hζ hC1
  exact LLFPQ5010_integral_zero_of_stationary D.L Φ hB D.E _ hcompl ell ζ hζne h14.2

/-- **`LLFP-Q5-010`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through `hB`, which is taken whole; no new contract field and no hypothesis beyond
the Wigner data, `hψB` and the original statement): for any Wigner pair `(φ, ν)` of the admissible `D`, every nonzero finitely supported integer `ell` supported on
positive actions has
* `∫ F_ell dν = 0` (field-character form, `F_ell` the Birkhoff character polynomial), and
* the transported law `ρ` on the active phase product (unique with `angle_* ρ = ν`, Q5-011) exists and every such `ρ` has `∫ ∏ θ_n^(ell_n) dρ = 0`
  (the expectation of the active-phase character, the original statement). -/
theorem LLFPQ5010_of_wigner (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))
    (hdata : LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν)
    (ell : ℤ →₀ ℤ) (hell : ell ≠ 0) (hactive : ∀ n ∈ ell.support, 0 < D.E (-n)) :
    ∫ u, LLFPBirkhoffCharacter D.L Φ ell u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 ∧
      (∃! ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action D.E)),
        Measure.map (LLFPAngleMap D.L Φ D.E D.nonnegative D.mass_summable)
            (ρ : Measure (ActionPhases (LLFPF19_action D.E))) =
          (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))) ∧
      ∀ ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action D.E)),
        Measure.map (LLFPAngleMap D.L Φ D.E D.nonnegative D.mass_summable)
            (ρ : Measure (ActionPhases (LLFPF19_action D.E))) =
          (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) →
        ∫ θ, LLFPPhaseCharacter (LLFPF19_action D.E) ell θ
          ∂(ρ : Measure (ActionPhases (LLFPF19_action D.E))) = 0 := by
  have hF := LLFPQ5010_field_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata ell hell hactive
  have hsupp := LLFPQ5011_wigner_support Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata
  refine ⟨hF, LLFPQ5011Conditional_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata, fun ρ hρ => ?_⟩
  obtain ⟨ρ0, -, -, -, huniq, -, hchar⟩ :=
    LLFPQ5011Conditional_headline D.L Φ hB D.E D.nonnegative D.mass_summable ν hsupp
  obtain ⟨C, hC, -, hCρ, -⟩ := hchar ell hactive
  have hρ0 : ρ = ρ0 := huniq ρ hρ
  subst hρ0
  rw [hF] at hCρ
  exact (mul_eq_zero.mp hCρ).resolve_left (Complex.ofReal_ne_zero.mpr hC.ne')

/-- **`LLFP-Q5-010`, existence form** (CONDITIONAL on `hB`): for the Bethe vectors `ψ_l` of the admissible `D` (`M = D.mass > 0`) there are a Wigner
subsequence `φ` and law `ν` carrying the Wigner data such that every nonzero finite `ell` supported on positive actions has `∫ F_ell dν = 0` and
`∫ ∏ θ_n^(ell_n) dρ = 0` for the transported law `ρ`.  (Non-vacuity of the Wigner pair, from Q3-008.) -/
theorem LLFPQ5010_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (nhds 0))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle D.L)) (D.count (ε l)))
    (hψ : ∀ l, ‖ψ l‖ = 1)
    (hψB : ∀ l, LLFPIsBetheVector D.L (ε l) (D.roots (ε l) (hε l)) (ψ l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle D.L))),
        LLFPQ3003_WignerData D.L ε hε (fun l => D.count (ε l)) D.mass ψ hψ φ ν ∧
        ∀ ell : ℤ →₀ ℤ, ell ≠ 0 → (∀ n ∈ ell.support, 0 < D.E (-n)) →
          ∫ u, LLFPBirkhoffCharacter D.L Φ ell u ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) = 0 ∧
            (∃! ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action D.E)),
              Measure.map (LLFPAngleMap D.L Φ D.E D.nonnegative D.mass_summable)
                  (ρ : Measure (ActionPhases (LLFPF19_action D.E))) =
                (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L))))) ∧
            ∀ ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action D.E)),
              Measure.map (LLFPAngleMap D.L Φ D.E D.nonnegative D.mass_summable)
                  (ρ : Measure (ActionPhases (LLFPF19_action D.E))) =
                (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle D.L)))) →
              ∫ θ, LLFPPhaseCharacter (LLFPF19_action D.E) ell θ
                ∂(ρ : Measure (ActionPhases (LLFPF19_action D.E))) = 0 := by
  obtain ⟨φ, hφ, ν, hdata, -⟩ := LLFPQ3008_conditional Φ D hB hM ε hε hε0 ψ hψ hψB
  exact ⟨φ, hφ, ν, hdata, fun ell hell hactive =>
    LLFPQ5010_of_wigner Φ D hB hM ε hε hε0 ψ hψ hψB φ hφ ν hdata ell hell hactive⟩

end Wigner

end LiebLiniger.FixedPeriod.Conditional
