/-
CONDITIONAL `LLFP-Q5-011` (support-only, not rooted, no ledger credit): "Transport the supported field law to active phases".
Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1182 (proof of `fld:prop:Haar`):
"Pull `nu` back to the product of the circles for `I_n^E > 0` through the homeomorphism defining `fld:eq:torus`."

Statement (node record): a Borel probability `nu` with `nu(K_E) = 1` induces a unique Borel probability `rho` on the countable product
of circles indexed by `{n : I_n^E > 0}`, through the inverse of the homeomorphism of Q3-007; integrals of finite characters of `rho` equal
the corresponding field-character integrals of `nu`.

Carriers (all existing, none new): the phase product is the F0-018 object `ActionPhases (E(-.)) = ({n // 0 < E(-n)} → Circle)`
(`LLFPF19_action E n = E (-n) = I_n^E`); `K_E = LLFPActionTorus L Φ E` (F0-019, equal to the Q1-024 form `LLFPQ1024ActionTorus`,
`LLFPQ3008_actionTorus_eq`); the phase homeomorphism is the Q3-007 map `LLFPQ3007PhaseHomeomorph` (`theta ↦ Phi_L⁻¹((sqrt(E_{-n}) theta_n)_n)`,
value pinned to `LLFPAngleMap`); the finite character of `rho` is the Q5-007 `LLFPPhaseCharacter` (`prod_n theta_n^(ell_n)`) and the field character
of `nu` is the Q5-006 Birkhoff character polynomial `LLFPBirkhoffCharacter L Φ ell` (`F_ell(u) = prod Phi_L(u)_n^(ell_n^+) conj(Phi_L(u)_n)^(ell_n^-)`),
related on `K_E` by the Q5-007 identity `F_ell(angle theta) = C_ell * prod_n theta_n^(ell_n)`, `C_ell = prod (E_{-n})^(|ell_n|/2) > 0`.

The abstract transport (`Q5011Transport`, contract-free) needs only a homeomorphism onto a measurable set.  The Q3-007 homeomorphism
exists only under the shared provider contract `hB : LLFPExtBirkhoffContract Φ` (EXT-BIRKHOFF stays OPEN), consumed solely through
`hB.toCanonicalMap` (BK1 continuity of `Phi_L⁻¹`, via Q3-007/F0-019/F0-006): without it `LLFPQ3007PhaseHomeomorph` is not defined and
`K_E` need not be compact or even measurable.  The hypothesis `nu(K_E) = 1` is the node's own hypothesis (supplied by Q3-008 for Wigner laws).

Aux names `LLFPCond_aux_Q5011_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5007Torus
import LiebLiniger.FixedPeriod.Conditional.Q5011Transport

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.FiniteRotations

section Headline

variable (L : ℝ) [Fact (0 < L)] [MeasurableSpace (LLFPPeriodPhysicalL2 L)]
  [BorelSpace (LLFPPeriodPhysicalL2 L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)
  (ν : ProbabilityMeasure (LLFPPeriodPhysicalL2 L))

include hB

/-- **`LLFP-Q5-011`, packet shape** (CONDITIONAL on `LLFP-EXT-BIRKHOFF` through the Q3-007 homeomorphism): for a Borel probability `nu` on
`H = L^2(T_L; C)` with `nu(K_E) = 1` there is a UNIQUE Borel probability `rho` on the active phase product whose image under the angle map
`theta ↦ Phi_L⁻¹((sqrt(E_{-n}) theta_n)_n)` is `nu`. -/
theorem LLFPQ5011Conditional_activePhase_transport
    (hν : (ν : Measure (LLFPPeriodPhysicalL2 L)) (LLFPActionTorus L Φ E) = 1) :
    ∃! ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action E)),
      Measure.map (LLFPAngleMap L Φ E hE0 hE) (ρ : Measure (ActionPhases (LLFPF19_action E))) =
        (ν : Measure (LLFPPeriodPhysicalL2 L)) :=
  LLFPQ5011_transport_existsUnique (LLFPF19_torus_measurableSet L Φ E hE0 hE hB.toCanonicalMap)
    (LLFPQ3007PhaseHomeomorph L Φ E hE0 hE hB.toCanonicalMap) ν hν

/-- **`LLFP-Q5-011`, headline** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): let `e := LLFPQ3007PhaseHomeomorph` be the Q3-007 phase homeomorphism
`ActionPhases (E(-.)) ≃ₜ K_E`.  For every Borel probability `nu` on `H` with `nu(K_E) = 1` there is a Borel probability `rho` on the countable
product of circles over `{n : E_{-n} > 0}` with
1. `rho = e⁻¹_* (nu|_{K_E})` (the image of `nu` restricted to `K_E`, as a law on the subtype, under the continuous inverse of `e`);
2. `angle_* rho = nu` (the forward pushforward recovers `nu`), and `e_* rho = nu|_{K_E}` on the subtype;
3. uniqueness: every Borel probability `rho'` with `angle_* rho' = nu` equals `rho`;
4. for every `chi` on the phases, `∫ chi d rho = ∫ (chi ∘ e⁻¹ on K_E, 0 off K_E) d nu`;
5. for every finite integer sequence `ell` supported on positive actions, with `C_ell = prod_n (E_{-n})^(|ell_n|/2) > 0`:
   `C_ell * ∫ prod_n theta_n^(ell_n) d rho = ∫ F_ell d nu` (`F_ell` the Birkhoff character polynomial), equivalently
   `∫ prod_n theta_n^(ell_n) d rho = ∫ C_ell⁻¹ F_ell d nu`. -/
theorem LLFPQ5011Conditional_headline
    (hν : (ν : Measure (LLFPPeriodPhysicalL2 L)) (LLFPActionTorus L Φ E) = 1) :
    ∃ ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action E)),
      (ρ : Measure (ActionPhases (LLFPF19_action E))) =
        Measure.map (LLFPQ3007PhaseHomeomorph L Φ E hE0 hE hB.toCanonicalMap).symm
          (Measure.comap (Subtype.val : LLFPActionTorus L Φ E → LLFPPeriodPhysicalL2 L)
            (ν : Measure (LLFPPeriodPhysicalL2 L))) ∧
      Measure.map (LLFPAngleMap L Φ E hE0 hE) (ρ : Measure (ActionPhases (LLFPF19_action E))) =
        (ν : Measure (LLFPPeriodPhysicalL2 L)) ∧
      Measure.map (LLFPQ3007PhaseHomeomorph L Φ E hE0 hE hB.toCanonicalMap)
          (ρ : Measure (ActionPhases (LLFPF19_action E))) =
        Measure.comap (Subtype.val : LLFPActionTorus L Φ E → LLFPPeriodPhysicalL2 L)
          (ν : Measure (LLFPPeriodPhysicalL2 L)) ∧
      (∀ ρ' : ProbabilityMeasure (ActionPhases (LLFPF19_action E)),
        Measure.map (LLFPAngleMap L Φ E hE0 hE) (ρ' : Measure (ActionPhases (LLFPF19_action E))) =
          (ν : Measure (LLFPPeriodPhysicalL2 L)) → ρ' = ρ) ∧
      (∀ χ : ActionPhases (LLFPF19_action E) → ℂ,
        ∫ θ, χ θ ∂(ρ : Measure (ActionPhases (LLFPF19_action E))) =
          ∫ u, LLFPQ5011FieldExtension (LLFPQ3007PhaseHomeomorph L Φ E hE0 hE hB.toCanonicalMap) χ u
            ∂(ν : Measure (LLFPPeriodPhysicalL2 L))) ∧
      ∀ ell : ℤ →₀ ℤ, (∀ n ∈ ell.support, 0 < LLFPF19_action E n) →
        ∃ C : ℝ, 0 < C ∧ C = ∏ n ∈ ell.support, (E (-n)) ^ (((ell n).natAbs : ℝ) / 2) ∧
          (C : ℂ) * ∫ θ, LLFPPhaseCharacter (LLFPF19_action E) ell θ
              ∂(ρ : Measure (ActionPhases (LLFPF19_action E))) =
            ∫ u, LLFPBirkhoffCharacter L Φ ell u ∂(ν : Measure (LLFPPeriodPhysicalL2 L)) ∧
          ∫ θ, LLFPPhaseCharacter (LLFPF19_action E) ell θ
              ∂(ρ : Measure (ActionPhases (LLFPF19_action E))) =
            ∫ u, (C : ℂ)⁻¹ * LLFPBirkhoffCharacter L Φ ell u ∂(ν : Measure (LLFPPeriodPhysicalL2 L)) := by
  have hK := LLFPF19_torus_measurableSet L Φ E hE0 hE hB.toCanonicalMap
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ :=
    LLFPQ5011_transport hK (LLFPQ3007PhaseHomeomorph L Φ E hE0 hE hB.toCanonicalMap) ν hν
  refine ⟨ρ, h1, h2, h3, h4, h5, fun ell hactive => ?_⟩
  have hemb := (LLFPF19_angleMap_isClosedEmbedding L Φ E hE0 hE hB.toCanonicalMap).measurableEmbedding
  have h2' : Measure.map (LLFPAngleMap L Φ E hE0 hE) (ρ : Measure (ActionPhases (LLFPF19_action E))) =
      (ν : Measure (LLFPPeriodPhysicalL2 L)) := h2
  have hF : ∫ u, LLFPBirkhoffCharacter L Φ ell u ∂(ν : Measure (LLFPPeriodPhysicalL2 L)) =
      ((LLFPCharacterAmplitude (LLFPF19_action E) ell : ℝ) : ℂ) *
        ∫ θ, LLFPPhaseCharacter (LLFPF19_action E) ell θ
          ∂(ρ : Measure (ActionPhases (LLFPF19_action E))) := by
    rw [← h2', hemb.integral_map, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ =>
      LLFPQ5007_birkhoffCharacter_angleMap L Φ E hE0 hE ell hactive θ)
  have hpos := LLFPCond_aux_Q5007_amplitude_pos E ell hactive
  have hne : ((LLFPCharacterAmplitude (LLFPF19_action E) ell : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨LLFPCharacterAmplitude (LLFPF19_action E) ell, hpos, rfl, hF.symm, ?_⟩
  rw [integral_const_mul, hF]
  field_simp

end Headline

/-! ### Non-vacuity of `nu(K_E) = 1`: the angle law `lambda_E` -/

section AngleLaw

variable (L : ℝ) [Fact (0 < L)] [MeasurableSpace (LLFPPeriodPhysicalL2 L)]
  [BorelSpace (LLFPPeriodPhysicalL2 L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

include hB

/-- The hypothesis `nu(K_E) = 1` is satisfied by `nu = lambda_E` (F0-019), and the transported law of `lambda_E` is the product Haar
probability `countableCircleHaar` (so the transport is not vacuous and recovers the source's `lambda_E` as the image of Haar measure). -/
theorem LLFPQ5011Conditional_angleLaw_phaseHaar (ν : ProbabilityMeasure (LLFPPeriodPhysicalL2 L))
    (hν : (ν : Measure (LLFPPeriodPhysicalL2 L)) = LLFPAngleLaw L Φ E hE0 hE) :
    (ν : Measure (LLFPPeriodPhysicalL2 L)) (LLFPActionTorus L Φ E) = 1 ∧
      ∀ ρ : ProbabilityMeasure (ActionPhases (LLFPF19_action E)),
        Measure.map (LLFPAngleMap L Φ E hE0 hE) (ρ : Measure (ActionPhases (LLFPF19_action E))) =
          (ν : Measure (LLFPPeriodPhysicalL2 L)) →
        ρ = LLFPUnitTorusCandidate.countableCircleHaar (ActiveAction (LLFPF19_action E)) := by
  refine ⟨hν ▸ (LLFPF19_angleLaw_support L Φ E hE0 hE hB.toCanonicalMap).1, fun ρ hρ => ?_⟩
  have hemb := (LLFPF19_angleMap_isClosedEmbedding L Φ E hE0 hE hB.toCanonicalMap).measurableEmbedding
  exact Subtype.ext (hemb.map_injective (hρ.trans (hν.trans rfl)))

end AngleLaw

end LiebLiniger.FixedPeriod.Conditional
