import LiebLiniger.FixedPeriod.Conditional.G002Quantum
import LiebLiniger.FixedPeriod.Conditional.Q6003Conditional

/-!
# LLFP-G-002: measurability and unit-disk bounds

The classical observable uses exactly the F0-019 angle law of Q6-003, extended by
zero off the measurable, full-measure admissible set. Its measurability and bound
follow from the pointwise Q6-003 limit along `ε_n = 1/(n+1)`. The only added
hypothesis is the existing whole `LLFPExtBirkhoffContract`, genuinely consumed by
Q6-003; the provider remains OPEN. No positive-mass or Bethe-vector hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

variable {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]
  (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The literal classical characteristic integral on the admissible set, with
zero extension on its null complement. The law is the F0-019 `LLFPAngleLaw`. -/
def LLFPG002_classicalWeyl (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (E : ℤ → ℝ) : ℂ := by
  classical
  exact if hE : E ∈ admissibleActionSet c L then
    ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
      ∂(LLFPAngleLaw L Φ E hE.1
        (admissibleActionSet_mass_energy_summable cb L Fact.out E hE).1)
  else 0

/-- On every admissible action sequence, the extension is the source integral. -/
theorem LLFPG002_classicalWeyl_eq (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    LLFPG002_classicalWeyl cb L Φ f E =
      ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂(LLFPAngleLaw L Φ E hE.1
          (admissibleActionSet_mass_energy_summable cb L Fact.out E hE).1) := by
  simp only [LLFPG002_classicalWeyl, dite_eq_left hE]

/-- The original quantum observable converges to the extension at every
admissible `E`, without excluding zero mass. -/
theorem LLFPG002_tendsto (hB : LLFPExtBirkhoffContract Φ)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) :
    Tendsto (fun ε : ℝ => LLFPQ6_weylExpectation cb L ε E f) (𝓝[>] 0)
      (𝓝 (LLFPG002_classicalWeyl cb L Φ f E)) := by
  let D : Actions := ⟨L, Fact.out, c, cb, E, hE.1,
    (fullWeightActionSum_ne_top_iff cb L E hE.1).1 hE.2.ne⟩
  rw [LLFPG002_classicalWeyl_eq cb L Φ f E hE]
  exact LLFPQ6003_conditional Φ D hB f

/-- The sequence prescribed in the node's source proof tends to zero from above. -/
theorem LLFPG002_eps_tendsto :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall (fun n => (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))⟩

/-- Pointwise limits of the zero-extended quantum diagonals are measurable on
the whole action space; hence the source classical function is measurable on
the admissible set. -/
theorem LLFPG002_classical_measurable (hB : LLFPExtBirkhoffContract Φ)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Measurable (LLFPG002_classicalWeyl cb L Φ f) := by
  classical
  let F : ℕ → (ℤ → ℝ) → ℂ := fun n E =>
    if E ∈ admissibleActionSet c L then
      LLFPQ6_weylExpectation cb L (1 / ((n : ℝ) + 1)) E f else 0
  apply measurable_of_tendsto_metrizable (f := F)
  · intro n
    exact Measurable.ite (admissibleActionSet_measurable c L)
      (LLFPG002_quantum_measurable cb L (1 / ((n : ℝ) + 1)) (by positivity) f)
      measurable_const
  · rw [tendsto_pi_nhds]
    intro E
    by_cases hE : E ∈ admissibleActionSet c L
    · simpa only [F, ite_eq_left hE, Function.comp_def] using
        (LLFPG002_tendsto cb L Φ hB f E hE).comp LLFPG002_eps_tendsto
    · simpa only [F, ite_eq_right hE, LLFPG002_classicalWeyl, dite_eq_right hE] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

/-- The closed unit-disk bound passes to the classical limit; the extension is
zero on the complement. -/
theorem LLFPG002_classical_norm_le_one (hB : LLFPExtBirkhoffContract Φ)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) :
    ‖LLFPG002_classicalWeyl cb L Φ f E‖ ≤ 1 := by
  by_cases hE : E ∈ admissibleActionSet c L
  · apply le_of_tendsto' ((LLFPG002_tendsto cb L Φ hB f E hE).comp
      LLFPG002_eps_tendsto).norm
    intro n
    exact LLFPG002_quantum_norm_le_one cb L _ (by positivity) f E
  · simp only [LLFPG002_classicalWeyl, dite_eq_right hE, norm_zero, zero_le_one]

/-- The measurable extension agrees almost surely with the classical limit of
the original (vacuum-extended) quantum observable. -/
theorem LLFPG002_tendsto_ae (hB : LLFPExtBirkhoffContract Φ)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ∀ᵐ E ∂fullWeightActionLaw cb L,
      Tendsto (fun ε : ℝ => LLFPQ6_weylExpectation cb L ε E f) (𝓝[>] 0)
        (𝓝 (LLFPG002_classicalWeyl cb L Φ f E)) :=
  (admissibleActionSet_ae cb L).mono (fun E hE => LLFPG002_tendsto cb L Φ hB f E hE)

/-- **LLFP-G-002, conditional headline.** Both source observables are measurable
and bounded by one. The classical observable is extended by zero off the
admissible set, with its exact source value included as the last conjunct.
Only `hB` is added, via the accepted conditional parent Q6-003. -/
theorem LLFPG002_conditional (hB : LLFPExtBirkhoffContract Φ)
    (ε : ℝ) (hε : 0 < ε) (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Measurable (fun E : ℤ → ℝ => LLFPQ6_weylExpectation cb L ε E f) ∧
    (∀ E : ℤ → ℝ, ‖LLFPQ6_weylExpectation cb L ε E f‖ ≤ 1) ∧
    Measurable (LLFPG002_classicalWeyl cb L Φ f) ∧
    (∀ E : ℤ → ℝ, ‖LLFPG002_classicalWeyl cb L Φ f E‖ ≤ 1) ∧
    (∀ (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L),
      LLFPG002_classicalWeyl cb L Φ f E =
        ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
          ∂(LLFPAngleLaw L Φ E hE.1
            (admissibleActionSet_mass_energy_summable cb L Fact.out E hE).1)) :=
  ⟨LLFPG002_quantum_measurable cb L ε hε f,
    LLFPG002_quantum_norm_le_one cb L ε hε f,
    LLFPG002_classical_measurable cb L Φ hB f,
    LLFPG002_classical_norm_le_one cb L Φ hB f,
    LLFPG002_classicalWeyl_eq cb L Φ f⟩

end LiebLiniger.FixedPeriod.Conditional
