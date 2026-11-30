import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedExpansion
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxAssembly

/-! ===== Round 92 (hard-chain): the HI-09 and HI-10 source-facing roots, with the exact approved literal types.
HI-09: `positiveGradeTemporalIdentity_holds` (first assertion, all positive grades; nonpositive grades by the frozen
boundary lemma) and `mixedTemporalEstimate_holds` (second assertion).  HI-10: the frozen checked implication
`hi10_of_mixedTemporalEstimate`, now discharged.  No hypothesis is attached to either root. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ComplexConjugate NNReal

namespace NlsGge.InfiniteVolume.Hierarchy

section HI09
open CP7HI09Probe

/-- **thm:HI-09** (exact approved literal type; Terra r62 statement) -/
theorem temporal_positiveCoefficient_identities :
    (∀ (j : ℕ) (u : ℝ → ℝ → ℂ), IsSolution j u →
      ∀ (n : ℕ) (m : ℤ) (t x : ℝ),
      deriv (fun s => coefficient n m (u s) x) t =
        (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * j + 1),
          (-Complex.I) ^ ℓ *
            (matrixCoefficient j ℓ (u t) x 1 0 * coefficient (n + ℓ) (m - 1) (u t) x -
              2 * matrixCoefficient j ℓ (u t) x 0 0 * coefficient (n + ℓ) m (u t) x -
              matrixCoefficient j ℓ (u t) x 0 1 * coefficient (n + ℓ) (m + 1) (u t) x)) ∧
    (∀ (S : Finset ℕ) (α : S → ℕ), ∃ (A M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (n : ℕ) (t : S → ℝ) (x : ℝ),
        (∑ m ∈ Finset.Icc 1 (n + 1),
          ‖mixedTimeDerivative α (fun s => coefficient n (m : ℤ) (u s) x) t‖ ^ 2) ≤
        C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M *
          ((n : ℝ) + 1) ^ (2 * ∑ j : S, α j) *
          ∑ ℓ ∈ Finset.range ((∑ j : S, 2 * (j : ℕ) * α j) + 1),
            NlsGge.Hierarchy.Positive.density (n + ℓ) (u t) x) :=
  hi09_of_positiveGrades_mixedEstimate HI09Series.positiveGradeTemporalIdentity_holds
    HI09Series.mixedTemporalEstimate_holds

/-- type-fidelity witness: the production `hi09Statement` is the approved literal proposition -/
theorem hi09_statement_eq_approved_type : hi09Statement = (
    (∀ (j : ℕ) (u : ℝ → ℝ → ℂ), IsSolution j u →
      ∀ (n : ℕ) (m : ℤ) (t x : ℝ),
      deriv (fun s => coefficient n m (u s) x) t =
        (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * j + 1),
          (-Complex.I) ^ ℓ *
            (matrixCoefficient j ℓ (u t) x 1 0 * coefficient (n + ℓ) (m - 1) (u t) x -
              2 * matrixCoefficient j ℓ (u t) x 0 0 * coefficient (n + ℓ) m (u t) x -
              matrixCoefficient j ℓ (u t) x 0 1 * coefficient (n + ℓ) (m + 1) (u t) x)) ∧
    (∀ (S : Finset ℕ) (α : S → ℕ), ∃ (A M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (n : ℕ) (t : S → ℝ) (x : ℝ),
        (∑ m ∈ Finset.Icc 1 (n + 1),
          ‖mixedTimeDerivative α (fun s => coefficient n (m : ℤ) (u s) x) t‖ ^ 2) ≤
        C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M *
          ((n : ℝ) + 1) ^ (2 * ∑ j : S, α j) *
          ∑ ℓ ∈ Finset.range ((∑ j : S, 2 * (j : ℕ) * α j) + 1),
            NlsGge.Hierarchy.Positive.density (n + ℓ) (u t) x)) := rfl

end HI09

section HI10
open CP7HI10Probe

/-- **thm:HI-10** (exact approved literal type), unconditional -/
theorem timeBox_energy_controls_all_times :
    ∀ (aH cminus cplus : ℝ), 2 < aH → 0 < cminus → cminus ≤ cplus →
    ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (Fin (n + 1) → ℝ) → ℝ → ℂ,
        IsJointSolution (fun j : Fin (n + 1) => j.val) u →
        (∀ L : ℝ, 1 ≤ L →
          boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
            ENNReal.ofReal (C * (1 + jetSup A u (fun _ => -T - 1) (fun _ => T + 1) L) ^ M) *
              boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L) ∧
        (MixedSubpolynomial u →
          (∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L ≤
              ENNReal.ofReal (D * L ^ (1 + δ))) →
          ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
              ENNReal.ofReal (D * L ^ (1 + ε))) := by
  rw [← hi10_statement_eq_approved_type]
  exact hi10_of_mixedTemporalEstimate HI09Series.mixedTemporalEstimate_holds

end HI10

end NlsGge.InfiniteVolume.Hierarchy
