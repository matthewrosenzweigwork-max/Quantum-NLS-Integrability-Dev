import NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness
import NlsGge.InfiniteVolume.Hierarchy.UniquenessHI01

/-!
# `thm:HI-08` — `eq_of_same_zero_finite_times` (hard-chain, round 72)


`CP7HI08Probe` definitions in FiniteTimeUniqueness.lean), derived from the approved conditional
`eq_of_same_zero_finite_times_of_HI01` and `HI01Statement`, which holds by `hi01Statement_holds`
(HI-14 `hi14Statement_holds` + the compiled HI-15 theorems).  Certifiable together with HI-01.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

/-- `HI01Statement` holds (HI-14 proved; HI-15 statements discharged by the compiled HI-15 theorems) -/
theorem hi01Statement_holds : UniquenessSkeleton.HI01Statement :=
  UniquenessSkeleton.hi01_of_HI14_HI15 UniquenessGeneric.hi14Statement_holds
    UniquenessGeneric.hi15_interpolation_statement UniquenessGeneric.hi15_half_radius_statement

open CP7HI08Probe in
/-- **`thm:HI-08`** -/
theorem eq_of_same_zero_finite_times :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ),
      0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ aH : ℝ, 2 < aH →
    ∀ (J : Finset ℕ) (u v : (J → ℝ) → ℝ → ℂ),
      IsJointSolution (fun j : J => j.val) u →
      IsJointSolution (fun j : J => j.val) v →
      MixedSubpolynomial u → MixedSubpolynomial v →
      (∃ rH : ℝ, 0 < rH ∧
        ∀ a b : J → ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε →
          ∃ Cu Cv : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxEnergy c aH rH u a b L ≤ ENNReal.ofReal (Cu * L ^ (1 + ε)) ∧
            boxEnergy c aH rH v a b L ≤ ENNReal.ofReal (Cv * L ^ (1 + ε))) →
      (∀ x : ℝ, u 0 x = v 0 x) →
      ∀ (t : J → ℝ) (x : ℝ), u t x = v t x :=
  eq_of_same_zero_finite_times_of_HI01 hi01Statement_holds

end NlsGge.InfiniteVolume.Hierarchy
