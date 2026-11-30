import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonD
import NlsGge.InfiniteVolume.Hierarchy.LocalizationHI14Bridge

/-!
# `thm:HI-01` — `eq_of_same_field_comparisonClass` (hard-chain, round 69)


`CP7HI01Probe.IsHierarchySolution`, `SubpolynomialGrowth`, `ComparisonEnergy` restated verbatim.

* `eq_of_same_field_comparisonClass_of_HI15`: conditional ONLY on the two exact approved HI-15 statements
  (`HI15InterpolationStatement`, `HI15HalfRadiusStatement`); HI-14 enters through the proved
  `hi14Statement_holds` (`localized_hamiltonian_comparison`).
* `eq_of_same_field_comparisonClass`: the approved theorem, discharging the two Props by the compiled HI-15 theorems
  `factorial_interpolation_fixed_sobolev_baseline` / `factorialNorm_derivative_half_radius` (Interpolation.lean;
  HI-15 proof review/certification pending).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI01Probe

-- r44: `generatorABC` / `hiGenerator` (DEF-HI-GENERATOR) now live in `NlsGge.InfiniteVolume.Hierarchy` (Generators.lean).

/-- a smooth global path solving the `j`-th equation `∂_t u = P_j(u)` pointwise -/
def IsHierarchySolution (j : ℕ) (u : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) ∧
    ∀ t x : ℝ, HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t

/-- the `m`-th spatial derivative has subpolynomial growth on compact time intervals -/
def SubpolynomialGrowth (u : ℝ → ℝ → ℂ) (m : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t x : ℝ, |t| ≤ T →
    ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)

/-- the integrated comparison energy condition for a pair of single-generator paths -/
def ComparisonEnergy (c : ℕ → ℝ≥0) (aH : ℝ) (u v : ℝ → ℝ → ℂ) : Prop :=
  ∃ rH : ℝ, 0 < rH ∧ ∃ q : ℝ, q < 2 ∧ ∀ a b : ℝ, a ≤ b → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)),
        (positiveEnergy c aH rH (u t) x + positiveEnergy c aH rH (v t) x)
      ≤ ENNReal.ofReal (C * (L : ℝ) ^ q)

end NlsGge.InfiniteVolume.Hierarchy.CP7HI01Probe

namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI01Probe

/-- `thm:HI-01`, conditional only on the two approved HI-15 statements -/
theorem eq_of_same_field_comparisonClass_of_HI15 (h15i : UniquenessGeneric.HI15InterpolationStatement)
    (h15h : UniquenessGeneric.HI15HalfRadiusStatement) :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (aH : ℝ), 2 < aH →
    ∀ (j : ℕ) (u v : ℝ → ℝ → ℂ), IsHierarchySolution j u → IsHierarchySolution j v →
      -- growth: all fixed spatial derivatives, or (j ≥ 1) only through order 5j − 3
      ((∀ m : ℕ, SubpolynomialGrowth u m ∧ SubpolynomialGrowth v m) ∨
        (1 ≤ j ∧ ∀ m : ℕ, m ≤ 5 * j - 3 → SubpolynomialGrowth u m ∧ SubpolynomialGrowth v m)) →
      ComparisonEnergy c aH u v →
      ∀ t₀ : ℝ, u t₀ = v t₀ → ∀ t x : ℝ, u t x = v t x :=
  UniquenessSkeleton.hi01_of_HI14_HI15 UniquenessGeneric.hi14Statement_holds h15i h15h

/-- **`thm:HI-01`** -/
theorem eq_of_same_field_comparisonClass :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (aH : ℝ), 2 < aH →
    ∀ (j : ℕ) (u v : ℝ → ℝ → ℂ), IsHierarchySolution j u → IsHierarchySolution j v →
      -- growth: all fixed spatial derivatives, or (j ≥ 1) only through order 5j − 3
      ((∀ m : ℕ, SubpolynomialGrowth u m ∧ SubpolynomialGrowth v m) ∨
        (1 ≤ j ∧ ∀ m : ℕ, m ≤ 5 * j - 3 → SubpolynomialGrowth u m ∧ SubpolynomialGrowth v m)) →
      ComparisonEnergy c aH u v →
      ∀ t₀ : ℝ, u t₀ = v t₀ → ∀ t x : ℝ, u t x = v t x :=
  eq_of_same_field_comparisonClass_of_HI15 UniquenessGeneric.hi15_interpolation_statement
    UniquenessGeneric.hi15_half_radius_statement

end NlsGge.InfiniteVolume.Hierarchy
