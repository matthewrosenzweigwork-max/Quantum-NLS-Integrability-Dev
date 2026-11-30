import Mathlib

/-!
# DEF-ENERGY-WINDOWS: strong-index windows (`energy:windows`)

Registry: `spec/DEFINITION_REGISTRY.md` (DEF-ENERGY-WINDOWS, lines 308-322, planned object line 937).


`StrongWindows c D δ₀ δ ε j₀`: for every `j ≥ j₀` there are finite index sets `Sm`, `Sp` of integers
with `c k ≥ δ`, lying in `[j - D√j, j - δ₀√j]` and `[j + δ₀√j, j + D√j]` respectively, each of cardinality
at least `ε√j`.  The window condition is exactly the hypothesis block of the admitted MO-08 declaration
`positive_spatial_weight_comparison` (WeightComparison.lean:391); the positivity of the parameters is
`StrongWindowParams` (MO-08 takes the same positivity as separate hypotheses).

The spatial weight `χ_y` and the sparse energy `E_c(u;y)` are the admitted `chiWeight` and `sparseEnergy`
(`PositiveEnergy/Comparison/Spatial.lean`); they are not redefined here.  Boundedness of `c` is not part of
this predicate (it is the standing hypothesis `sup_j c_j ≤ B_c` of MO-07).
-/
set_option autoImplicit false

open scoped NNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- DEF-ENERGY-WINDOWS (window condition, `energy:windows`). -/
def StrongWindows (c : ℕ → ℝ≥0) (D δ₀ δ ε : ℝ) (j₀ : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → ∃ Sm Sp : Finset ℕ,
    (∀ k ∈ Sm, δ ≤ (c k : ℝ) ∧ (j : ℝ) - D * Real.sqrt j ≤ k ∧
      (k : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j) ∧
    ε * Real.sqrt j ≤ (Sm.card : ℝ) ∧
    (∀ k ∈ Sp, δ ≤ (c k : ℝ) ∧ (j : ℝ) + δ₀ * Real.sqrt j ≤ k ∧
      (k : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) ∧
    ε * Real.sqrt j ≤ (Sp.card : ℝ)

/-- Positivity of the window parameters (registry: "Positive D, δ₀, δ, ε"). -/
def StrongWindowParams (D δ₀ δ ε : ℝ) : Prop :=
  0 < D ∧ 0 < δ₀ ∧ 0 < δ ∧ 0 < ε

/-- Bridge: the window predicate is literally the hypothesis block of the admitted MO-08 declaration. -/
theorem strongWindows_iff_mo08 (c : ℕ → ℝ≥0) (D δ₀ δ ε : ℝ) (j₀ : ℕ) :
    StrongWindows c D δ₀ δ ε j₀ ↔
      (∀ j : ℕ, j₀ ≤ j → ∃ Sm Sp : Finset ℕ,
        (∀ k ∈ Sm, δ ≤ (c k : ℝ) ∧ (j : ℝ) - D * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sm.card : ℝ) ∧
        (∀ k ∈ Sp, δ ≤ (c k : ℝ) ∧ (j : ℝ) + δ₀ * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sp.card : ℝ)) :=
  Iff.rfl

end NlsGge.InfiniteVolume.PositiveEnergy
