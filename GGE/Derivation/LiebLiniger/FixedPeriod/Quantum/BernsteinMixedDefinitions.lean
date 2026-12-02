import LiebLiniger.FixedPeriod.Quantum.BernsteinUnitCube
import Mathlib.Logic.Equiv.Prod

/-! Literal mixed-degree Bernstein indices needed after differentiating the
SAME degree-(n+1) tensor polynomial. These definitions are shared read-only
between three disjoint proof lanes. UNCOMPILED author candidate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators unitInterval
namespace LiebLiniger.FixedPeriod.Quantum

abbrev BernsteinOtherCoordinates (d : ℕ) (j : Fin d) := {i : Fin d // i ≠ j}

/-- Selected degree n, untouched degrees n+1. -/
abbrev BernsteinMixedIndex (d : ℕ) (j : Fin d) (n : ℕ) :=
  Fin (n + 1) × (BernsteinOtherCoordinates d j → Fin (n + 2))

def bernsteinMixedWeight (d : ℕ) (j : Fin d) (n : ℕ)
    (x : BernsteinCube d) (k : BernsteinMixedIndex d j n) : ℝ :=
  bernstein n k.1 (x j) *
    ∏ i : BernsteinOtherCoordinates d j, bernstein (n + 1) (k.2 i) (x i.1)

/-- Standard mixed grid for the value approximation: k_j/n at selected j. -/
def bernsteinMixedGrid (d : ℕ) (j : Fin d) (n : ℕ)
    (k : BernsteinMixedIndex d j n) : BernsteinCube d := fun i =>
  if h : i = j then bernstein.z k.1 else bernstein.z (k.2 ⟨i, h⟩)

/-- Actual lower adjacent sample in the derivative formula: k_j/(n+1). -/
def bernsteinMixedLowerGrid (d : ℕ) (j : Fin d) (n : ℕ)
    (k : BernsteinMixedIndex d j n) : BernsteinCube d := fun i =>
  if h : i = j then bernstein.z k.1.castSucc else bernstein.z (k.2 ⟨i, h⟩)

/-- Actual upper adjacent sample: (k_j+1)/(n+1). -/
def bernsteinMixedUpperGrid (d : ℕ) (j : Fin d) (n : ℕ)
    (k : BernsteinMixedIndex d j n) : BernsteinCube d := fun i =>
  if h : i = j then bernstein.z k.1.succ else bernstein.z (k.2 ⟨i, h⟩)

def bernsteinMixedValue (d : ℕ) (j : Fin d) (n : ℕ)
    (g : C(BernsteinCube d, ℝ)) (x : BernsteinCube d) : ℝ :=
  ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n x k * g (bernsteinMixedGrid d j n k)

def bernsteinMixedLowerValue (d : ℕ) (j : Fin d) (n : ℕ)
    (g : C(BernsteinCube d, ℝ)) (x : BernsteinCube d) : ℝ :=
  ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n x k *
    g (bernsteinMixedLowerGrid d j n k)

/-- Actual physical adjacent quotient; positivity of the normalization width
is proved by the consumer before using it analytically. -/
def bernsteinMixedDifferenceValue (d : ℕ) (j : Fin d) (n : ℕ) (a b : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : BernsteinCube d) : ℝ :=
  ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n x k *
    (((n + 1 : ℕ) : ℝ) / (b - a) *
      (f (fun i => a + (b - a) * (bernsteinMixedUpperGrid d j n k i : ℝ)) -
        f (fun i => a + (b - a) * (bernsteinMixedLowerGrid d j n k i : ℝ))))
end LiebLiniger.FixedPeriod.Quantum
