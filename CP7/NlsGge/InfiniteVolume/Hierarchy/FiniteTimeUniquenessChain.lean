import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Basic

/-!
# Finite coordinate propagation

Generic combinatorial support for the coordinate-line argument of

propagation along each coordinate; it makes no hierarchy uniqueness claim.
It is independent of the pending HI-08 statement and definition review.
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness

/-- Equality propagating along each coordinate reaches every finite time vector,
including when the coordinate type is empty. -/
theorem eq_of_coordinate_propagation {ι β γ : Type*} [Fintype ι] [DecidableEq ι]
    (u v : (ι → β) → γ) (base : ι → β) (hbase : u base = v base)
    (hline : ∀ (t : ι → β) (j : ι), u t = v t →
      ∀ s : β, u (Function.update t j s) = v (Function.update t j s)) :
    ∀ t : ι → β, u t = v t := by
  intro target
  have hfinite : ∀ S : Finset ι,
      u (fun j => if j ∈ S then target j else base j) =
        v (fun j => if j ∈ S then target j else base j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hbase
    | @insert j S hj ih =>
      have he : Function.update (fun i => if i ∈ S then target i else base i) j (target j) =
          (fun i => if i ∈ insert j S then target i else base i) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp
        · simp [hi]
      rw [← he]
      exact hline _ j ih (target j)
  simpa using hfinite Finset.univ

end NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness
