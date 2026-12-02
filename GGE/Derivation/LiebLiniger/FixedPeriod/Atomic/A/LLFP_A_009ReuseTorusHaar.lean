import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
Exact two-particle Haar normalization on the physical additive circle of
period L, with **unnormalized** Haar mass L.  This is the actual
relative-coordinate change of variables in the physical two-torus,
not a probabilistic torus or a finite-dimensional surrogate.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory

variable (L : ℝ) [Fact (0 < L)]

/-- Integrate a relative-coordinate function over both particle positions
on the physical torus. The first integration is exact Haar translation
invariance; the center-of-mass integral contributes the physical factor L. -/
theorem physicalTorus_integral_relative (f : AddCircle L → ℂ) :
    (∫ x : AddCircle L, ∫ y : AddCircle L, f (y - x)) =
      (L : ℂ) * (∫ r : AddCircle L, f r) := by
  have h (x : AddCircle L) :
      (∫ y : AddCircle L, f (y - x)) = ∫ r : AddCircle L, f r := by
    exact integral_sub_right_eq_self f x
  simp_rw [h]
  rw [integral_const]
  have hL : 0 ≤ L := (Fact.out : 0 < L).le
  simp [AddCircle.measure_univ, Measure.real, hL]

/-- Exact Fubini version: the physically unnormalized product Haar measure
has no hidden probability normalization. -/
theorem physicalTorus_integral_relative_prod (f : AddCircle L → ℂ)
    (hf : Integrable (fun z : AddCircle L × AddCircle L => f (z.2 - z.1))
      (volume.prod volume)) :
    (∫ z : AddCircle L × AddCircle L, f (z.2 - z.1) ∂volume.prod volume) =
      (L : ℂ) * (∫ r : AddCircle L, f r) := by
  rw [integral_prod _ hf]
  exact physicalTorus_integral_relative L f

end LLFP.A009Reuse
