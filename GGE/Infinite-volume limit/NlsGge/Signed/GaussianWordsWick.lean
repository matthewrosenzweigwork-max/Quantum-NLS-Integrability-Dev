import NlsGge.Hierarchy.ComplexGaussianWick38

/-!
# Checked reuse of the finite proper-complex Wick formula

The precision of coordinate `i` is `a i`: each contraction is divided by
`a i`, with real component variance `1 / (2 * a i)`. Same-type moments vanish.
This module makes no claim about the Gaussian word-sector expansion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace NlsGge.Signed.Periodic

open NlsGge.HierarchyRiccati.Core

/-- Integrability is supplied before the finite moment identity is used. -/
theorem integrable_finite_proper_complex_product {K p q : ℕ} (a : Fin K → ℝ)
    (c : Fin p → Fin K → ℂ) (e : Fin q → Fin K → ℂ) :
    Integrable (fun g : Fin K → ℂ =>
      (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, e j n * g n)) (cgPi a) := by
  exact integrable_cgPi_poly a c e

/-- Only unbarred-to-barred bijections occur in the balanced finite moment. -/
theorem finite_proper_complex_wick {K r : ℕ} (a : Fin K → ℝ)
    (ha : ∀ n, 0 < a n) (c e : Fin r → Fin K → ℂ) :
    (∫ g : Fin K → ℂ,
      (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, e j n * g n) ∂cgPi a) =
      ∑ σ : Equiv.Perm (Fin r), ∏ i, ∑ n,
        c i n * star (e (σ i) n) / (a n : ℂ) := by
  exact integral_cgPi_wick_eq a ha c e

/-- Unequal numbers of unbarred and barred factors have zero expectation. -/
theorem finite_proper_complex_wick_unbalanced {K p q : ℕ} (hpq : p ≠ q)
    (a : Fin K → ℝ) (ha : ∀ n, 0 < a n)
    (c : Fin p → Fin K → ℂ) (e : Fin q → Fin K → ℂ) :
    (∫ g : Fin K → ℂ,
      (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, e j n * g n) ∂cgPi a) = 0 := by
  exact integral_cgPi_wick_ne hpq a ha c e

end NlsGge.Signed.Periodic
