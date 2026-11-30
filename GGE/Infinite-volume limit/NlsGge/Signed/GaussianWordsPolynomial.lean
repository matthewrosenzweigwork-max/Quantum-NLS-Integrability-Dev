import NlsGge.Signed.GaussianWordsSectors

/-!
# Exact finite amplitude polynomial of the physical charge

The coefficient formula selects words by the number of off-diagonal letters.
It precedes Gaussian integration, return-path enumeration and Wick contraction.
No draft sector or contribution definition is imported.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace NlsGge.Signed.Periodic
namespace GaussianWordExpansion

open NlsGge.Hierarchy.Positive

theorem seed_scaled (u : ℝ → ℂ) (ε : ℝ) :
    zeroBasedSeed (fun x => (ε : ℂ) * u x) =
      fun k x => (ε : ℂ) * zeroBasedSeed u k x := by
  funext k x
  by_cases hk : k = 0 <;> simp [zeroBasedSeed, hk]

/-- Seed and outer conjugate contribute two powers in addition to the
multiplication letters. This includes the zero amplitude. -/
theorem paired_action_scaled (u : ℝ → ℂ) (m : ℕ) (w : Fin m → Fin 3) (ε x : ℝ) :
    conj ((ε : ℂ) * u x) *
        action (fun x => (ε : ℂ) * u x) m w (zeroBasedSeed (fun x => (ε : ℂ) * u x)) 0 x =
      (ε : ℂ) ^ (offDiagonalCount m w + 2) *
        (conj (u x) * action u m w (zeroBasedSeed u) 0 x) := by
  rw [seed_scaled, action_scaled]
  simp only [map_mul, Complex.conj_ofReal, pow_add, pow_two]
  ring

/-- Finite amplitude expansion of the actual unmodified charge. -/
theorem periodCharge_scaled_eq_word_sum {u : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hu : ContDiff ℝ ∞ u) (hp : Function.Periodic u L) (n : ℕ) (ε : ℝ) :
    (periodCharge n L (fun x => (ε : ℂ) * u x) : ℂ) =
      ∑ w : Fin (2 * n) → Fin 3, (ε : ℂ) ^ (offDiagonalCount (2 * n) w + 2) *
        ∫ x in (0 : ℝ)..L, conj (u x) * action u (2 * n) w (zeroBasedSeed u) 0 x := by
  have hsmooth : ContDiff ℝ ∞ (fun x => (ε : ℂ) * u x) := contDiff_const.mul hu
  have hperiod : Function.Periodic (fun x => (ε : ℂ) * u x) L := by
    intro x
    exact congrArg (fun z : ℂ => (ε : ℂ) * z) (hp x)
  rw [periodCharge_eq_sum_word_integrals hL hsmooth hperiod n]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp_rw [paired_action_scaled]
  exact intervalIntegral.integral_const_mul _ _

/-- Literal finite sum of monomials, one per ordered Jacobi word. -/
def chargePolynomial (n : ℕ) (L : ℝ) (u : ℝ → ℂ) : Polynomial ℂ :=
  ∑ w : Fin (2 * n) → Fin 3,
    Polynomial.monomial (offDiagonalCount (2 * n) w + 2)
      (∫ x in (0 : ℝ)..L, conj (u x) * action u (2 * n) w (zeroBasedSeed u) 0 x)

/-- The polynomial evaluates to the physical charge for every real amplitude. -/
theorem chargePolynomial_eval {u : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hu : ContDiff ℝ ∞ u) (hp : Function.Periodic u L) (n : ℕ) (ε : ℝ) :
    (chargePolynomial n L u).eval (ε : ℂ) =
      (periodCharge n L (fun x => (ε : ℂ) * u x) : ℂ) := by
  rw [periodCharge_scaled_eq_word_sum hL hu hp n ε]
  simp only [chargePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Degree `2k+2` selects exactly `2k` multiplication letters. There is no
assumed coefficient-to-word identity in this statement. -/
theorem chargePolynomial_coeff (n k : ℕ) (L : ℝ) (u : ℝ → ℂ) :
    (chargePolynomial n L u).coeff (2 * k + 2) =
      ∑ w : Fin (2 * n) → Fin 3,
        if offDiagonalCount (2 * n) w = 2 * k then
          ∫ x in (0 : ℝ)..L, conj (u x) * action u (2 * n) w (zeroBasedSeed u) 0 x
        else 0 := by
  simp only [chargePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Nat.add_right_cancel_iff]

end GaussianWordExpansion
end NlsGge.Signed.Periodic
