import NlsGge.Signed.GaussianWordsJacobi

/-!
# Finite Jacobi integrals and amplitude degrees

Generic smooth-field helpers for FP-17. This file proves the literal finite word
sum for the integrated charge before taking Gaussian expectations. No moment
bound or Gaussian-sector coefficient identification is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace NlsGge.Signed.Periodic
namespace GaussianWordExpansion

open NlsGge.Hierarchy.Positive

/-- The count of multiplication letters; diagonal derivatives have degree zero. -/
def offDiagonalCount : (m : ℕ) → (Fin m → Fin 3) → ℕ
  | 0, _ => 0
  | m + 1, w => (if w 0 = 0 then 0 else 1) + offDiagonalCount m (fun i => w i.succ)

theorem offDiagonalCount_le (m : ℕ) (w : Fin m → Fin 3) : offDiagonalCount m w ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [offDiagonalCount]
      have h := ih (fun i => w i.succ)
      split_ifs <;> omega

/-- The real amplitude is conjugated trivially at down steps. Constant-factor
derivative distribution is the unconditional field identity from Mathlib. -/
theorem letter_scaled (u : ℝ → ℂ) (a : Fin 3) (h : GradedField) (ε : ℝ) (c : ℂ) :
    letter (fun x => (ε : ℂ) * u x) a (fun k x => c * h k x) =
      fun k x => ((if a = 0 then 1 else (ε : ℂ)) * c) * letter u a h k x := by
  fin_cases a
  · change (fun (k : ℕ) x => Complex.I / ((k : ℂ) + 1) * deriv (fun x => c * h k x) x) =
      fun (k : ℕ) x => (1 * c) * (Complex.I / ((k : ℂ) + 1) * deriv (h k) x)
    funext k x
    rw [deriv_const_mul_field]
    ring
  · change (fun (k : ℕ) x => ((ε : ℂ) * u x) * lowerGrade (fun k x => c * h k x) k x) =
      fun k x => ((ε : ℂ) * c) * (u x * lowerGrade h k x)
    funext k x
    cases k <;> simp [lowerGrade, mul_assoc, mul_comm c]
  · change (fun (k : ℕ) x => conj ((ε : ℂ) * u x) * (c * h (k + 1) x)) =
      fun k x => ((ε : ℂ) * c) * (conj (u x) * h (k + 1) x)
    funext k x
    simp only [map_mul, Complex.conj_ofReal]
    ring

/-- A word has exactly its counted number of multiplication powers of `ε`.
The independent scalar `c` tracks the seed amplitude. -/
theorem action_scaled (u : ℝ → ℂ) (m : ℕ) (w : Fin m → Fin 3)
    (h : GradedField) (ε : ℝ) (c : ℂ) :
    action (fun x => (ε : ℂ) * u x) m w (fun k x => c * h k x) =
      fun k x => ((ε : ℂ) ^ offDiagonalCount m w * c) * action u m w h k x := by
  induction m with
  | zero => simp only [action, offDiagonalCount, pow_zero, one_mul]
  | succ m ih =>
      simp only [action, offDiagonalCount]
      rw [ih, letter_scaled]
      funext k x
      split_ifs <;> simp [pow_add, mul_assoc]

/-- Each term is integrable on a compact period interval before summation. -/
theorem intervalIntegrable_charge_word {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (n : ℕ) (w : Fin (2 * n) → Fin 3) (L : ℝ) :
    IntervalIntegrable (fun x => conj (u x) *
      action u (2 * n) w (zeroBasedSeed u) 0 x) volume 0 L := by
  have hseed : ∀ k, ContDiff ℝ ∞ (zeroBasedSeed u k) := contDiff_seedIterate hu 0
  exact ((contDiff_conj_comp hu).continuous.mul
    (contDiff_action hu hseed (2 * n) w 0).continuous).intervalIntegrable 0 L

/-- The actual physical charge expanded into individual integrated Jacobi words.
No integral of a potentially nonintegrable summand is used in this identity. -/
theorem periodCharge_eq_sum_word_integrals {u : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hu : ContDiff ℝ ∞ u) (hp : Function.Periodic u L) (n : ℕ) :
    (periodCharge n L u : ℂ) =
      ∑ w : Fin (2 * n) → Fin 3, ∫ x in (0 : ℝ)..L,
        conj (u x) * action u (2 * n) w (zeroBasedSeed u) 0 x := by
  rw [periodCharge_eq_grade_zero hL hu hp n]
  simp_rw [charge_integrand_eq_sum hu n]
  exact intervalIntegral.integral_finsetSum (fun w _ => intervalIntegrable_charge_word hu n w L)

end GaussianWordExpansion
end NlsGge.Signed.Periodic
