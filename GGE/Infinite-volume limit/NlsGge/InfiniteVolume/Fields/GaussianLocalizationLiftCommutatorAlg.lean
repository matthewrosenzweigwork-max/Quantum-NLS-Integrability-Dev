import Mathlib

/-!
# ST-07 bridge (b), algebraic core (signed worker)

Abstract Fourier-row form of `χ_i m = Q⁻¹[Q,χ_i](χ_{i+1} m)`.  With
`a k n = T⁻¹ · FT χ_i (ξ_k - ξ_n)` (the multiplier matrix), `c1 = Fourier coefficients of
χ_{i+1} m`, `c0 = Fourier coefficients of χ_i m = χ_i (χ_{i+1} m)`:
* the multiplication identity says row `k` of `a` applied to `c1` is `c0 k`;
* the tested locality identity (`χ_i Q(χ_{i+1} m) = 0` tested against Fourier modes) says the row
  of `S_n a k n` applied to `c1` is `0`;
* conclusion: row `k` of the commutator matrix `((S_k - S_n)/S_k) a k n` applied to `c1` is `c0 k`.
-/

set_option autoImplicit false

noncomputable section

namespace NlsGge.Probability.Lift

theorem commutator_row_hasSum {S : ℤ → ℝ} (hS : ∀ k, S k ≠ 0) (a : ℤ → ℤ → ℂ)
    (c0 c1 : ℤ → ℂ)
    (hmul : ∀ k, HasSum (fun n => a k n * c1 n) (c0 k))
    (htest : ∀ k, HasSum (fun n => (S n : ℂ) * a k n * c1 n) 0) (k : ℤ) :
    HasSum (fun n => (((S k - S n) / S k : ℝ) : ℂ) * a k n * c1 n) (c0 k) := by
  have hk : (S k : ℂ) ≠ 0 := by exact_mod_cast hS k
  have h := (hmul k).sub ((htest k).mul_left ((S k : ℂ)⁻¹))
  rw [mul_zero, sub_zero] at h
  have hfun : (fun n => (((S k - S n) / S k : ℝ) : ℂ) * a k n * c1 n) =
      fun n => a k n * c1 n - (S k : ℂ)⁻¹ * ((S n : ℂ) * a k n * c1 n) := by
    funext n
    push_cast
    field_simp
  rw [hfun]
  exact h

end NlsGge.Probability.Lift
