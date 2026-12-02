import LiebLiniger.FixedPeriod.Interfaces.Classical

/-! Exact scalar NLS-to-LLFP period bridge.

Frozen LLFP source, sp:eq:classicaltrace and following paragraph: under
q(y)=L*u(L*y), the charge of index 2*j scales by L^(2*j+1).
Thus an exponent-preserving unit-period coefficient is c_j/L^(2*j+1).
This file reuses the NLS entire-series theorem and proves its sum for the
geometrically scaled coefficients. It does NOT assert that these coefficients
have uniform positive lower/upper bounds, nor does it assert the still-open
Gibbs/Fourier identification for that larger class.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Classical

open NlsGge NlsGge.Weights

/-- Numerators in the unit-period exponent after physical spatial rescaling. -/
def periodScaledCoefficients (L : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  c j / L ^ (2 * j + 1)

/-- Exact normalization of each term of the unchanged complete hierarchy. -/
theorem periodScaledWeightTerm (L : ℝ) (hL : L ≠ 0)
    (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    weightTerm (periodScaledCoefficients L c) r j =
      weightTerm c (r / L) j / L := by
  have hf : (Nat.factorial j : ℝ) ≠ 0 := by positivity
  simp only [weightTerm, coefficient, periodScaledCoefficients, div_pow,
    pow_add, pow_one]
  field_simp

/-- Summability is inherited from the original NLS weight at the dilated
argument, without pretending the transformed coefficients satisfy its old bounds. -/
theorem periodScaledWeight_hasSum (L : ℝ) (hL : L ≠ 0)
    {c : ℕ → ℝ} (b : CoefficientBounds c) (r : ℝ) :
    HasSum (weightTerm (periodScaledCoefficients L c) r)
      (weight c (r / L) / L) := by
  have hs := (weightTerm_summable b.lower b.upper c b.lower_pos
    b.lower_le b.le_upper (r / L)).hasSum.div_const L
  rw [show weightTerm (periodScaledCoefficients L c) r =
      (fun j => weightTerm c (r / L) j / L) from
    funext (periodScaledWeightTerm L hL c r)]
  simpa only [weight] using hs

/-- The complete, convergent transformed weight is L⁻¹ W(r/L). -/
theorem periodScaledWeight_eq (L : ℝ) (hL : L ≠ 0)
    {c : ℕ → ℝ} (b : CoefficientBounds c) (r : ℝ) :
    weight (periodScaledCoefficients L c) r = weight c (r / L) / L :=
  (periodScaledWeight_hasSum L hL b r).tsum_eq

/-- The finite-charge normalization agrees term by term with the same
physical charge; the scaling hypothesis is an explicit scalar equality. -/
theorem periodScaledChargeTerm (L : ℝ) (hL : L ≠ 0)
    (c : ℕ → ℝ) (j : ℕ) (Qphysical Qunit : ℝ)
    (hQ : Qunit = L ^ (2 * j + 1) * Qphysical) :
    coefficient (periodScaledCoefficients L c) j * Qunit =
      coefficient c j * Qphysical := by
  have hf : (Nat.factorial j : ℝ) ≠ 0 := by positivity
  rw [hQ]
  simp only [coefficient, periodScaledCoefficients]
  field_simp

end LiebLiniger.FixedPeriod.Classical
