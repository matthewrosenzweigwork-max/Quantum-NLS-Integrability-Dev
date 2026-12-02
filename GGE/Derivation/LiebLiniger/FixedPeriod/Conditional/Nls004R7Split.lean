import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import LiebLiniger.FixedPeriod.Conditional.Nls004G07Repaired

/-!
# NLS-004 R7: energy-split series identity for G07 (SUPPORT-ONLY)

Pure series identity behind the finite-energy split `E_V = E_Vstar + eta * E_B` of `nls004-gap/TASKS.md`, G07.
For fixed `b lo up`, `hb : 0 < b`, `hlo : 0 < lo`, `hlu : lo ≤ up`, `d : BoundedCoefficients lo up`, and any real
sequence `Q` with the two displayed summabilities:

* `energy_split_termwise` (R7a): `dstar_j * b^(2j) * Q_j / (j!)^4 + eta * (alpha_(j+1) * Q_j) = alpha_j * Q_j`.
  The normalization of `dstar` in `Nls004G07Repaired` is exactly the one in TASKS.md:
  `dstar_j = d_j - eta*b^2*d_(j+1)/(j+1)^4`. Since `alpha_(j+1) = d_(j+1) * b^2 * b^(2j) / ((j+1)^4 * (j!)^4)`
  (using `(j+1)! = (j+1) * j!`), one gets `dstar_j * b^(2j) / (j!)^4 = alpha_j - eta * alpha_(j+1)`.
* `energy_split_series` (R7b): the first series is summable (as a difference of the two given summable series),
  and `∑' dstar_j * b^(2j) * Q_j / (j!)^4 + eta * ∑' alpha_(j+1) * Q_j = ∑' alpha_j * Q_j`.

No charge appears and no finiteness is asserted beyond the two displayed hypotheses. `eta` is the frozen
`Nls004.eta b lo up`, `dstar`, `alpha` are the frozen/G07 definitions. The hypotheses `hb hlo hlu` are kept in the
frozen shape; `d.property` already supplies `0 < lo` and `lo ≤ up`.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot

/-- R7a, termwise: `dstar_j * b^(2j) * Q_j / (j!)^4 + eta * (alpha_(j+1) * Q_j) = alpha_j * Q_j`. -/
theorem energy_split_termwise {lo up : ℝ} {b : ℝ} (hb : 0 < b) (_hlo : 0 < lo) (_hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (Q : ℕ → ℝ) (j : ℕ) :
    dstar b d j * b ^ (2 * j) * Q j / ((Nat.factorial j : ℝ)) ^ 4 +
      eta b lo up * (alpha b d.val (j + 1) * Q j) = alpha b d.val j * Q j := by
  have hF : ((Nat.factorial (j + 1) : ℕ) : ℝ) = ((j : ℝ) + 1) * ((Nat.factorial j : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hK : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hJ : (j : ℝ) + 1 ≠ 0 := by positivity
  have hF0 : ((Nat.factorial j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hb2 : b ^ (2 * (j + 1)) = b ^ 2 * b ^ (2 * j) := by ring
  unfold dstar alpha
  rw [hK, hF, hb2, mul_pow]
  field_simp
  ring

/-- R7b, series: the first series is summable and the energy split identity holds for the series. -/
theorem energy_split_series {lo up : ℝ} {b : ℝ} (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (Q : ℕ → ℝ)
    (hQ0 : Summable (fun j : ℕ => alpha b d.val j * Q j))
    (hQ1 : Summable (fun j : ℕ => alpha b d.val (j + 1) * Q j)) :
    Summable (fun j : ℕ => dstar b d j * b ^ (2 * j) * Q j / ((Nat.factorial j : ℝ)) ^ 4) ∧
      (∑' j : ℕ, dstar b d j * b ^ (2 * j) * Q j / ((Nat.factorial j : ℝ)) ^ 4) +
        eta b lo up * (∑' j : ℕ, alpha b d.val (j + 1) * Q j) =
          ∑' j : ℕ, alpha b d.val j * Q j := by
  have hterm : (fun j : ℕ => dstar b d j * b ^ (2 * j) * Q j / ((Nat.factorial j : ℝ)) ^ 4) =
      fun j : ℕ => alpha b d.val j * Q j - eta b lo up * (alpha b d.val (j + 1) * Q j) :=
    funext fun j => eq_sub_of_add_eq (energy_split_termwise hb hlo hlu d Q j)
  have hS : Summable (fun j : ℕ => dstar b d j * b ^ (2 * j) * Q j / ((Nat.factorial j : ℝ)) ^ 4) := by
    rw [hterm]
    exact hQ0.sub (hQ1.mul_left _)
  refine ⟨hS, ?_⟩
  have hT : (∑' j : ℕ, dstar b d j * b ^ (2 * j) * Q j / ((Nat.factorial j : ℝ)) ^ 4) =
      (∑' j : ℕ, alpha b d.val j * Q j) - eta b lo up * ∑' j : ℕ, alpha b d.val (j + 1) * Q j := by
    rw [hterm, hQ0.tsum_sub (hQ1.mul_left _), tsum_mul_left]
  rw [hT]
  ring

end LiebLiniger.FixedPeriod.Conditional.Nls004
