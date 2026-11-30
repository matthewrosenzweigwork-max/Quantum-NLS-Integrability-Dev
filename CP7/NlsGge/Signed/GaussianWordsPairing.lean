import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Elementary estimates for distinctly labelled proper-complex pairs

These lemmas are independent of the draft Gaussian word-sector definitions.
An equivalence pairs two finite sets of endpoints. Equal numerical values of two
labels never identify the labels. A pair selected at both endpoints cancels.
-/

set_option autoImplicit false

namespace NlsGge.Signed.Periodic

/-- A partial signed sum of paired frequencies is bounded by one absolute
frequency per pair, including when distinct labels have equal frequencies. -/
theorem paired_frequency_sum_abs_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (ξ : ι → ℝ)
    (A : Finset ι) (B : Finset κ) :
    |(∑ i ∈ A, ξ i) - ∑ j ∈ B, ξ (e.symm j)| ≤ ∑ i, |ξ i| := by
  classical
  have hA : (∑ i ∈ A, ξ i) = ∑ i, if i ∈ A then ξ i else 0 := by simp
  have hB : (∑ j ∈ B, ξ (e.symm j)) =
      ∑ i, if e i ∈ B then ξ i else 0 := by
    calc
      _ = ∑ j, if j ∈ B then ξ (e.symm j) else 0 := by simp
      _ = _ := by
        rw [← Equiv.sum_comp e (fun j => if j ∈ B then ξ (e.symm j) else 0)]
        simp only [Equiv.symm_apply_apply]
  rw [hA, hB, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

/-- Counting distinctly labelled proper-complex matchings. -/
theorem proper_pairing_card (r : ℕ) :
    Fintype.card (Equiv.Perm (Fin r)) = r.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Every family of binary up/down paths of length `2k` has cardinality at most
`4^k`. In particular the estimate applies to paths constrained to return and
stay nonnegative; no Catalan-number identity is needed for this upper bound. -/
theorem binary_path_family_card_le (k : ℕ) (P : (Fin (2 * k) → Bool) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card ≤ 4 ^ k := by
  calc
    _ ≤ (Finset.univ : Finset (Fin (2 * k) → Bool)).card := Finset.card_filter_le _ _
    _ = 4 ^ k := by simp [pow_mul, pow_succ]

/-- The path count, placement constant, and covariance constant combine into
the source's exact base `32 * C₀`, without a change of radius or degree. -/
theorem gaussian_word_constants (C₀ M : ℝ) (n k : ℕ) :
    (4 : ℝ) ^ k * ((k + 1).factorial : ℝ) *
        ((8 : ℝ) ^ k * (n.choose k : ℝ) * C₀ ^ k * M) =
      (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) * M := by
  rw [mul_pow]
  have hpow : (4 : ℝ) ^ k * (8 : ℝ) ^ k = (32 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((4 : ℝ) ^ k * (8 : ℝ) ^ k) * C₀ ^ k *
        ((k + 1).factorial : ℝ) * (n.choose k : ℝ) * M := by ring
    _ = _ := by rw [hpow]

end NlsGge.Signed.Periodic
