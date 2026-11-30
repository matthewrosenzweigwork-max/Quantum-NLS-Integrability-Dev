import Mathlib

/-!
# HI-01 helper (hard-chain, round 52): discrete Young inequality `‖c ∗ d‖₂ ≤ ‖c‖₁ ‖d‖₂`


inequality for finite sums of translates; truncation and monotone convergence extend it to these
nonnegative sequences").

Mathlib search (pinned d13f23b7): no discrete or ℓ¹–ℓ² Young convolution inequality was found
(`grep -i young` hits only Young diagrams/tableaux and `Analysis/MeanInequalities.lean`, which has
Young's inequality for products `a b ≤ a^p/p + b^q/q`, not for convolutions).  Proved here for nonnegative
real sequences on `ℕ` with the one-sided convolution `(c ∗ d)_k = Σ_{a ≤ k} c_a d_{k−a}`, via the weighted
Cauchy–Schwarz inequality `(Σ c_a d_a)² ≤ (Σ c_a)(Σ c_a d_a²)` (`Finset.sum_mul_sq_le_sq_mul_sq`),
the interchange `Finset.sum_Ico_Ico_comm`, truncation, and `summable_of_sum_range_le` /
`Real.tsum_le_of_sum_range_le` (the source's "truncation and monotone convergence").  In squared form:
`Σ_k (c ∗ d)_k² ≤ (Σ c)² Σ d²`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

/-- one-sided discrete convolution -/
def conv (c d : ℕ → ℝ) (k : ℕ) : ℝ := ∑ a ∈ Finset.range (k + 1), c a * d (k - a)

/-- weighted Cauchy–Schwarz -/
theorem sq_sum_mul_le {ι : Type*} (s : Finset ι) {c d : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i ∈ s, c i * d i) ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * d i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i)) (fun i => Real.sqrt (c i) * d i)
  have e1 : ∀ i, Real.sqrt (c i) * (Real.sqrt (c i) * d i) = c i * d i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hc i)]
  have e2 : ∀ i, Real.sqrt (c i) ^ 2 = c i := fun i => Real.sq_sqrt (hc i)
  have e3 : ∀ i, (Real.sqrt (c i) * d i) ^ 2 = c i * d i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  simp only [e1, e2, e3] at h
  exact h

theorem sum_range_sum_conv_le {c e : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (he : ∀ n, 0 ≤ e n) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ a ∈ Finset.range (k + 1), c a * e (k - a) ≤
      (∑ a ∈ Finset.range K, c a) * ∑ b ∈ Finset.range K, e b := by
  have hcomm := Finset.sum_Ico_Ico_comm 0 K (fun a k => c a * e (k - a))
  simp only [← Finset.range_eq_Ico] at hcomm
  rw [← hcomm, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hc a)
  have ha' := Finset.mem_range.mp ha
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ Finset.range (K - a), e (a + k - a) = ∑ k ∈ Finset.range (K - a), e k := by
        refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
    _ ≤ ∑ b ∈ Finset.range K, e b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.sub_le K a))
          (fun i _ _ => he i)

/-- **discrete Young inequality**, squared: `Σ_k (c ∗ d)_k² ≤ (Σ c)² Σ d²` -/
theorem young_conv_sq {c d : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n) (hd0 : ∀ n, 0 ≤ d n) (hc : Summable c)
    (hd : Summable fun n => d n ^ 2) :
    Summable (fun k => conv c d k ^ 2) ∧
      ∑' k, conv c d k ^ 2 ≤ (∑' n, c n) ^ 2 * ∑' n, d n ^ 2 := by
  have hpart : ∀ K, ∑ k ∈ Finset.range K, conv c d k ^ 2 ≤ (∑' n, c n) ^ 2 * ∑' n, d n ^ 2 := by
    intro K
    have hC : ∀ k, ∑ a ∈ Finset.range (k + 1), c a ≤ ∑' n, c n := fun k =>
      hc.sum_le_tsum _ (fun i _ => hc0 i)
    have hC0 : 0 ≤ ∑' n, c n := tsum_nonneg hc0
    calc ∑ k ∈ Finset.range K, conv c d k ^ 2
        ≤ ∑ k ∈ Finset.range K, (∑' n, c n) * ∑ a ∈ Finset.range (k + 1), c a * d (k - a) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (sq_sum_mul_le _ hc0).trans ?_
          exact mul_le_mul_of_nonneg_right (hC k)
            (Finset.sum_nonneg fun a _ => mul_nonneg (hc0 a) (sq_nonneg _))
      _ = (∑' n, c n) * ∑ k ∈ Finset.range K, ∑ a ∈ Finset.range (k + 1), c a * d (k - a) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (∑' n, c n) * ((∑ a ∈ Finset.range K, c a) * ∑ b ∈ Finset.range K, d b ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_range_sum_conv_le hc0 (fun n => sq_nonneg (d n)) K) hC0
      _ ≤ (∑' n, c n) * ((∑' n, c n) * ∑' n, d n ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hc.sum_le_tsum _ (fun i _ => hc0 i))
            (hd.sum_le_tsum _ (fun i _ => sq_nonneg (d i))) (Finset.sum_nonneg fun i _ => sq_nonneg _) hC0) hC0
      _ = (∑' n, c n) ^ 2 * ∑' n, d n ^ 2 := by ring
  exact ⟨summable_of_sum_range_le (fun k => sq_nonneg _) hpart,
    Real.tsum_le_of_sum_range_le (fun k => sq_nonneg _) hpart⟩

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
