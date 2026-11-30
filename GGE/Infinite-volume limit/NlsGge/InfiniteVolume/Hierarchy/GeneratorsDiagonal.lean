import NlsGge.InfiniteVolume.Hierarchy.GeneratorsRecurrence

/-!
# IN-HIERARCHY-GENERATOR proof pieces (hard-chain, round 45): the diagonal equation `A_n' = qC_n − rB_n`

`proof:IN-HIERARCHY-GENERATOR`, first paragraph: from `S² = I` (`diag_cauchy_zero`) and the two off-diagonal recurrences,
`S_x − [U_A, S] = Dσ₃` with `2AD = 0`, and `A = 1 + O(z⁻¹)` invertible gives `D = 0`.  Coefficientwise:
`Σ_{k ≤ n} A_k D_{n−k} = 0` (`cauchy_identity`), hence `D_n = 0` by strong induction (`deriv_generatorA`).
-/

set_option autoImplicit false
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

theorem sum_range_reflect' {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k (n - k) = ∑ k ∈ Finset.range (n + 1), f (n - k) k := by
  rw [← Finset.sum_range_reflect (fun k => f k (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]

theorem sum_shift_tele (b c : ℕ → ℂ) (b0 : b 0 = 0) (c0 : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), b (k + 1) * c (n - k) = ∑ k ∈ Finset.range (n + 1), b k * c (n - k + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, c0, b0, mul_zero, zero_mul, add_zero, add_zero]
  exact Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [show n - (k + 1) + 1 = n - k by omega]

/-- the coefficient identity behind `2AD = 0` -/
theorem cauchy_identity (a b c a' : ℕ → ℂ) (Q R : ℂ) (b0 : b 0 = 0) (c0 : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (a' k * a (n - k) + a k * a' (n - k) +
        (-2 * Complex.I * b (k + 1) - 2 * Q * a k) * c (n - k) +
        b k * (2 * Complex.I * c (n - k + 1) + 2 * R * a (n - k))) =
      2 * ∑ k ∈ Finset.range (n + 1), a k * (a' (n - k) - (Q * c (n - k) - R * b (n - k))) := by
  set S1 := ∑ k ∈ Finset.range (n + 1), a' k * a (n - k)
  set S2 := ∑ k ∈ Finset.range (n + 1), a k * a' (n - k)
  set S3 := ∑ k ∈ Finset.range (n + 1), a k * c (n - k)
  set S4 := ∑ k ∈ Finset.range (n + 1), a k * b (n - k)
  set S5 := ∑ k ∈ Finset.range (n + 1), b (k + 1) * c (n - k)
  set S6 := ∑ k ∈ Finset.range (n + 1), b k * c (n - k + 1)
  set S7 := ∑ k ∈ Finset.range (n + 1), b k * a (n - k)
  have hL : ∑ k ∈ Finset.range (n + 1), (a' k * a (n - k) + a k * a' (n - k) +
        (-2 * Complex.I * b (k + 1) - 2 * Q * a k) * c (n - k) +
        b k * (2 * Complex.I * c (n - k + 1) + 2 * R * a (n - k))) =
      S1 + S2 + (-2 * Complex.I) * S5 + (-2 * Q) * S3 + (2 * Complex.I) * S6 + (2 * R) * S7 := by
    simp only [S1, S2, S3, S5, S6, S7, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hR : 2 * ∑ k ∈ Finset.range (n + 1), a k * (a' (n - k) - (Q * c (n - k) - R * b (n - k))) =
      2 * S2 + (-2 * Q) * S3 + (2 * R) * S4 := by
    simp only [S2, S3, S4, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h12 : S1 = S2 := by
    simp only [S1, S2]
    rw [sum_range_reflect' (fun i j => a' i * a j) n]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h74 : S7 = S4 := by
    simp only [S7, S4]
    rw [sum_range_reflect' (fun i j => b i * a j) n]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h56 : S5 = S6 := sum_shift_tele b c b0 c0 n
  rw [hL, hR, h12, h74, h56]
  ring

variable (q r : ℝ → ℂ)

/-- **the diagonal equation** `A_n' = qC_n − rB_n` -/
theorem deriv_generatorA (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (n : ℕ) (x : ℝ) :
    deriv (generatorABC q r n).1 x = q x * (generatorABC q r n).2.2 x - r x * (generatorABC q r n).2.1 x := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [generatorABC_zero]; simp
    have hsm := contDiff_generatorABC q r hq hr
    have hdiff : ∀ k, Differentiable ℝ (generatorABC q r k).1 ∧ Differentiable ℝ (generatorABC q r k).2.1 ∧
        Differentiable ℝ (generatorABC q r k).2.2 := fun k =>
      ⟨(hsm k).1.differentiable (by simp), (hsm k).2.1.differentiable (by simp),
        (hsm k).2.2.differentiable (by simp)⟩
    -- derivative of the vanishing Cauchy sum
    set F : ℝ → ℂ := fun y => ∑ k ∈ Finset.range (n + 1), ((generatorABC q r k).1 y * (generatorABC q r (n - k)).1 y +
      (generatorABC q r k).2.1 y * (generatorABC q r (n - k)).2.2 y) with hF
    have hF0 : F = fun _ => 0 := funext fun y => diag_cauchy_zero q r n hn y
    have hFd : HasDerivAt F (∑ k ∈ Finset.range (n + 1),
        (deriv (generatorABC q r k).1 x * (generatorABC q r (n - k)).1 x +
          (generatorABC q r k).1 x * deriv (generatorABC q r (n - k)).1 x +
        (deriv (generatorABC q r k).2.1 x * (generatorABC q r (n - k)).2.2 x +
          (generatorABC q r k).2.1 x * deriv (generatorABC q r (n - k)).2.2 x))) x := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (((hdiff k).1 x).hasDerivAt.mul ((hdiff (n - k)).1 x).hasDerivAt).add
        (((hdiff k).2.1 x).hasDerivAt.mul ((hdiff (n - k)).2.2 x).hasDerivAt)
    have hE : (∑ k ∈ Finset.range (n + 1),
        (deriv (generatorABC q r k).1 x * (generatorABC q r (n - k)).1 x +
          (generatorABC q r k).1 x * deriv (generatorABC q r (n - k)).1 x +
        (deriv (generatorABC q r k).2.1 x * (generatorABC q r (n - k)).2.2 x +
          (generatorABC q r k).2.1 x * deriv (generatorABC q r (n - k)).2.2 x))) = 0 := by
      have h0 : HasDerivAt F 0 x := by rw [hF0]; exact hasDerivAt_const x 0
      exact hFd.unique h0
    -- rewrite through the identity
    have hci := cauchy_identity (fun k => (generatorABC q r k).1 x) (fun k => (generatorABC q r k).2.1 x)
      (fun k => (generatorABC q r k).2.2 x) (fun k => deriv (generatorABC q r k).1 x) (q x) (r x)
      (by simp [generatorABC_zero]) (by simp [generatorABC_zero]) n
    simp only [← deriv_generatorB, ← deriv_generatorC] at hci
    have hci' : ∑ k ∈ Finset.range (n + 1), (generatorABC q r k).1 x *
        (deriv (generatorABC q r (n - k)).1 x - (q x * (generatorABC q r (n - k)).2.2 x -
          r x * (generatorABC q r (n - k)).2.1 x)) = 0 := by
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      have key : 2 * ∑ k ∈ Finset.range (n + 1), (generatorABC q r k).1 x *
          (deriv (generatorABC q r (n - k)).1 x - (q x * (generatorABC q r (n - k)).2.2 x -
            r x * (generatorABC q r (n - k)).2.1 x)) = 0 := by
        rw [← hci, ← hE]
        exact Finset.sum_congr rfl fun k _ => by ring
      exact (mul_eq_zero.1 key).resolve_left h2
    rw [Finset.sum_range_succ'] at hci'
    have hrest : ∑ k ∈ Finset.range n, (generatorABC q r (k + 1)).1 x *
        (deriv (generatorABC q r (n - (k + 1))).1 x - (q x * (generatorABC q r (n - (k + 1))).2.2 x -
          r x * (generatorABC q r (n - (k + 1))).2.1 x)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have := Finset.mem_range.1 hk
        rw [ih (n - (k + 1)) (by omega) x, sub_self, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, generatorABC_zero] at hci'
    simp only [one_mul] at hci'
    exact sub_eq_zero.1 hci'

end NlsGge.InfiniteVolume.Hierarchy
