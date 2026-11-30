import NlsGge.InfiniteVolume.Hierarchy.LocalizationTruncation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBilinear

/-! CP7 HI-14 (static): the commutator of `A = (−1)^j ∂^{2j} + ∑ C_ν ∂^ν` with multiplication by a real smooth `m` is the
order-`≤ 2j−1` operator obtained by Leibniz,
`A(m g) − m A g = (−1)^j T_{2j}(m,g) + ∑_ν C_ν T_ν(m,g)`, `T_n(m,g) = ∑_{i<n} C(n,i+1) m^{(i+1)} g^{(n−i−1)}`;
and the product rule for commutators `[L, m₁m₂] = m₁[L,m₂] + [L,m₁]m₂`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- multiplication by a real function -/
def mulR (m : ℝ → ℝ) (g : ℝ → ℂ) : ℝ → ℂ := fun y => ((m y : ℝ) : ℂ) * g y

/-- `T_n(m,g) = ∑_{i<n} C(n,i+1) m^{(i+1)} g^{(n−i−1)}` (= `(m g)^{(n)} − m g^{(n)}`) -/
def leibTail (n : ℕ) (m : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * ((iteratedDeriv (i + 1) m x : ℝ) : ℂ) * iteratedDeriv (n - (i + 1)) g x

theorem leibniz_tail (n : ℕ) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    iteratedDeriv n (mulR m g) x = ((m x : ℝ) : ℂ) * iteratedDeriv n g x + leibTail n m g x := by
  have hmc : ContDiff ℝ ∞ (fun y => ((m y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hm
  have hmul := iteratedDeriv_mul (n := n) (x := x) (f := fun y => ((m y : ℝ) : ℂ)) (g := g)
    (hmc.contDiffAt.of_le (by exact_mod_cast le_top)) (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  have h' : iteratedDeriv n (mulR m g) x = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
      iteratedDeriv i (fun y => ((m y : ℝ) : ℂ)) x * iteratedDeriv (n - i) g x := hmul
  rw [h', Finset.sum_range_succ']
  simp only [iteratedDeriv_ofReal hm, Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, one_mul, Nat.sub_zero]
  unfold leibTail
  ring

/-- the commutator `[A, m] g = A(m g) − m A g` for `A = hiOperator j Cf` -/
theorem hiOperator_comm_mul (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    hiOperator j Cf (mulR m g) x - ((m x : ℝ) : ℂ) * hiOperator j Cf g x =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) * leibTail (2 * j) m g x +
        ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (leibTail ν m g x) := by
  unfold hiOperator principalOp remainderOp
  simp only [leibniz_tail _ hm hg x, map_add]
  have hscal : ∀ ν, Cf ν x (((m x : ℝ) : ℂ) * iteratedDeriv ν g x) = ((m x : ℝ) : ℂ) * Cf ν x (iteratedDeriv ν g x) := by
    intro ν
    have := (Cf ν x).map_smul (m x) (iteratedDeriv ν g x)
    simpa [Complex.real_smul] using this
  simp only [hscal, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  ring

/-- product rule for commutators with multiplication operators -/
theorem comm_mul_mul {Lop : (ℝ → ℂ) → ℝ → ℂ} (m1 m2 : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    Lop (mulR (fun y => m1 y * m2 y) g) x - ((m1 x * m2 x : ℝ) : ℂ) * Lop g x =
      ((m1 x : ℝ) : ℂ) * (Lop (mulR m2 g) x - ((m2 x : ℝ) : ℂ) * Lop g x) +
        (Lop (mulR m1 (mulR m2 g)) x - ((m1 x : ℝ) : ℂ) * Lop (mulR m2 g) x) := by
  have : mulR (fun y => m1 y * m2 y) g = mulR m1 (mulR m2 g) := by
    funext y; simp [mulR, mul_assoc]
  rw [this]
  push_cast
  ring

#print axioms hiOperator_comm_mul

end NlsGge.InfiniteVolume.Hierarchy
