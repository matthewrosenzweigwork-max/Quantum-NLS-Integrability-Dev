import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNBasis
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNKatoSolve
import Mathlib.Analysis.PSeries

/-! LLFP-EXT-BETHE (support F1), layer 6: the Fourier symbol, the pair-diagonal lattice
`(r, n) ↦ m` ("two modes `(m_a, m_b) = (r_a - n, n)` merged into the total momentum `r_a`") and the
uniform fibre bound that makes the diagonal trace bounded by the `H¹` norm, i.e. the N-fold
diagonal-trace estimate.

For a pair `a ≠ b` of particles let `R_b = {r : Fin N → ℤ // r b = 0}`. The equivalence
`pairSplit a b : R_b × ℤ ≃ (Fin N → ℤ)` sends `(r, n)` to the mode `m` with `m_b = n`,
`m_a = r_a - n`, `m_c = r_c` otherwise, and its inverse is the merge `m ↦ (m with m_a + m_b in
slot a and 0 in slot b, m_b)`. The sum of the Fourier coefficients along the fibre
`n ↦ û(pairSplit (r,n))` is the Fourier coefficient at `r` of the restriction of `u` to the
diagonal `x_a = x_b` (see `LLFP_EXT_BetheHamNRestrict`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace LiebLiniger.FixedPeriod.EXT.HamN

/-- Wave number `k_n = 2π n / L` of the `n`-th Fourier mode on the circle of length `L`. -/
def waveNumber (L : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / L

/-- Kinetic symbol `Σ_i k_{m_i}²` of the mode `m : Fin N → ℤ` (the eigenvalue of `-Σ_i ∂_i²`). -/
def wtN (L : ℝ) (N : ℕ) (m : Fin N → ℤ) : ℝ := ∑ i, waveNumber L (m i) ^ 2

theorem wtN_nonneg (L : ℝ) (N : ℕ) (m : Fin N → ℤ) : 0 ≤ wtN L N m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem waveNumber_sq (L : ℝ) (n : ℤ) :
    waveNumber L n ^ 2 = (2 * Real.pi / L) ^ 2 * (n : ℝ) ^ 2 := by
  unfold waveNumber; ring

/-- The pair-diagonal lattice: modes of the other particles together with the merged total
momentum of the pair, the slot `b` being frozen to `0`. -/
def PairLat (N : ℕ) (b : Fin N) : Type := {r : Fin N → ℤ // r b = 0}

/-- Split a merged mode `r` (with `r_b = 0`) and a relative momentum `n` into the two-particle
modes `(m_a, m_b) = (r_a - n, n)`. -/
def pairSplit {N : ℕ} (a b : Fin N) (hab : a ≠ b) : PairLat N b × ℤ ≃ (Fin N → ℤ) where
  toFun x := Function.update (Function.update x.1.1 a (x.1.1 a - x.2)) b x.2
  invFun m := (⟨Function.update (Function.update m a (m a + m b)) b 0, by simp⟩, m b)
  left_inv := by
    rintro ⟨⟨r, hr⟩, n⟩
    refine Prod.ext (Subtype.ext (funext fun c => ?_)) ?_
    · by_cases hcb : c = b
      · subst hcb; simp [hr]
      · by_cases hca : c = a
        · subst hca; simp [hab, hcb]
        · simp [hca, hcb]
    · simp
  right_inv := by
    intro m
    funext c
    by_cases hcb : c = b
    · subst hcb; simp
    · by_cases hca : c = a
      · subst hca; simp [hab, hcb]
      · simp [hca, hcb]

theorem pairSplit_apply_b {N : ℕ} (a b : Fin N) (hab : a ≠ b) (r : PairLat N b) (n : ℤ) :
    pairSplit a b hab (r, n) b = n := by
  simp [pairSplit]

theorem pairSplit_apply_a {N : ℕ} (a b : Fin N) (hab : a ≠ b) (r : PairLat N b) (n : ℤ) :
    pairSplit a b hab (r, n) a = r.1 a - n := by
  simp [pairSplit, hab]

theorem pairSplit_apply_other {N : ℕ} (a b : Fin N) (hab : a ≠ b) (r : PairLat N b) (n : ℤ)
    (c : Fin N) (hca : c ≠ a) (hcb : c ≠ b) : pairSplit a b hab (r, n) c = r.1 c := by
  simp [pairSplit, hca, hcb]

theorem waveNumber_sq_le_wtN (L : ℝ) {N : ℕ} (a b : Fin N) (hab : a ≠ b) (r : PairLat N b)
    (n : ℤ) : waveNumber L n ^ 2 ≤ wtN L N (pairSplit a b hab (r, n)) := by
  unfold wtN
  have := Finset.single_le_sum (f := fun i => waveNumber L (pairSplit a b hab (r, n) i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ b)
  simpa [pairSplit_apply_b] using this

theorem summable_inv_one_add_waveNumber_sq (L : ℝ) (hL : 0 < L) :
    Summable fun n : ℤ => (1 + waveNumber L n ^ 2)⁻¹ := by
  set c : ℝ := (2 * Real.pi / L) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hg : Summable fun n : ℤ => c⁻¹ * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset ?_
  intro n hn
  by_contra hn0
  apply hn
  have hn0' : n ≠ 0 := hn0
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0'
  have hpos : 0 < c * (n : ℝ) ^ 2 := by positivity
  rw [waveNumber_sq, ← hc]
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by positivity))]
  calc (1 + c * (n : ℝ) ^ 2)⁻¹ ≤ (c * (n : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ hpos (le_add_of_nonneg_left zero_le_one)
    _ = c⁻¹ * (1 / (n : ℝ) ^ 2) := by rw [mul_inv, one_div]

/-- **N-fold diagonal-trace bound** (uniform in the fibre): along every fibre of every pair channel
`∑_{n∈F} (1 + wt (pairSplit (r,n)))⁻¹ ≤ B := ∑'_n (1 + k_n²)⁻¹`. -/
theorem pair_fibre_bound (L : ℝ) (hL : 0 < L) {N : ℕ} (a b : Fin N) (hab : a ≠ b)
    (r : PairLat N b) (F : Finset ℤ) :
    ∑ n ∈ F, (1 + wtN L N (pairSplit a b hab (r, n)))⁻¹ ≤
      ∑' n : ℤ, (1 + waveNumber L n ^ 2)⁻¹ := by
  refine (Finset.sum_le_sum fun n _ => ?_).trans
    ((summable_inv_one_add_waveNumber_sq L hL).sum_le_tsum F
      (fun n _ => inv_nonneg.2 (by positivity)))
  exact inv_anti₀ (by positivity) (by linarith [waveNumber_sq_le_wtN L a b hab r n])

end LiebLiniger.FixedPeriod.EXT.HamN
