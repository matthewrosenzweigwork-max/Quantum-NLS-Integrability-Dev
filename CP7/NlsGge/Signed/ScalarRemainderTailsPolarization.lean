import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm

/-!
# FP-10 clause (3), entire series: real polarization (hard-chain, round 39)

Pure multilinear algebra (no project definitions).  For a real multilinear form `M` in `n` arguments and
vectors `e : Fin n → E`, with signs `σ(b) = ±1` (`b : Bool`),

  `∑_{ε ∈ {±1}^n} (∏ ε_i) M(y_ε, …, y_ε) = 2^n ∑_{π ∈ S_n} M(e ∘ π)`,  `y_ε = ∑ ε_i e_i`.

Consequently the symmetrization `∑_π M(e ∘ π)` is controlled by the DIAGONAL values of `M` on the `2^n`
points `y_ε` (`abs_sum_perm_le`).  This is the degree-wise step used to bound the homogeneous components
of the summed remainder from their diagonal word-sector majorants.
-/

set_option autoImplicit false
open Finset

namespace NlsGge.Signed.Periodic.ScalarTails

/-- the sign attached to a Boolean -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by unfold sgn; split_ifs <;> simp

theorem sum_sgn_pow (c : ℕ) : ∑ b : Bool, sgn b * sgn b ^ c = if Even c then 0 else 2 := by
  simp only [Fintype.sum_bool, sgn, if_true, Bool.false_eq_true, if_false, one_pow, one_mul]
  rcases Nat.even_or_odd c with h | h
  · rw [h.neg_one_pow, if_pos h]; norm_num
  · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 h)]; norm_num

/-- the character sum: nonzero exactly for bijective index maps -/
theorem char_sum {n : ℕ} (r : Fin n → Fin n) :
    ∑ ε : Fin n → Bool, (∏ i, sgn (ε i)) * ∏ l, sgn (ε (r l)) =
      if Function.Bijective r then (2 : ℝ) ^ n else 0 := by
  classical
  have hfib : ∀ ε : Fin n → Bool, ∏ l, sgn (ε (r l)) =
      ∏ i, sgn (ε i) ^ (#{l | r l = i}) := by
    intro ε
    rw [← Finset.prod_fiberwise' Finset.univ r (fun i => sgn (ε i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_const]
  simp_rw [hfib, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => sgn b * sgn b ^ (#{l | r l = i}))]
  simp_rw [sum_sgn_pow]
  by_cases hr : Function.Bijective r
  · rw [if_pos hr]
    have hc : ∀ i, #{l | r l = i} = 1 := by
      intro i
      obtain ⟨l0, hl0⟩ := hr.2 i
      rw [Finset.card_eq_one]
      refine ⟨l0, Finset.ext fun l => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hr.1 (h.trans hl0.symm), fun h => h ▸ hl0⟩
    simp [hc]
  · rw [if_neg hr]
    have hns : ¬ Function.Surjective r := fun hs =>
      hr ⟨Finite.injective_iff_surjective.2 hs, hs⟩
    simp only [Function.Surjective, not_forall] at hns
    obtain ⟨i, hi⟩ := hns
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : #{l | r l = i} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun l _ h => hi ⟨l, h⟩
    simp [this]

/-- **Real polarization identity.** -/
theorem polarization {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (M : MultilinearMap ℝ (fun _ : Fin n => E) ℝ) (e : Fin n → E) :
    ∑ ε : Fin n → Bool, (∏ i, sgn (ε i)) * M (fun _ => ∑ i, sgn (ε i) • e i) =
      2 ^ n * ∑ π : Equiv.Perm (Fin n), M (fun l => e (π l)) := by
  classical
  have hexp : ∀ ε : Fin n → Bool, M (fun _ => ∑ i, sgn (ε i) • e i) =
      ∑ r : Fin n → Fin n, (∏ l, sgn (ε (r l))) * M (fun l => e (r l)) := by
    intro ε
    rw [MultilinearMap.map_sum M (fun (_ : Fin n) i => sgn (ε i) • e i)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ M (fun l => sgn (ε (r l))) (fun l => e (r l)), smul_eq_mul]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hr : ∀ r : Fin n → Fin n, ∑ ε : Fin n → Bool, (∏ i, sgn (ε i)) *
      ((∏ l, sgn (ε (r l))) * M (fun l => e (r l))) =
      (if Function.Bijective r then (2 : ℝ) ^ n else 0) * M (fun l => e (r l)) := by
    intro r
    rw [← char_sum r, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ε _ => by ring
  simp_rw [hr]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun π _ => ⇑π) (fun r hr => Equiv.ofBijective r (Finset.mem_filter.1 hr).2)
    (fun π _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, π.bijective⟩) (fun _ _ => Finset.mem_univ _)
    (fun π _ => by ext; rfl) (fun r _ => rfl) (fun π _ => rfl)

/-- The symmetrization is bounded by the diagonal values on the `2^n` sign points. -/
theorem abs_sum_perm_le {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (M : MultilinearMap ℝ (fun _ : Fin n => E) ℝ) (e : Fin n → E) (K : ℝ)
    (hK : ∀ ε : Fin n → Bool, |M (fun _ => ∑ i, sgn (ε i) • e i)| ≤ K) :
    |∑ π : Equiv.Perm (Fin n), M (fun l => e (π l))| ≤ K := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hpol := polarization M e
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by
    simp [Fintype.card_bool]
  have hle : |2 ^ n * ∑ π : Equiv.Perm (Fin n), M (fun l => e (π l))| ≤ 2 ^ n * K := by
    rw [← hpol]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ε : Fin n → Bool, |(∏ i, sgn (ε i)) * M (fun _ => ∑ i, sgn (ε i) • e i)|
        ≤ ∑ _ε : Fin n → Bool, K := Finset.sum_le_sum fun ε _ => by
          rw [abs_mul, Finset.abs_prod]
          simp only [abs_sgn, Finset.prod_const_one, one_mul]
          exact hK ε
      _ = 2 ^ n * K := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [abs_mul, abs_of_pos h2] at hle
  exact le_of_mul_le_mul_left hle h2

end NlsGge.Signed.Periodic.ScalarTails
