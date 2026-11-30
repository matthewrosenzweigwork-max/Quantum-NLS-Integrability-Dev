import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetSupport
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# IN-HIERARCHY-GENERATOR clause (2): principal part and degree structure (hard-chain, round 46)

`pABC_inv`: the monomial invariants of `A_n, B_n, C_n` (weight `n`; `A_n` even degree `≥ 2` for `n ≥ 1`; `B_n, C_n` odd degree;
`B_n − i(i/2)^{n−1}X(n−1,q)`, `C_n − i(−i/2)^{n−1}X(n−1,r)` of odd degree `≥ 3`), by induction on the recurrence.
`principal_part`: `P_j(u) = (−1)^{j+1} i u^{(2j)} + N(jets)` with every monomial of `N` of odd degree `d ≥ 3` and derivative count
`2j + 1 − d` — the approved clause (2), with the probe's literal `jetVal`/`derivCount` formulas.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

theorem wt_add_single (m : JetMon) (v : ℕ × Bool) : wt (Finsupp.single v 1 + m) = v.1 + 1 + wt m := by
  rw [map_add, wt_single]

theorem pABC_inv (n : ℕ) :
    AllMon (pABC n).1 (PA n) ∧ AllMon (pABC n).2.1 (PB n) ∧ AllMon (pABC n).2.2 (PB n) ∧
      (1 ≤ n → AllMon ((pABC n).2.1 - bLin n) (PR n) ∧ AllMon ((pABC n).2.2 - cLin n) (PR n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [pABC_zero]
      refine ⟨fun s hs => ?_, allMon_zero _, allMon_zero _, fun h => absurd h (by norm_num)⟩
      rw [show (1 : JetPoly) = monomial 0 1 from rfl] at hs
      rw [Finset.mem_singleton.1 (support_monomial_subset hs)]
      exact ⟨by simp, by simp, fun h => absurd h (by norm_num)⟩
    have hm := ih m (Nat.lt_succ_self m)
    -- the X·A contribution
    have hXA : ∀ b : Bool, AllMon (2 * X (0, b) * (pABC m).1) (PB (m + 1)) := fun b =>
      allMon_mul (p := fun s => s = Finsupp.single (0, b) 1) (allMon_two_mul (allMon_X _ rfl)) hm.1
        fun m1 m2 h1 h2 => by
          subst h1
          refine ⟨by rw [wt_add_single, h2.1]; ring, ?_⟩
          rw [map_add, Finsupp.degree_single]
          exact h2.2.1.one_add
    have hXAR : 1 ≤ m → ∀ b : Bool, AllMon (2 * X (0, b) * (pABC m).1) (PR (m + 1)) := fun h1m b =>
      allMon_mul (p := fun s => s = Finsupp.single (0, b) 1) (allMon_two_mul (allMon_X _ rfl)) hm.1
        fun m1 m2 h1 h2 => by
          subst h1
          refine ⟨by rw [wt_add_single, h2.1]; ring, ?_, ?_⟩
          · rw [map_add, Finsupp.degree_single]; exact h2.2.1.one_add
          · rw [map_add, Finsupp.degree_single]; have := h2.2.2 h1m; omega
    have hDer : ∀ (P : JetPoly) (pp : ℕ → JetMon → Prop),
        (∀ s v, v ∈ s.support → pp m s → pp (m + 1) (s - Finsupp.single v 1 + Finsupp.single (v.1 + 1, v.2) 1)) →
        AllMon P (pp m) → AllMon (jetDer P) (pp (m + 1)) := fun P pp hpp hP =>
      allMon_jetDer P fun s hs v hv => hpp s v hv (hP s hs)
    have shiftB : ∀ s v, v ∈ s.support → PB m s → PB (m + 1) (s - Finsupp.single v 1 + Finsupp.single (v.1 + 1, v.2) 1) :=
      fun s v hv h => ⟨by rw [wt_shift s v hv, h.1], by rw [degree_shift s v hv]; exact h.2⟩
    have shiftR : ∀ s v, v ∈ s.support → PR m s → PR (m + 1) (s - Finsupp.single v 1 + Finsupp.single (v.1 + 1, v.2) 1) :=
      fun s v hv h => ⟨by rw [wt_shift s v hv, h.1], by rw [degree_shift s v hv]; exact h.2.1,
        by rw [degree_shift s v hv]; exact h.2.2⟩
    rw [pABC_succ]
    refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
    · refine allMon_C_mul _ (allMon_sum _ _ fun k _ => ?_)
      have hk := k.2
      simp only [Finset.mem_Ioo] at hk
      have h1 := ih k.1 (by omega)
      have h2 := ih (m + 1 - k.1) (by omega)
      refine allMon_add (allMon_mul h1.1 h2.1 fun m1 m2 a1 a2 => ?_) (allMon_mul h1.2.1 h2.2.2.1 fun m1 m2 a1 a2 => ?_)
      · refine ⟨by rw [map_add, a1.1, a2.1]; omega, by rw [map_add]; exact a1.2.1.add a2.2.1, fun _ => ?_⟩
        rw [map_add]; have := a1.2.2 (by omega); omega
      · refine ⟨by rw [map_add, a1.1, a2.1]; omega, by rw [map_add]; exact Odd.add_odd a1.2 a2.2, fun _ => ?_⟩
        rw [map_add]; have := a1.2.pos; have := a2.2.pos; omega
    · exact allMon_C_mul _ (allMon_add (hDer _ PB shiftB hm.2.1) (hXA false))
    · exact allMon_C_mul _ (allMon_sub (hDer _ PB shiftB hm.2.2.1) (hXA true))
    · rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [← pABC_succ, pB_one, sub_self]; exact allMon_zero _
      · have heq : C (Complex.I / 2) * (jetDer (pABC m).2.1 + 2 * X (0, false) * (pABC m).1) - bLin (m + 1) =
            C (Complex.I / 2) * (jetDer ((pABC m).2.1 - bLin m) + 2 * X (0, false) * (pABC m).1) := by
          rw [← jetDer_bLin m hpos, map_sub]; ring
        rw [heq]
        exact allMon_C_mul _ (allMon_add (hDer _ PR shiftR (hm.2.2.2 hpos).1) (hXAR hpos false))
    · rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [← pABC_succ, pC_one, sub_self]; exact allMon_zero _
      · have heq : C (-(Complex.I / 2)) * (jetDer (pABC m).2.2 - 2 * X (0, true) * (pABC m).1) - cLin (m + 1) =
            C (-(Complex.I / 2)) * (jetDer ((pABC m).2.2 - cLin m) - 2 * X (0, true) * (pABC m).1) := by
          rw [← jetDer_cLin m hpos, map_sub]; ring
        rw [heq]
        exact allMon_C_mul _ (allMon_sub (hDer _ PR shiftR (hm.2.2.2 hpos).2) (hXAR hpos true))

theorem wt_eq (m : JetMon) : wt m = (∑ v ∈ m.support, v.1 * m v) + m.degree := by
  unfold wt
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul]; ring

theorem iteratedDeriv_conj (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    iteratedDeriv k (fun y => conj (u y)) = fun y => conj (iteratedDeriv k u y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext y
    have hd := ((hu.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) y).hasDerivAt
    exact hd.star.deriv

/-- **IN-HIERARCHY-GENERATOR clause (2)** (literal `jetVal`/`derivCount` formulas of the approved probe). -/
theorem principal_part (j : ℕ) :
    ∃ N : MvPolynomial (ℕ × Bool) ℂ,
      (∀ m ∈ N.support, Odd m.degree ∧ 3 ≤ m.degree ∧ (∑ v ∈ m.support, v.1 * m v) + m.degree = 2 * j + 1) ∧
      ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ x : ℝ,
        hiGenerator j u x = (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u x +
          MvPolynomial.eval (fun v : ℕ × Bool => if v.2 then conj (iteratedDeriv v.1 u x) else iteratedDeriv v.1 u x) N := by
  set R := (pABC (2 * j + 1)).2.1 - bLin (2 * j + 1) with hR
  refine ⟨C (-((2 : ℂ) ^ (2 * j))) * R, fun m hm => ?_, fun u hu x => ?_⟩
  · have h := allMon_C_mul (-((2 : ℂ) ^ (2 * j))) ((pABC_inv (2 * j + 1)).2.2.2 (by omega)).1 m hm
    exact ⟨h.2.1, h.2.2, by rw [← wt_eq, h.1]⟩
  · have hc : ContDiff ℝ ∞ (fun y => conj (u y)) := 
      Complex.conjCLE.contDiff.comp hu
    have hev := (eval_pABC u (fun y => conj (u y)) hu hc (2 * j + 1)).2.1
    have hjets : jets u (fun y => conj (u y)) x =
        fun v : ℕ × Bool => if v.2 then conj (iteratedDeriv v.1 u x) else iteratedDeriv v.1 u x := by
      funext v; unfold jets; rw [iteratedDeriv_conj u hu]
    unfold hiGenerator
    rw [hev]
    simp only
    rw [hjets, show (pABC (2 * j + 1)).2.1 = bLin (2 * j + 1) + R by rw [hR]; ring, map_add]
    simp only [bLin, map_mul, eval_C, eval_X, Bool.false_eq_true, if_false, Nat.add_sub_cancel]
    have hpow : (2 : ℂ) ^ (2 * j) * (Complex.I / 2) ^ (2 * j) = (-1) ^ j := by
      rw [← mul_pow, show (2 : ℂ) * (Complex.I / 2) = Complex.I by ring, pow_mul, Complex.I_sq]
    linear_combination (-(Complex.I * iteratedDeriv (2 * j) u x)) * hpow

end NlsGge.InfiniteVolume.Hierarchy
