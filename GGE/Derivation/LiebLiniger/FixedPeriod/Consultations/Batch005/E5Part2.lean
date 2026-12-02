/-
Batch005 E5 (completeness) statement skeleton, Part 2 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-371, 0013-336, 0013-338.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P2_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-371
theorem LLFPB4_B5_filter_submultiset
    {α : Type*} [DecidableEq α] (A B : Multiset α) (hB : B ≤ A)
    (p : α → Prop) [DecidablePred p] :
    (A - B).filter p = A.filter p - B.filter p := by
  exact Multiset.filter_sub p A B

theorem LLFPB4_B5_filter_submultiset_card
    {α : Type*} [DecidableEq α] (A B : Multiset α) (hB : B ≤ A)
    (p : α → Prop) [DecidablePred p] :
    ((A - B).filter p).card = (A.filter p).card - (B.filter p).card := by
  rw [LLFPB4_B5_filter_submultiset A B hB p, Multiset.card_sub (Multiset.filter_le_filter p hB)]

-- B4-0013-336
-- NEW (name proposed); exact pair-swap correspondence
def LLFPB4_B5_orderedPairSwap (N : ℕ) :
    {p : Fin N × Fin N // p.1 < p.2} ≃
      {p : Fin N × Fin N // p.2 < p.1} where
  toFun := fun p => ⟨(p.val.2, p.val.1), p.property⟩
  invFun := fun p => ⟨(p.val.2, p.val.1), p.property⟩
  left_inv := fun p => Subtype.ext rfl
  right_inv := fun p => Subtype.ext rfl

-- NEW (names proposed)
theorem LLFPB4_B5_skew_kernel_pairing {N : ℕ}
    (w : Fin N → ℝ) (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b : Fin N, a ≠ b → A b a = -A a b) :
    (∑ a : Fin N, w a * ∑ b ∈ Finset.univ.erase a, A a b) =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        (w b - w a) * A b a := by
  have h1 : ∀ a : Fin N, w a * ∑ b ∈ Finset.univ.erase a, A a b =
      ∑ b, (if a < b then w a * A a b else 0) + ∑ b, (if b < a then w a * A a b else 0) := by
    intro a
    rw [← Finset.filter_ne', Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne', not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.2 h.le]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun a b => if b < a then w a * A a b else 0), ← Finset.sum_add_distrib]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a < b
  · have hAab : A a b = -A b a := hA b a h.ne'
    simp only [h, ite_true]
    rw [hAab]; ring
  · simp [h]

-- AUX-BEGIN LLFPB4_B5_centered_rank_sq_sum
theorem LLFPB5_aux_E5P2_sum_range_id (M : ℕ) :
    ∑ i ∈ Finset.range M, (i : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem LLFPB5_aux_E5P2_sum_range_sq_shift (c : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range M, ((i : ℝ) - c) ^ 2 =
      (((M : ℝ) - 1) * M * (2 * M - 1) / 6) - 2 * c * ((M : ℝ) * ((M : ℝ) - 1) / 2) +
        M * c ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
-- AUX-END
theorem LLFPB4_B5_centered_rank_sq_sum (N : ℕ) :
    (∑ a : Fin N,
      (LiebLiniger.FixedPeriod.centeredCollisionDirection a) ^ 2) =
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
  have h : (∑ a : Fin N, (LiebLiniger.FixedPeriod.centeredCollisionDirection a) ^ 2) =
      ∑ a : Fin N, ((a.val : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 := rfl
  rw [h, Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) N,
    LLFPB5_aux_E5P2_sum_range_sq_shift]
  ring

theorem LLFPB4_B5_unordered_pair_count (N : ℕ) :
    (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b),
      (1 : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have h1 : ∀ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b), (1 : ℝ) =
      ((N - 1 - a.val : ℕ) : ℝ) := by
    intro a
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter (fun b : Fin N => a < b)) = Finset.Ioi a :=
      Finset.filter_lt_eq_Ioi
    rw [this, Fin.card_Ioi]
  rw [Finset.sum_congr rfl fun a _ => h1 a,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => ((N - 1 - i : ℕ) : ℝ)) N,
    Finset.sum_range_reflect (fun i : ℕ => (i : ℝ)) N, LLFPB5_aux_E5P2_sum_range_id]

-- B4-0013-338
-- NEW (names proposed)
theorem LLFPB4_B5_product_telescoping (M : ℕ) (z : Fin M → ℂ) :
    (∏ i : Fin M, (1 + z i)) - 1 =
      ∑ i : Fin M, z i * ∏ j ∈ Finset.univ.filter (fun j => j < i),
        (1 + z j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hA : ∀ i : Fin M, ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j < i.castSucc), (1 + z j) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin M => j < i), (1 + z j.castSucc) := by
      intro i
      rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
      have hl : ¬ (Fin.last M < i.castSucc) := not_lt.2 (Fin.castSucc_lt_last i).le
      simp only [Fin.castSucc_lt_castSucc_iff, hl, ite_false, mul_one]
    have hB : ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j < Fin.last M), (1 + z j) =
        ∏ j : Fin M, (1 + z j.castSucc) := by
      rw [Finset.prod_filter, Fin.prod_univ_castSucc]
      simp [Fin.castSucc_lt_last]
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, hB]
    have ih' := ih (fun i => z i.castSucc)
    have hS : ∑ i : Fin M, z i.castSucc *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j < i.castSucc), (1 + z j) =
        ∏ i : Fin M, (1 + z i.castSucc) - 1 := by
      rw [ih']
      exact Finset.sum_congr rfl fun i _ => by rw [hA i]
    rw [hS]
    ring

theorem LLFPB4_B5_product_near_one_bound (M : ℕ)
    (z : Fin M → ℂ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hz : ∀ i : Fin M, ‖z i‖ ≤ δ) :
    ‖(∏ i : Fin M, (1 + z i)) - 1‖ ≤
      (M : ℝ) * δ * (2 : ℝ) ^ (M - 1) := by
  rw [LLFPB4_B5_product_telescoping M z]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i : Fin M, ‖z i * ∏ j ∈ Finset.univ.filter (fun j : Fin M => j < i), (1 + z j)‖ ≤
      δ * 2 ^ (M - 1) := by
    intro i
    rw [norm_mul, norm_prod]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin M => j < i), ‖1 + z j‖ ≤
        ∏ j ∈ Finset.univ.filter (fun j : Fin M => j < i), (1 + δ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
        (norm_add_le _ _).trans (by rw [norm_one]; linarith [hz j])
    rw [Finset.prod_const] at h1
    have hcard : (Finset.univ.filter (fun j : Fin M => j < i)).card ≤ M - 1 := by
      have hsub : Finset.univ.filter (fun j : Fin M => j < i) ⊆ Finset.univ.erase i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj.ne]
      have := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
    have h2 : (1 + δ) ^ (Finset.univ.filter (fun j : Fin M => j < i)).card ≤ 2 ^ (M - 1) :=
      calc (1 + δ) ^ (Finset.univ.filter (fun j : Fin M => j < i)).card
          ≤ 2 ^ (Finset.univ.filter (fun j : Fin M => j < i)).card :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ 2 ^ (M - 1) := pow_le_pow_right₀ (by norm_num) hcard
    exact mul_le_mul (hz i) (h1.trans h2) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hδ0
  calc ∑ i : Fin M, ‖z i * ∏ j ∈ Finset.univ.filter (fun j : Fin M => j < i), (1 + z j)‖
      ≤ (Finset.univ : Finset (Fin M)).card • (δ * 2 ^ (M - 1)) :=
        Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i
    _ = (M : ℝ) * δ * (2 : ℝ) ^ (M - 1) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem LLFPB4_B5_finset_product_near_one_bound {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ δ) :
    ‖(∏ i ∈ s, (1 + z i)) - 1‖ ≤
      (s.card : ℝ) * δ * (2 : ℝ) ^ (s.card - 1) := by
  have e := s.equivFin
  have hprod : ∏ i ∈ s, (1 + z i) = ∏ k : Fin s.card, (1 + z (e.symm k : ι)) := by
    rw [← Finset.prod_coe_sort s (fun i => 1 + z i)]
    exact (Equiv.prod_comp e.symm (fun x : {x // x ∈ s} => 1 + z x)).symm
  rw [hprod]
  exact LLFPB4_B5_product_near_one_bound s.card (fun k => z (e.symm k : ι)) δ hδ0 hδ1
    fun k => hz _ (e.symm k).2

end LiebLiniger.FixedPeriod.Quantum
