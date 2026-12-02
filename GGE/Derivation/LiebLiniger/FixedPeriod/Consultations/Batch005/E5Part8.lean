/-
Batch005 E5 (completeness) statement skeleton, Part 8 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-324, 0013-325, 0013-328, 0013-329, 0013-330, 0013-331.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P8_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part1
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part2
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part5
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part7

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-324
-- NEW (name proposed)
theorem LLFPB4_B5_full_cutoff_local_constant
    (T : ℝ≥0) (lam : ℝ≥0 → ℕ → ℝ)
    (hcont : ∀ j : ℕ, ContinuousOn (fun t => lam t j) (Set.Iic T))
    (hmono : ∀ j : ℕ, MonotoneOn (fun t => lam t j) (Set.Iic T))
    (hinf : Filter.Tendsto (lam 0) Filter.atTop Filter.atTop)
    (s : ℝ≥0) (hs : s ≤ T) (C : ℝ)
    (havoid : ∀ j : ℕ, lam s j ≠ C) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ≥0, t ≤ T → dist t s < δ →
        {j : ℕ | lam t j < C} = {j : ℕ | j < K ∧ lam s j < C} := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j ≥ K, C < lam 0 j :=
    Filter.eventually_atTop.1 (hinf.eventually_gt_atTop C)
  have hs0 : ∀ j, ∀ t ≤ T, lam 0 j ≤ lam t j := fun j t ht =>
    hmono j (show (0 : ℝ≥0) ∈ Set.Iic T by simp) ht (by simp)
  have hev : ∀ᶠ t in nhdsWithin s (Set.Iic T),
      ∀ j ∈ Finset.range K, (lam t j < C ↔ lam s j < C) := by
    rw [Filter.eventually_all_finset]
    intro j _
    rcases lt_or_gt_of_ne (havoid j) with h | h
    · filter_upwards [(hcont j s hs).eventually_lt_const h] with t ht
      exact ⟨fun _ => h, fun _ => ht⟩
    · filter_upwards [(hcont j s hs).eventually_const_lt h] with t ht
      exact ⟨fun h' => absurd h' (not_lt.2 ht.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  obtain ⟨δ, hδ, hP⟩ := LLFPB5_aux_E5P7_delta hev
  refine ⟨K, δ, hδ, fun t htT hd => ?_⟩
  ext j
  show lam t j < C ↔ j < K ∧ lam s j < C
  constructor
  · intro hj
    have hjK : j < K := by
      by_contra hge
      have h1 := hK j (not_lt.1 hge)
      have h2 := hs0 j t htT
      linarith
    exact ⟨hjK, (hP t htT hd j (Finset.mem_range.2 hjK)).1 hj⟩
  · rintro ⟨hjK, hj⟩
    exact (hP t htT hd j (Finset.mem_range.2 hjK)).2 hj

-- B4-0013-325
-- NEW (name proposed)
theorem LLFPB4_B5_label_cutoff_local_constant
    {ι : Type*} (T : ℝ≥0) (e : ι → ℝ≥0 → ℝ)
    (hcont : ∀ a : ι, ContinuousOn (e a) (Set.Iic T))
    (hmono : ∀ a : ι, MonotoneOn (e a) (Set.Iic T))
    (s : ℝ≥0) (hs : s ≤ T) (C : ℝ)
    (hfinite : Set.Finite {a : ι | e a 0 ≤ C})
    (havoid : ∀ a : ι, e a s ≠ C) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ≥0, t ≤ T → dist t s < δ →
        {a : ι | e a t < C} = {a : ι | e a s < C} := by
  classical
  have hev : ∀ᶠ t in nhdsWithin s (Set.Iic T),
      ∀ a ∈ hfinite.toFinset, (e a t < C ↔ e a s < C) := by
    rw [Filter.eventually_all_finset]
    intro a _
    rcases lt_or_gt_of_ne (havoid a) with h | h
    · filter_upwards [(hcont a s hs).eventually_lt_const h] with t ht
      exact ⟨fun _ => h, fun _ => ht⟩
    · filter_upwards [(hcont a s hs).eventually_const_lt h] with t ht
      exact ⟨fun h' => absurd h' (not_lt.2 ht.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  obtain ⟨δ, hδ, hP⟩ := LLFPB5_aux_E5P7_delta hev
  refine ⟨δ, hδ, fun t htT hd => ?_⟩
  ext a
  by_cases haF : a ∈ hfinite.toFinset
  · exact hP t htT hd a haF
  · have h0 : C < e a 0 := by
      by_contra hle
      exact haF (hfinite.mem_toFinset.2 (not_lt.1 hle))
    have h1 : e a 0 ≤ e a t := hmono a (by simp) htT (by simp)
    have h2 : e a 0 ≤ e a s := hmono a (by simp) hs (by simp)
    show e a t < C ↔ e a s < C
    constructor <;> intro h <;> linarith

-- B4-0013-328
noncomputable def LLFPB4_B5_remainingEnergy {q b : ℕ}
    (a : Fin q → ℝ) (c : Fin b → ℝ) (j : Fin (q - b)) : ℝ :=
  ((((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ)).sort (· ≤ ·)).getD j.val 0)

-- AUX-BEGIN LLFPB4_B5_remainingEnergy_enumerates
theorem LLFPB5_aux_E5P8_sort_length {q b : ℕ} (a : Fin q → ℝ) (c : Fin b → ℝ)
    (hc : (List.ofFn c : Multiset ℝ) ≤ (List.ofFn a : Multiset ℝ)) :
    ((((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ)).sort (· ≤ ·))).length = q - b := by
  classical
  rw [Multiset.length_sort, Multiset.card_sub hc]
  simp

theorem LLFPB5_aux_E5P8_ofFn_remaining {q b : ℕ} (a : Fin q → ℝ) (c : Fin b → ℝ)
    (hc : (List.ofFn c : Multiset ℝ) ≤ (List.ofFn a : Multiset ℝ)) :
    List.ofFn (LLFPB4_B5_remainingEnergy a c) =
      (((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ)).sort (· ≤ ·)) := by
  classical
  have hlen := LLFPB5_aux_E5P8_sort_length a c hc
  apply List.ext_getElem (by rw [List.length_ofFn, hlen])
  intro i h1 h2
  rw [List.getElem_ofFn]
  unfold LLFPB4_B5_remainingEnergy
  exact List.getD_eq_getElem _ _ h2
-- AUX-END
theorem LLFPB4_B5_remainingEnergy_enumerates {q b : ℕ}
    (a : Fin q → ℝ) (c : Fin b → ℝ)
    (hc : (List.ofFn c : Multiset ℝ) ≤ (List.ofFn a : Multiset ℝ)) :
    (List.ofFn (LLFPB4_B5_remainingEnergy a c) : Multiset ℝ) =
      (List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ) := by
  classical
  rw [LLFPB5_aux_E5P8_ofFn_remaining a c hc]
  exact Multiset.sort_eq _ _

theorem LLFPB4_B5_remainingEnergy_monotone {q b : ℕ}
    (a : Fin q → ℝ) (c : Fin b → ℝ)
    (hc : (List.ofFn c : Multiset ℝ) ≤ (List.ofFn a : Multiset ℝ)) :
    Monotone (LLFPB4_B5_remainingEnergy a c) := by
  classical
  have hlen := LLFPB5_aux_E5P8_sort_length a c hc
  have hpw := List.pairwise_iff_getElem.1
    (Multiset.pairwise_sort (((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ))) (· ≤ ·))
  intro j k hjk
  have hj : j.val < ((((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ)).sort (· ≤ ·))).length := by
    rw [hlen]; exact j.2
  have hk : k.val < ((((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ)).sort (· ≤ ·))).length := by
    rw [hlen]; exact k.2
  unfold LLFPB4_B5_remainingEnergy
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
  rcases eq_or_lt_of_le hjk with h | h
  · subst h; exact le_rfl
  · exact hpw j.val k.val hj hk h

-- AUX-BEGIN LLFPB4_B5_remainingEnergy_continuous
theorem LLFPB5_aux_E5P8_sorted_lt_iff (x : ℝ) :
    ∀ (L : List ℝ), L.Pairwise (· ≤ ·) → ∀ (j : ℕ) (hj : j < L.length),
      (L[j] < x ↔ j < L.countP (fun y => decide (y < x))) := by
  intro L
  induction L with
  | nil => intro _ j hj; simp at hj
  | cons h t ih =>
    intro hs j hj
    rw [List.pairwise_cons] at hs
    by_cases hhx : h < x
    · rw [List.countP_cons_of_pos (by simpa using hhx)]
      cases j with
      | zero => simp [hhx]
      | succ j' =>
        have hj' : j' < t.length := by simpa using hj
        simp only [List.getElem_cons_succ]
        rw [ih hs.2 j' hj']
        omega
    · have hall : ∀ y ∈ t, x ≤ y := fun y hy => le_trans (not_lt.1 hhx) (hs.1 y hy)
      have hcnt : t.countP (fun y => decide (y < x)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        simpa using hall y hy
      rw [List.countP_cons_of_neg (by simpa using hhx), hcnt]
      simp only [Nat.not_lt_zero, iff_false, not_lt]
      cases j with
      | zero => simpa using not_lt.1 hhx
      | succ j' =>
        have hj' : j' < t.length := by simpa using hj
        simpa using hall _ (List.getElem_mem hj')
theorem LLFPB5_aux_E5P8_card_filter_ofFn {q : ℕ} (a : Fin q → ℝ) (x : ℝ) :
    Multiset.card (Multiset.filter (fun y => y < x) (↑(List.ofFn a) : Multiset ℝ)) =
      (Finset.univ.filter (fun i : Fin q => a i < x)).card := by
  classical
  have h : (↑(List.ofFn a) : Multiset ℝ) = Finset.univ.val.map a := (Fin.univ_val_map a).symm
  rw [h, Multiset.filter_map, Multiset.card_map]
  rfl

theorem LLFPB5_aux_E5P8_rem_lt_iff {q b : ℕ} (a : Fin q → ℝ) (c : Fin b → ℝ)
    (hc : (List.ofFn c : Multiset ℝ) ≤ (List.ofFn a : Multiset ℝ)) (j : Fin (q - b)) (x : ℝ) :
    LLFPB4_B5_remainingEnergy a c j < x ↔
      j.val < (Finset.univ.filter (fun i : Fin q => a i < x)).card -
        (Finset.univ.filter (fun i : Fin b => c i < x)).card := by
  classical
  have hlen := LLFPB5_aux_E5P8_sort_length a c hc
  have hj : j.val < ((((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ)).sort (· ≤ ·))).length := by
    rw [hlen]; exact j.2
  unfold LLFPB4_B5_remainingEnergy
  rw [List.getD_eq_getElem _ _ hj,
    LLFPB5_aux_E5P8_sorted_lt_iff x _ (Multiset.pairwise_sort _ _) j.val hj]
  have hcnt : (((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ)).sort (· ≤ ·)).countP
        (fun y => decide (y < x)) =
      Multiset.card (Multiset.filter (fun y => y < x)
        ((List.ofFn a : Multiset ℝ) - (List.ofFn c : Multiset ℝ))) := by
    rw [← Multiset.coe_countP, Multiset.sort_eq, Multiset.countP_eq_card_filter]
  rw [hcnt, LLFPB4_B5_filter_submultiset_card _ _ hc, LLFPB5_aux_E5P8_card_filter_ofFn,
    LLFPB5_aux_E5P8_card_filter_ofFn]
-- AUX-END
theorem LLFPB4_B5_remainingEnergy_continuous
    {X : Type*} [TopologicalSpace X] {q b : ℕ} (S : Set X)
    (a : X → Fin q → ℝ) (c : X → Fin b → ℝ)
    (ha : ∀ i, ContinuousOn (fun t => a t i) S)
    (hc : ∀ i, ContinuousOn (fun t => c t i) S)
    (hsub : ∀ t ∈ S,
      (List.ofFn (c t) : Multiset ℝ) ≤ (List.ofFn (a t) : Multiset ℝ))
    (j : Fin (q - b)) :
    ContinuousOn (fun t => LLFPB4_B5_remainingEnergy (a t) (c t) j) S := by
  classical
  intro s hs
  have hAfin : (Set.range (a s)).Finite := Set.finite_range _
  have hCsub : ∀ i, c s i ∈ Set.range (a s) := by
    intro i
    have h1 : c s i ∈ (List.ofFn (c s) : Multiset ℝ) := by
      rw [Multiset.mem_coe, List.mem_ofFn]; exact ⟨i, rfl⟩
    have h2 := Multiset.mem_of_le (hsub s hs) h1
    rw [Multiset.mem_coe, List.mem_ofFn] at h2
    exact h2
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set m : X → ℝ := fun t => LLFPB4_B5_remainingEnergy (a t) (c t) j with hm
  have hev : ∀ x, x ∉ Set.range (a s) → ∀ᶠ t in nhdsWithin s S, (m t < x ↔ m s < x) := by
    intro x hx
    have hxa : ∀ i, a s i ≠ x := fun i h => hx ⟨i, h⟩
    have hxc : ∀ i, c s i ≠ x := fun i h => hx (h ▸ hCsub i)
    have hA : ∀ᶠ t in nhdsWithin s S, ∀ i, (a t i < x ↔ a s i < x) := by
      rw [Filter.eventually_all]
      intro i
      rcases lt_or_gt_of_ne (hxa i) with h | h
      · filter_upwards [(ha i s hs).eventually_lt_const h] with t ht
        exact ⟨fun _ => h, fun _ => ht⟩
      · filter_upwards [(ha i s hs).eventually_const_lt h] with t ht
        exact ⟨fun h' => absurd h' (not_lt.2 ht.le), fun h' => absurd h' (not_lt.2 h.le)⟩
    have hC : ∀ᶠ t in nhdsWithin s S, ∀ i, (c t i < x ↔ c s i < x) := by
      rw [Filter.eventually_all]
      intro i
      rcases lt_or_gt_of_ne (hxc i) with h | h
      · filter_upwards [(hc i s hs).eventually_lt_const h] with t ht
        exact ⟨fun _ => h, fun _ => ht⟩
      · filter_upwards [(hc i s hs).eventually_const_lt h] with t ht
        exact ⟨fun h' => absurd h' (not_lt.2 ht.le), fun h' => absurd h' (not_lt.2 h.le)⟩
    filter_upwards [hA, hC, self_mem_nhdsWithin] with t hAt hCt ht
    show LLFPB4_B5_remainingEnergy (a t) (c t) j < x ↔ LLFPB4_B5_remainingEnergy (a s) (c s) j < x
    rw [LLFPB5_aux_E5P8_rem_lt_iff _ _ (hsub t ht), LLFPB5_aux_E5P8_rem_lt_iff _ _ (hsub s hs)]
    have e1 : Finset.univ.filter (fun i : Fin q => a t i < x) =
        Finset.univ.filter (fun i : Fin q => a s i < x) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hAt i
    have e2 : Finset.univ.filter (fun i : Fin b => c t i < x) =
        Finset.univ.filter (fun i : Fin b => c s i < x) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hCt i
    rw [e1, e2]
  obtain ⟨x1, hx1, hx1n⟩ := (Set.Ioo_infinite (show m s - ε < m s by linarith)).exists_notMem_finset
    hAfin.toFinset
  obtain ⟨x2, hx2, hx2n⟩ := (Set.Ioo_infinite (show m s < m s + ε by linarith)).exists_notMem_finset
    hAfin.toFinset
  have hx1' : x1 ∉ Set.range (a s) := fun h => hx1n (hAfin.mem_toFinset.2 h)
  have hx2' : x2 ∉ Set.range (a s) := fun h => hx2n (hAfin.mem_toFinset.2 h)
  filter_upwards [hev x1 hx1', hev x2 hx2'] with t h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : ¬ m t < x1 := by rw [h1]; exact not_lt.2 hx1.2.le
    linarith [not_lt.1 this, hx1.1]
  · have : m t < x2 := h2.2 hx2.1
    linarith [hx2.2]

-- B4-0013-329
def LLFPB4_B5_boundedEigenvectors
    (R : ℝ≥0 → H →L[ℂ] H) (T : ℝ≥0) (E : ℝ) : Set H :=
  {v | ‖v‖ = 1 ∧ ∃ t : ℝ≥0, t ≤ T ∧ ∃ e : ℝ,
    0 ≤ e ∧ e ≤ E ∧ R t v = ((1 + (e : ℂ))⁻¹) • v}

theorem LLFPB4_B5_bounded_eigenvectors_precompact
    (T : ℝ≥0) (R : ℝ≥0 → H →L[ℂ] H)
    (hR : ContinuousOn R (Set.Iic T))
    (hc : ∀ t ≤ T, IsCompactOperator (R t)) (E : ℝ) :
    IsCompact (closure (LLFPB4_B5_boundedEigenvectors R T E)) := by
  have hIic : IsCompact (Set.Iic T) := by
    have hI : Set.Iic T = Set.Icc (0 : ℝ≥0) T := by ext x; simp
    rw [hI]; exact isCompact_Icc
  have hcomp := LLFPB4_B5_collectively_precompact (Set.Iic T) hIic R hR
    (fun t ht => hc t ht) (|E| + 1) (by positivity)
  refine hcomp.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro v ⟨hv1, t, htT, e, he0, heE, hev⟩
  have hne : (1 + (e : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + e := by linarith
    exact_mod_cast this.ne'
  refine ⟨t, htT, (1 + (e : ℂ)) • v, ?_, ?_⟩
  · rw [norm_smul, hv1, mul_one]
    have : (1 + (e : ℂ)) = ((1 + e : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have := le_abs_self E
    linarith
  · rw [map_smul, hev, smul_inv_smul₀ hne]

-- B4-0013-330
-- NEW (name proposed)
def LLFPB4_B5_missing {ι : Type*}
    (R : ℝ≥0 → H →L[ℂ] H) (u : ι → ℝ≥0 → H) (E : ℝ) (t : ℝ≥0) : Prop :=
  ∃ e : ℝ, 0 ≤ e ∧ e ≤ E ∧
    ∃ v : H, ‖v‖ = 1 ∧ R t v = ((1 + (e : ℂ))⁻¹) • v ∧
      ∀ a : ι, inner ℂ (u a t) v = 0

-- NEW (name proposed)
theorem LLFPB4_B5_missing_times_closed
    {ι : Type*} (T : ℝ≥0) (R : ℝ≥0 → H →L[ℂ] H)
    (u : ι → ℝ≥0 → H) (E : ℝ)
    (hR : ContinuousOn R (Set.Iic T))
    (hu : ∀ a : ι, ContinuousOn (u a) (Set.Iic T))
    (hcompact : IsCompact (closure (LLFPB4_B5_boundedEigenvectors R T E))) :
    IsClosed {t : ℝ≥0 | t ≤ T ∧ LLFPB4_B5_missing R u E t} := by
  classical
  refine IsSeqClosed.isClosed ?_
  intro tn t htn htlim
  have hdata : ∀ n, ∃ (e : ℝ) (v : H), 0 ≤ e ∧ e ≤ E ∧ ‖v‖ = 1 ∧
      R (tn n) v = ((1 + (e : ℂ))⁻¹) • v ∧ ∀ a, inner ℂ (u a (tn n)) v = 0 := by
    intro n
    obtain ⟨e, he0, heE, v, hv1, hev, hort⟩ := (htn n).2
    exact ⟨e, v, he0, heE, hv1, hev, hort⟩
  choose en vn hen0 henE hvn hevn hortho using hdata
  have hvK : ∀ n, vn n ∈ closure (LLFPB4_B5_boundedEigenvectors R T E) := fun n =>
    subset_closure ⟨hvn n, tn n, (htn n).1, en n, hen0 n, henE n, hevn n⟩
  have hcompact2 : IsCompact (closure (LLFPB4_B5_boundedEigenvectors R T E) ×ˢ Set.Icc 0 E) :=
    hcompact.prod isCompact_Icc
  obtain ⟨⟨v, e⟩, hmem, φ, hφ, hlim⟩ := hcompact2.tendsto_subseq
    (x := fun n => (vn n, en n)) (fun n => ⟨hvK n, hen0 n, henE n⟩)
  have hv : Filter.Tendsto (fun n => vn (φ n)) Filter.atTop (nhds v) :=
    (continuous_fst.tendsto _).comp hlim
  have he : Filter.Tendsto (fun n => en (φ n)) Filter.atTop (nhds e) :=
    (continuous_snd.tendsto _).comp hlim
  have htφ : Filter.Tendsto (fun n => tn (φ n)) Filter.atTop (nhds t) :=
    htlim.comp hφ.tendsto_atTop
  have htT : t ≤ T := le_of_tendsto' htφ fun n => (htn (φ n)).1
  have hwithin : Filter.Tendsto (fun n => tn (φ n)) Filter.atTop (nhdsWithin t (Set.Iic T)) :=
    tendsto_nhdsWithin_iff.2 ⟨htφ, Filter.Eventually.of_forall fun n => (htn (φ n)).1⟩
  have he0 : 0 ≤ e := hmem.2.1
  have heE : e ≤ E := hmem.2.2
  have hv1 : ‖v‖ = 1 := by
    have h1 : Filter.Tendsto (fun n => ‖vn (φ n)‖) Filter.atTop (nhds ‖v‖) :=
      (continuous_norm.tendsto v).comp hv
    have h2 : Filter.Tendsto (fun n => ‖vn (φ n)‖) Filter.atTop (nhds 1) := by
      simp [hvn]
    exact tendsto_nhds_unique h1 h2
  have hne : (1 + (e : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + e := by linarith
    exact_mod_cast this.ne'
  have heig : R t v = ((1 + (e : ℂ))⁻¹) • v := by
    have hRt : Filter.Tendsto R (nhdsWithin t (Set.Iic T)) (nhds (R t)) := hR t htT
    have h0 : Filter.Tendsto (fun n => R (tn (φ n))) Filter.atTop (nhds (R t)) := hRt.comp hwithin
    have h1 : Filter.Tendsto (fun n => R (tn (φ n)) (vn (φ n))) Filter.atTop (nhds (R t v)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto (R t, v) |>.comp (h0.prodMk_nhds hv)
    have h2 : Filter.Tendsto (fun n => ((1 + (en (φ n) : ℂ))⁻¹) • vn (φ n)) Filter.atTop
        (nhds (((1 + (e : ℂ))⁻¹) • v)) := by
      have h3 : Filter.Tendsto (fun n => (1 + (en (φ n) : ℂ))) Filter.atTop (nhds (1 + (e : ℂ))) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto e).comp he)
      exact (h3.inv₀ hne).smul hv
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [hevn (φ n)]
  have hort : ∀ a, inner ℂ (u a t) v = 0 := by
    intro a
    have hut : Filter.Tendsto (u a) (nhdsWithin t (Set.Iic T)) (nhds (u a t)) := hu a t htT
    have h1 : Filter.Tendsto (fun n => inner ℂ (u a (tn (φ n))) (vn (φ n))) Filter.atTop
        (nhds (inner ℂ (u a t) v)) := by
      have h0 : Filter.Tendsto (fun n => u a (tn (φ n))) Filter.atTop (nhds (u a t)) :=
        hut.comp hwithin
      exact h0.inner hv
    have h2 : Filter.Tendsto (fun n => inner ℂ (u a (tn (φ n))) (vn (φ n))) Filter.atTop (nhds 0) := by
      simp [hortho]
    exact tendsto_nhds_unique h1 h2
  exact ⟨htT, e, he0, heE, v, hv1, heig, hort⟩

-- B4-0013-331
-- NEW (name proposed)
theorem LLFPB4_B5_no_first_missing_time
    (T : ℝ≥0) (Z : Set ℝ≥0) (hclosed : IsClosed Z)
    (hbound : Z ⊆ Set.Iic T) (hzero : (0 : ℝ≥0) ∉ Z) (E : ℝ)
    (hbranch : ∀ s : ℝ≥0, s ∈ Z → 0 < s →
      ∃ a : ℝ≥0, a < s ∧ ∃ g : ℝ≥0 → ℝ,
        MonotoneOn g (Set.Icc a s) ∧ g s ≤ E ∧
          ∀ t : ℝ≥0, t ∈ Set.Icc a s → g t ≤ E → t ∈ Z) :
    Z = ∅ := by
  by_contra hne
  have hne' : Z.Nonempty := Set.nonempty_iff_ne_empty.2 hne
  have hbdd : BddBelow Z := ⟨0, fun _ _ => bot_le⟩
  have hsZ : sInf Z ∈ Z := hclosed.csInf_mem hne' hbdd
  have hs0 : 0 < sInf Z := pos_iff_ne_zero.2 (fun h => hzero (h ▸ hsZ))
  obtain ⟨a, has, g, hgm, hgs, hZ⟩ := hbranch (sInf Z) hsZ hs0
  have hmem : a ∈ Set.Icc a (sInf Z) := ⟨le_rfl, has.le⟩
  have hsmem : sInf Z ∈ Set.Icc a (sInf Z) := ⟨has.le, le_rfl⟩
  have haZ : a ∈ Z := hZ a hmem ((hgm hmem hsmem has.le).trans hgs)
  exact absurd has (not_lt.2 (csInf_le hbdd haZ))

end LiebLiniger.FixedPeriod.Quantum
