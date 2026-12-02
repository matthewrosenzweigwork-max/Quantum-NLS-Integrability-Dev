/-
Batch005 E5 (completeness) statement skeleton, Part 1 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-354, 0013-355, 0013-356, 0013-357, 0013-370, 0013-379, 0013-380.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P1_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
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

-- B4-0013-354
theorem LLFPB4_B5_countable_positive_weights
    {ι : Type*} (w : ι → ℝ) (hp : ∀ i, 0 < w i)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {i | δ ≤ w i}) :
    Countable ι := by
  have hc : (Set.univ : Set ι).Countable := by
    have hsub : (Set.univ : Set ι) ⊆ ⋃ n : ℕ, {i | (1 : ℝ) / ((n : ℝ) + 1) ≤ w i} := by
      intro i _
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hp i)
      exact Set.mem_iUnion.2 ⟨n, hn.le⟩
    exact (Set.countable_iUnion fun n => (hf _ (by positivity)).countable).mono hsub
  exact Set.countable_univ_iff.mp hc

-- B4-0013-355
def LLFPB4_B5_precedes (w : ℕ → ℝ) (a b : ℕ) : Prop :=
  w b < w a ∨ (w a = w b ∧ a < b)

noncomputable def LLFPB4_B5_weightRank (w : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.card {m : ℕ // LLFPB4_B5_precedes w m n}

theorem LLFPB4_B5_predecessors_finite
    (w : ℕ → ℝ) (hp : ∀ n, 0 < w n)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {n | δ ≤ w n}) (n : ℕ) :
    Set.Finite {m | LLFPB4_B5_precedes w m n} := by
  have h1 := hf (w n) (hp n)
  refine (h1.union (Set.finite_Iio n)).subset ?_
  intro m hm
  rcases hm with h | ⟨_, h2⟩
  · exact Or.inl (le_of_lt h)
  · exact Or.inr h2

-- AUX-BEGIN LLFPB4_B5_rank_lt_iff
theorem LLFPB5_aux_E5P1_precedes_trans (w : ℕ → ℝ) {a b c : ℕ}
    (h1 : LLFPB4_B5_precedes w a b) (h2 : LLFPB4_B5_precedes w b c) :
    LLFPB4_B5_precedes w a c := by
  unfold LLFPB4_B5_precedes at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (by rw [← h2]; exact h1)
  · exact Or.inl (by rw [h1]; exact h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

theorem LLFPB5_aux_E5P1_precedes_irrefl (w : ℕ → ℝ) (a : ℕ) :
    ¬ LLFPB4_B5_precedes w a a := by
  unfold LLFPB4_B5_precedes
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem LLFPB5_aux_E5P1_precedes_total (w : ℕ → ℝ) {a b : ℕ} (hab : a ≠ b) :
    LLFPB4_B5_precedes w a b ∨ LLFPB4_B5_precedes w b a := by
  unfold LLFPB4_B5_precedes
  rcases lt_trichotomy (w a) (w b) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases lt_or_gt_of_ne hab with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inl (Or.inl h)

theorem LLFPB5_aux_E5P1_rank_eq_ncard (w : ℕ → ℝ) (n : ℕ) :
    LLFPB4_B5_weightRank w n = Set.ncard {m | LLFPB4_B5_precedes w m n} :=
  Nat.card_coe_set_eq _
-- AUX-END
theorem LLFPB4_B5_rank_lt_iff
    (w : ℕ → ℝ) (hp : ∀ n, 0 < w n)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {n | δ ≤ w n}) (a b : ℕ) :
    LLFPB4_B5_weightRank w a < LLFPB4_B5_weightRank w b ↔
      LLFPB4_B5_precedes w a b := by
  rw [LLFPB5_aux_E5P1_rank_eq_ncard, LLFPB5_aux_E5P1_rank_eq_ncard]
  constructor
  · intro h
    by_contra hnp
    rcases eq_or_ne a b with rfl | hne
    · exact lt_irrefl _ h
    · have hba : LLFPB4_B5_precedes w b a :=
        (LLFPB5_aux_E5P1_precedes_total w hne).resolve_left hnp
      have hsub : {m | LLFPB4_B5_precedes w m b} ⊆ {m | LLFPB4_B5_precedes w m a} :=
        fun m hm => LLFPB5_aux_E5P1_precedes_trans w hm hba
      exact absurd h (not_lt.2 (Set.ncard_le_ncard hsub
        (LLFPB4_B5_predecessors_finite w hp hf a)))
  · intro h
    have hsub : {m | LLFPB4_B5_precedes w m a} ⊂ {m | LLFPB4_B5_precedes w m b} := by
      refine ⟨fun m hm => LLFPB5_aux_E5P1_precedes_trans w hm h, fun hsup => ?_⟩
      exact LLFPB5_aux_E5P1_precedes_irrefl w a (hsup h)
    exact Set.ncard_lt_ncard hsub (LLFPB4_B5_predecessors_finite w hp hf b)

-- B4-0013-356
theorem LLFPB4_B5_weightRank_bijective
    (w : ℕ → ℝ) (hp : ∀ n, 0 < w n)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {n | δ ≤ w n}) :
    Function.Bijective (LLFPB4_B5_weightRank w) := by
  have hinj : Function.Injective (LLFPB4_B5_weightRank w) := by
    intro a b hab
    by_contra hne
    rcases LLFPB5_aux_E5P1_precedes_total w hne with h | h
    · exact absurd hab (ne_of_lt ((LLFPB4_B5_rank_lt_iff w hp hf a b).2 h))
    · exact absurd hab (ne_of_gt ((LLFPB4_B5_rank_lt_iff w hp hf b a).2 h))
  refine ⟨hinj, fun k => ?_⟩
  -- the set of n with rank n < k is finite, so some n has rank n ≥ k
  classical
  have hfin : (LLFPB4_B5_weightRank w ⁻¹' Set.Iio k).Finite :=
    (Set.finite_Iio k).preimage hinj.injOn
  obtain ⟨n0, hn0⟩ := hfin.infinite_compl.nonempty
  have hex : ∃ r, k ≤ r ∧ ∃ n, LLFPB4_B5_weightRank w n = r :=
    ⟨LLFPB4_B5_weightRank w n0, by simpa using hn0, n0, rfl⟩
  obtain ⟨hkr, n, hn⟩ := Nat.find_spec hex
  have hmin : ∀ m, k ≤ LLFPB4_B5_weightRank w m → Nat.find hex ≤ LLFPB4_B5_weightRank w m :=
    fun m hm => Nat.find_min' hex ⟨hm, m, rfl⟩
  refine ⟨n, ?_⟩
  -- all predecessors of n have rank < k, and rank is injective on them, so rank n ≤ k
  have hS : {m | LLFPB4_B5_precedes w m n}.Finite := LLFPB4_B5_predecessors_finite w hp hf n
  have hlt : ∀ m ∈ hS.toFinset, LLFPB4_B5_weightRank w m ∈ Finset.range k := by
    intro m hm
    have hpm : LLFPB4_B5_precedes w m n := by simpa using hm
    have h1 : LLFPB4_B5_weightRank w m < LLFPB4_B5_weightRank w n :=
      (LLFPB4_B5_rank_lt_iff w hp hf m n).2 hpm
    rw [Finset.mem_range]
    by_contra hge
    have := hmin m (not_lt.1 hge)
    omega
  have hcard : hS.toFinset.card ≤ k := by
    have := Finset.card_le_card_of_injOn (LLFPB4_B5_weightRank w) hlt
      (fun a _ b _ h => hinj h)
    simpa using this
  have hrank : LLFPB4_B5_weightRank w n = hS.toFinset.card := by
    rw [LLFPB5_aux_E5P1_rank_eq_ncard, Set.ncard_eq_toFinset_card _ hS]
  omega

-- B4-0013-357
noncomputable def LLFPB4_B5_rankPermutation
    (w : ℕ → ℝ) (hp : ∀ n, 0 < w n)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {n | δ ≤ w n}) : ℕ ≃ ℕ :=
  (Equiv.ofBijective (LLFPB4_B5_weightRank w)
    (LLFPB4_B5_weightRank_bijective w hp hf)).symm

theorem LLFPB4_B5_rankPermutation_inverse
    (w : ℕ → ℝ) (hp : ∀ n, 0 < w n)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {n | δ ≤ w n}) (n : ℕ) :
    LLFPB4_B5_weightRank w (LLFPB4_B5_rankPermutation w hp hf n) = n ∧
      LLFPB4_B5_rankPermutation w hp hf (LLFPB4_B5_weightRank w n) = n := by
  unfold LLFPB4_B5_rankPermutation
  exact ⟨Equiv.apply_symm_apply (Equiv.ofBijective (LLFPB4_B5_weightRank w)
      (LLFPB4_B5_weightRank_bijective w hp hf)) n,
    Equiv.symm_apply_apply (Equiv.ofBijective (LLFPB4_B5_weightRank w)
      (LLFPB4_B5_weightRank_bijective w hp hf)) n⟩

theorem LLFPB4_B5_rankPermutation_antitone
    (w : ℕ → ℝ) (hp : ∀ n, 0 < w n)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {n | δ ≤ w n}) :
    Antitone (fun n => w (LLFPB4_B5_rankPermutation w hp hf n)) := by
  intro n n' hnn'
  rcases eq_or_lt_of_le hnn' with rfl | hlt
  · exact le_refl _
  · have h1 := (LLFPB4_B5_rankPermutation_inverse w hp hf n).1
    have h2 := (LLFPB4_B5_rankPermutation_inverse w hp hf n').1
    have h3 : LLFPB4_B5_weightRank w (LLFPB4_B5_rankPermutation w hp hf n) <
        LLFPB4_B5_weightRank w (LLFPB4_B5_rankPermutation w hp hf n') := by
      rw [h1, h2]; exact hlt
    have h4 := (LLFPB4_B5_rank_lt_iff w hp hf _ _).1 h3
    unfold LLFPB4_B5_precedes at h4
    rcases h4 with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h.symm

theorem LLFPB4_B5_rankPermutation_tendsto_zero
    (w : ℕ → ℝ) (hp : ∀ n, 0 < w n)
    (hf : ∀ δ : ℝ, 0 < δ → Set.Finite {n | δ ≤ w n}) :
    Filter.Tendsto (fun n => w (LLFPB4_B5_rankPermutation w hp hf n))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : (⇑(LLFPB4_B5_rankPermutation w hp hf) ⁻¹' {m | ε ≤ w m}).Finite :=
    (hf ε hε).preimage (LLFPB4_B5_rankPermutation w hp hf).injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnot : n ∉ ⇑(LLFPB4_B5_rankPermutation w hp hf) ⁻¹' {m | ε ≤ w m} := fun h => by
    have := hN h
    omega
  have hlt : ¬ ε ≤ w (LLFPB4_B5_rankPermutation w hp hf n) := hnot
  rw [Real.dist_eq, sub_zero, abs_of_pos (hp _)]
  exact not_le.1 hlt

-- B4-0013-370
theorem LLFPB4_B5_sorted_cluster_alignment
    {n r : ℕ} (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (lo hi : Fin r → ℝ)
    (hsep : ∀ i j, i < j → hi i < lo j)
    (ca cb : Fin n → Fin r)
    (hca : ∀ i, lo (ca i) < a i ∧ a i < hi (ca i))
    (hcb : ∀ i, lo (cb i) < b i ∧ b i < hi (cb i))
    (hcount : ∀ k : Fin r,
      (Finset.univ.filter (fun i => ca i = k)).card =
        (Finset.univ.filter (fun i => cb i = k)).card) :
    ca = cb := by
  have hmono : ∀ (a : Fin n → ℝ) (c : Fin n → Fin r), Monotone a →
      (∀ i, lo (c i) < a i ∧ a i < hi (c i)) → Monotone c := by
    intro a c ha hc i j hij
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hsep _ _ hlt
    have h2 := ha hij
    have h3 := (hc j).2
    have h4 := (hc i).1
    linarith
  have hca' := hmono a ca ha hca
  have hcb' := hmono b cb hb hcb
  have hcardle : ∀ k : Fin r,
      (Finset.univ.filter fun i => ca i ≤ k).card = (Finset.univ.filter fun i => cb i ≤ k).card := by
    intro k
    have key : ∀ c : Fin n → Fin r, (Finset.univ.filter fun i => c i ≤ k).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ k),
          (Finset.univ.filter fun i => c i = j).card := by
      intro c
      rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ.filter (fun j : Fin r => j ≤ k))
        (fun i hi => by simpa using (Finset.mem_filter.1 hi).2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := (Finset.mem_filter.1 hj).2
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hjk, h⟩⟩
    rw [key ca, key cb]
    exact Finset.sum_congr rfl fun j _ => hcount j
  have heqset : ∀ k : Fin r,
      (Finset.univ.filter fun i => ca i ≤ k) = Finset.univ.filter fun i => cb i ≤ k := by
    intro k
    by_cases hAB : (Finset.univ.filter fun i => ca i ≤ k) ⊆ Finset.univ.filter fun i => cb i ≤ k
    · exact Finset.eq_of_subset_of_card_le hAB (hcardle k).ge
    · have hBA : (Finset.univ.filter fun i => cb i ≤ k) ⊆ Finset.univ.filter fun i => ca i ≤ k := by
        intro y hy
        by_contra hyA
        obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.1 hAB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB hy hyA
        rcases le_total x y with hxy | hxy
        · exact hxB ((hcb' hxy).trans hy)
        · exact hyA ((hca' hxy).trans hxA)
      exact (Finset.eq_of_subset_of_card_le hBA (hcardle k).le).symm
  funext i
  apply le_antisymm
  · have := (Finset.ext_iff.1 (heqset (cb i)) i).2
    simpa using this
  · have := (Finset.ext_iff.1 (heqset (ca i)) i).1
    simpa using this

-- B4-0013-379
theorem LLFPB4_B5_finite_common_neighborhood
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (S : Set X) (s : X) (f : Fin n → X → ℝ)
    (hf : ∀ i, ContinuousWithinAt (f i) S s)
    (U : Fin n → Set ℝ) (hU : ∀ i, U i ∈ nhds (f i s)) :
    {t : X | ∀ i, f i t ∈ U i} ∈ nhdsWithin s S := by
  exact Filter.eventually_all.2 fun i => (hf i).eventually_mem (hU i)

-- B4-0013-380
theorem LLFPB4_B5_finite_disjoint_intervals
    {r : ℕ} (c : Fin r → ℝ) (hc : StrictMono c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∀ i j : Fin r, i < j → c i + δ < c j - δ := by
  have hd : ∃ d : ℝ, 0 < d ∧ ∀ i j : Fin r, i < j → d ≤ c j - c i := by
    by_cases hne : (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : Fin r × Fin r => c p.2 - c p.1) hne
      refine ⟨c p.2 - c p.1, ?_, fun i j hij => hmin (i, j) (by simpa using hij)⟩
      have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
      have := hc hp'
      linarith
    · exact ⟨1, one_pos, fun i j hij => absurd ⟨(i, j), by simpa using hij⟩ hne⟩
  obtain ⟨d, hd0, hd⟩ := hd
  refine ⟨min (ε / 2) (d / 4), lt_min (by positivity) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), fun i j hij => ?_⟩
  have h1 := hd i j hij
  have h2 : min (ε / 2) (d / 4) ≤ d / 4 := min_le_right _ _
  linarith

end LiebLiniger.FixedPeriod.Quantum
