import NlsGge.Hierarchy.Positive.DerivativePlacements
import NlsGge.Hierarchy.Positive.JacobiIdentity
import Mathlib.Combinatorics.Enumerative.DyckWord

set_option autoImplicit false

namespace NlsGge.Hierarchy.Positive
namespace WordSymbol

/-- Nonnegative return paths with precisely 2k off-diagonal steps. -/
abbrev Paths (k : ℕ) := {p : DyckWord // p.semilength = k}

/-- Grade after r off-diagonal steps, in application order from the seed. -/
def grade {k : ℕ} (p : Paths k) (r : ℕ) : ℕ :=
  (p.val.toList.take r).count DyckStep.U - (p.val.toList.take r).count DyckStep.D

/-- Signed labels for the seed and 2k multiplication factors.
The last label is reserved for the exterior field in the pairing. -/
def innerFrequencies {k : ℕ} (r : Fin (2 * k + 2) → ℝ) (i : ℕ) : ℝ :=
  if hi : i < 2 * k + 2 then r ⟨i, hi⟩ else 0

/-- The actual differential word, paired with the exterior Fourier wave. -/
noncomputable def pairedWord {j k : ℕ} (r : Fin (2 * k + 2) → ℝ)
    (p : Paths k) (v : Fin (2 * j) → Option (Fin (2 * k))) (x : ℝ) : ℂ :=
  DerivativePlacement.planeWave (r (Fin.last (2 * k + 1))) x *
    DerivativePlacement.wordAction (grade p) (innerFrequencies r) v 0 x

/-- Absolute symbols retain the path, the raw placement word and all ordered labels. -/
noncomputable def absoluteSymbols (j k : ℕ) (r : Fin (2 * k + 2) → ℝ) : ℝ :=
  ∑ p : Paths k, ∑ v ∈ DerivativePlacement.words j k,
    |DerivativePlacement.multiplier (grade p) (innerFrequencies r) v|

/-- Signed ordered kernel, before symmetrizing independent polarized inputs. -/
noncomputable def orderedKernel (j k : ℕ) (r : Fin (2 * k + 2) → ℝ) : ℝ :=
  ∑ p : Paths k, ∑ v ∈ DerivativePlacement.words j k,
    DerivativePlacement.multiplier (grade p) (innerFrequencies r) v

end WordSymbol

namespace WordSymbol

open Finset

theorem path_length {k : ℕ} (p : Paths k) : p.val.toList.length = 2 * k := by
  rw [← p.val.two_mul_semilength_eq_length, p.property]

theorem grade_zero {k : ℕ} (p : Paths k) : grade p 0 = 0 := by
  simp only [grade, List.take_zero, List.count_nil, Nat.sub_self]

theorem grade_end {k : ℕ} (p : Paths k) : grade p (2 * k) = 0 := by
  rw [grade, ← path_length p, List.take_length, p.val.count_U_eq_count_D, Nat.sub_self]

theorem grade_step {k : ℕ} (p : Paths k) (r : ℕ) (hr : r < 2 * k) :
    grade p (r + 1) = grade p r + 1 ∨ grade p r = grade p (r + 1) + 1 := by
  have hrl : r < p.val.toList.length := by rw [path_length]; exact hr
  have hprev := p.val.count_D_le_count_U r
  have hnext := p.val.count_D_le_count_U (r + 1)
  simp only [grade]
  rw [List.take_succ_eq_append_getElem hrl] at hnext ⊢
  cases hs : p.val.toList[r] <;> simp [hs] at hnext ⊢ <;> omega

theorem card_paths_le (k : ℕ) : Fintype.card (Paths k) ≤ 4 ^ k := by
  change Fintype.card {p : DyckWord // p.semilength = k} ≤ 4 ^ k
  rw [DyckWord.card_dyckWord_semilength_eq_catalan, catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k)

/-- A momentum-zero subset has absolute frequency at most half the total variation. -/
theorem abs_sum_subset_le_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hm : ∑ i, r i = 0) (s : Finset ι) :
    |∑ i ∈ s, r i| ≤ (∑ i, |r i|) / 2 := by
  have hsum := s.sum_add_sum_compl r
  have habs := s.sum_add_sum_compl (fun i => |r i|)
  have h1 := abs_sum_le_sum_abs (s := s) (f := r)
  have h2 := abs_sum_le_sum_abs (s := sᶜ) (f := r)
  rw [hm] at hsum
  have he : ∑ i ∈ sᶜ, r i = -(∑ i ∈ s, r i) := by linarith only [hsum]
  rw [he, abs_neg] at h2
  linarith only [h1, h2, habs]

theorem suffixFrequency_eq_sum {k : ℕ} (r : Fin (2 * k + 2) → ℝ)
    (s : ℕ) (hs : s ≤ 2 * k) :
    DerivativePlacement.suffixFrequency (innerFrequencies r) s =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 2) => i.val ≤ s), r i := by
  classical
  unfold DerivativePlacement.suffixFrequency
  apply Finset.sum_bij (fun t ht => (⟨t, by have := Finset.mem_range.mp ht; omega⟩ : Fin (2*k+2)))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  · intro t ht t' ht' he
    exact congrArg Fin.val he
  · intro i hi
    have his := (Finset.mem_filter.mp hi).2
    exact ⟨i.val, Finset.mem_range.mpr (by omega), rfl⟩
  · intro t ht
    have htc : t < 2 * k + 2 := by have := Finset.mem_range.mp ht; omega
    simp [innerFrequencies, htc]

theorem suffixFrequency_le {k : ℕ} (r : Fin (2 * k + 2) → ℝ)
    (hm : ∑ i, r i = 0) (s : Fin (2 * k + 1)) :
    |DerivativePlacement.suffixFrequency (innerFrequencies r) s.val| ≤ (∑ i, |r i|) / 2 := by
  rw [suffixFrequency_eq_sum r s.val (by omega)]
  exact abs_sum_subset_le_half r hm _

theorem suffixFrequency_add_last {k : ℕ} (r : Fin (2 * k + 2) → ℝ)
    (hm : ∑ i, r i = 0) :
    DerivativePlacement.suffixFrequency (innerFrequencies r) (2 * k) +
      r (Fin.last (2 * k + 1)) = 0 := by
  have hs : DerivativePlacement.suffixFrequency (innerFrequencies r) (2 * k) =
      ∑ i : Fin (2 * k + 1), r i.castSucc := by
    rw [DerivativePlacement.suffixFrequency, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < 2 * k + 2 := by omega
    simp only [innerFrequencies, dite_eq_left hi]
    rfl
  rw [hs, ← Fin.sum_univ_castSucc]
  exact hm

theorem pairedWord_eq {j k : ℕ} (r : Fin (2 * k + 2) → ℝ)
    (hm : ∑ i, r i = 0) (p : Paths k)
    (v : Fin (2 * j) → Option (Fin (2 * k)))
    (hv : v ∈ DerivativePlacement.words j k) (x : ℝ) :
    pairedWord r p v x =
      (DerivativePlacement.multiplier (grade p) (innerFrequencies r) v : ℂ) := by
  rw [pairedWord, DerivativePlacement.wordAction_eq_multiplier j k (grade p)
    (innerFrequencies r) (grade_zero p) (grade_end p) (grade_step p) v hv x]
  have hz := suffixFrequency_add_last r hm
  calc
    _ = (DerivativePlacement.multiplier (grade p) (innerFrequencies r) v : ℂ) *
        (DerivativePlacement.planeWave (DerivativePlacement.suffixFrequency (innerFrequencies r) (2*k)) x *
          DerivativePlacement.planeWave (r (Fin.last (2*k+1))) x) := by ring
    _ = _ := by rw [← DerivativePlacement.planeWave_add, hz]; simp [DerivativePlacement.planeWave]

theorem absoluteSymbols_bound (j k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j)
    (r : Fin (2 * k + 2) → ℝ) (hm : ∑ i, r i = 0) :
    absoluteSymbols j k r ≤
      (16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * ((∑ i, |r i|) / 2) ^ (2 * j - 2 * k) := by
  have hP : 0 ≤ (∑ i, |r i|) / 2 := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hpath (p : Paths k) :
      (∑ v ∈ DerivativePlacement.words j k,
        |DerivativePlacement.multiplier (grade p) (innerFrequencies r) v|) ≤
        (4 : ℝ)^k * ((2*j-k).choose k : ℝ) * ((∑ i, |r i|)/2)^(2*j-2*k) := by
    have h := derivative_placement_identity j k hk hkj (grade p)
      (grade_zero p) (grade_end p) (grade_step p) (innerFrequencies r)
    have hb := (h.2.2.2 _ hP (suffixFrequency_le r hm)).1
    simpa only [show 2*j-2*k+k = 2*j-k by omega] using hb
  have hc : (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ)^k := by exact_mod_cast card_paths_le k
  calc
    absoluteSymbols j k r ≤
        ∑ _p : Paths k, (4 : ℝ)^k * ((2*j-k).choose k : ℝ) * ((∑ i, |r i|)/2)^(2*j-2*k) :=
      Finset.sum_le_sum fun p _ => hpath p
    _ = (Fintype.card (Paths k) : ℝ) *
        ((4 : ℝ)^k * ((2*j-k).choose k : ℝ) * ((∑ i, |r i|)/2)^(2*j-2*k)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (4 : ℝ)^k * ((4 : ℝ)^k * ((2*j-k).choose k : ℝ) * ((∑ i, |r i|)/2)^(2*j-2*k)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((4 : ℝ)^k * (4 : ℝ)^k) * ((2*j-k).choose k : ℝ) * ((∑ i, |r i|)/2)^(2*j-2*k) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

theorem abs_orderedKernel_le (j k : ℕ) (r : Fin (2*k+2) → ℝ) :
    |orderedKernel j k r| ≤ absoluteSymbols j k r := by
  exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => abs_sum_le_sum_abs _ _)

end WordSymbol

/-- Full finite polarized word majorant, including actual plane-wave word action. -/
theorem polarized_word_majorant
    (j k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j)
    (r : Fin (2 * k + 2) → ℝ) (hmomentum : ∑ i, r i = 0) :
    let P : ℝ := (∑ i, |r i|) / 2
    (∀ p : WordSymbol.Paths k, ∀ v ∈ DerivativePlacement.words j k, ∀ x : ℝ,
      WordSymbol.pairedWord r p v x =
        (DerivativePlacement.multiplier (WordSymbol.grade p)
          (WordSymbol.innerFrequencies r) v : ℂ)) ∧
    WordSymbol.absoluteSymbols j k r ≤
      (16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * P ^ (2 * j - 2 * k) ∧
    ∀ c : Equiv.Perm (Fin (2 * k + 2)) → ℝ,
      (∀ σ, 0 ≤ c σ) → (∑ σ, c σ) = 1 →
      |∑ σ, c σ * WordSymbol.orderedKernel j k (fun i => r (σ i))| ≤
        (16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * P ^ (2 * j - 2 * k) := by
  dsimp only
  refine ⟨fun p v hv x => WordSymbol.pairedWord_eq r hmomentum p v hv x,
    WordSymbol.absoluteSymbols_bound j k hk hkj r hmomentum, ?_⟩
  intro c hc hcsum
  have hσ (σ : Equiv.Perm (Fin (2*k+2))) :
      |WordSymbol.orderedKernel j k (fun i => r (σ i))| ≤
        (16 : ℝ)^k * ((2*j-k).choose k : ℝ) * ((∑ i, |r i|)/2)^(2*j-2*k) := by
    have hmσ : ∑ i, r (σ i) = 0 := by rw [Equiv.sum_comp σ, hmomentum]
    have habs : ∑ i, |r (σ i)| = ∑ i, |r i| := Equiv.sum_comp σ (fun i => |r i|)
    have h := (WordSymbol.abs_orderedKernel_le j k (fun i => r (σ i))).trans
      (WordSymbol.absoluteSymbols_bound j k hk hkj _ hmσ)
    rwa [habs] at h
  calc
    _ ≤ ∑ σ, |c σ * WordSymbol.orderedKernel j k (fun i => r (σ i))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ, c σ * |WordSymbol.orderedKernel j k (fun i => r (σ i))| := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [abs_mul, abs_of_nonneg (hc σ)]
    _ ≤ ∑ σ, c σ * ((16 : ℝ)^k * ((2*j-k).choose k : ℝ) * ((∑ i, |r i|)/2)^(2*j-2*k)) :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hσ σ) (hc σ)
    _ = _ := by rw [← Finset.sum_mul, hcsum, one_mul]

end NlsGge.Hierarchy.Positive
