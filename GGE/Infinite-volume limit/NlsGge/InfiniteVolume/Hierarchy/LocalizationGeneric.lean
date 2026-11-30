import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

/-!
# HI-14 proof piece (hard-chain, round 44): the two cutoffs

`proof:HI-14`, "Choose the cutoffs as stated, using Lemma IN-GEVREY-CUTOFF for χ": real `χ, ϑ` with values in `[0,1]`,
`χ = 1` on `[−1,1]`, `tsupport χ ⊆ [−2,2]`, `χ` Gevrey of order `3/2`, `ϑ = 1` on `[−3,3]`, `tsupport ϑ ⊆ [−4,4]`.
Input: the certified `compact_gevrey_cutoffs` (IN-GEVREY-CUTOFF).
-/

set_option autoImplicit false
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.InfiniteVolume.Analysis

theorem exists_hi14_cutoffs :
    ∃ χ ϑ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϑ ∧ IsGevrey (3 / 2) χ ∧
      (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, ϑ x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, χ x = 1) ∧ tsupport χ ⊆ Set.Icc (-2) 2 ∧
      (∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1) ∧ tsupport ϑ ⊆ Set.Icc (-4) 4 := by
  have hcut := (compact_gevrey_cutoffs.2 (3 / 2) (by norm_num)).1
  obtain ⟨χ, hχ, -, hχs, hχ01, hχ1, C, hC, hG⟩ := hcut (Set.Icc (-1) 1) (Set.Ioo (-2) 2)
    (Metric.isBounded_Icc _ _) (by rw [closure_Icc, interior_Ioo]; exact Set.Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨ϑ, hϑ, -, hϑs, hϑ01, hϑ1, -⟩ := hcut (Set.Icc (-3) 3) (Set.Ioo (-4) 4)
    (Metric.isBounded_Icc _ _) (by rw [closure_Icc, interior_Ioo]; exact Set.Icc_subset_Ioo (by norm_num) (by norm_num))
  rw [interior_Ioo] at hχs hϑs
  exact ⟨χ, ϑ, hχ, hϑ, ⟨hχ, C, hC, hG⟩, fun x => ⟨(hχ01 x).1, (hχ01 x).2⟩,
    fun x => ⟨(hϑ01 x).1, (hϑ01 x).2⟩, hχ1, hχs.trans Set.Ioo_subset_Icc_self, hϑ1,
    hϑs.trans Set.Ioo_subset_Icc_self⟩

end NlsGge.InfiniteVolume.Hierarchy
