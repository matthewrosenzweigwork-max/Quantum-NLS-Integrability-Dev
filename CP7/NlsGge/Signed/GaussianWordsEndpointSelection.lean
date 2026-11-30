import NlsGge.Signed.GaussianWordsPairing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cancellation for a selected set of actual endpoint slots

The two subtypes partition the physical slots. A matching is a bijection of
these labelled subtypes; repeated frequency values never collapse endpoint labels.
-/

set_option autoImplicit false

namespace NlsGge.Signed.Periodic

/-- Selecting any subset of endpoint slots costs at most one absolute
frequency per matched pair. Pairs with both endpoints selected cancel. -/
theorem paired_selected_subtype_sum_abs_le {σ : Type*} [Fintype σ]
    [DecidableEq σ] (bar : σ → Prop) [DecidablePred bar]
    (e : {i // ¬ bar i} ≃ {j // bar j}) (ξ : {i // ¬ bar i} → ℝ)
    (selected : σ → Prop) [DecidablePred selected] :
    |∑ i : σ, if selected i then
      (if h : bar i then -ξ (e.symm ⟨i, h⟩) else ξ ⟨i, h⟩) else 0| ≤
      ∑ i, |ξ i| := by
  classical
  let F : σ → ℝ := fun i => if selected i then
    (if h : bar i then -ξ (e.symm ⟨i, h⟩) else ξ ⟨i, h⟩) else 0
  have hbar : (∑ i : {i // bar i}, F i) =
      -(∑ i : {i // bar i}, if selected i.val then ξ (e.symm i) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : selected i.val <;> simp [F, i.property, hi]
  have hunbar : (∑ i : {i // ¬ bar i}, F i) =
      ∑ i : {i // ¬ bar i}, if selected i.val then ξ i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [F, i.property]
  have hsplit := (Fintype.sum_subtype_add_sum_subtype bar F).symm
  rw [hbar, hunbar] at hsplit
  change |∑ i, F i| ≤ _
  rw [hsplit]
  have h := paired_frequency_sum_abs_le e ξ
    (Finset.univ.filter fun i => selected i.val) (Finset.univ.filter fun i => selected i.val)
  simpa only [Finset.sum_filter, neg_add_eq_sub] using h

/-- A natural-indexed prefix is exactly the selected subset of a larger
finite slot set. No slot or frequency is identified in this conversion. -/
theorem sum_prefix_eq_selected_fin (M s : ℕ) (hs : s < M) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.range (s + 1), f t) =
      ∑ i : Fin M, if i.val ≤ s then f i.val else 0 := by
  classical
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  · intro i _
    rfl

end NlsGge.Signed.Periodic
