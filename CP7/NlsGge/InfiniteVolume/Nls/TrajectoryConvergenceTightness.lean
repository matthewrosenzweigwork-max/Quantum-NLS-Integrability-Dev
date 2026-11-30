import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight

/-! Finite-prefix reduction in proof:NS-05. This generic lemma does not supply
NS-09's uniform tightness for the periodic laws. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls

/-- Adding finitely many smooth path probabilities to a tight tail preserves
uniform tightness, using a finite union of compact witnesses. -/
theorem path_laws_tight_of_tight_tail
    (P : ℕ → ProbabilityMeasure SmoothNlsPath) (N : ℕ)
    (htail : IsTightMeasureSet
      {ρ : Measure SmoothNlsPath | ∃ n, N ≤ n ∧ ρ = (P n : Measure SmoothNlsPath)}) :
    IsTightMeasureSet (Set.range (fun n => (P n : Measure SmoothNlsPath))) := by
  classical
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htail ⊢
  intro ε hε
  obtain ⟨K, hK, htailK⟩ := htail ε hε
  have hsingle (n : ℕ) : ∃ C : Set SmoothNlsPath,
      IsCompact C ∧ (P n : Measure SmoothNlsPath) Cᶜ ≤ ε := by
    obtain ⟨C, hC, hmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (P n : Measure SmoothNlsPath))) ε hε
    exact ⟨C, hC, hmass _ rfl⟩
  choose C hC hmass using hsingle
  let A : Set SmoothNlsPath := K ∪ ⋃ n ∈ Finset.range N, C n
  refine ⟨A, hK.union ((Finset.range N).isCompact_biUnion (fun n _ => hC n)), ?_⟩
  rintro ρ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
      (htailK _ ⟨n, hn, rfl⟩)
  · have hsub : C n ⊆ A := by
      intro u hu
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hn), hu⟩⟩)
    exact (measure_mono (Set.compl_subset_compl.mpr hsub)).trans (hmass n)

end NlsGge.InfiniteVolume.Nls
