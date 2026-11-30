import NlsGge.InfiniteVolume.Thermodynamic.TightnessCompatibleProduct

/-! The finite small-period prefix in proof:ST-01, with actual tight Polish
probabilities at each exceptional index. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace NlsGge.Thermodynamic.ST01Generic

/-- Compact containment of a tail extends over any finite prefix. -/
theorem compact_containment_of_tail {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → ProbabilityMeasure X) (N : ℕ)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε ≤ (P (n + N) : Measure X) K) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε ≤ (P n : Measure X) K := by
  have ht : IsTightMeasureSet (Set.range (fun n => (P (n + N) : Measure X))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hmass⟩ := htail ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (NlsGge.InfiniteVolume.Probability.compl_le_iff_one_sub_le
      (P (n + N) : Measure X) hK.measurableSet ε).mpr (hmass n)
  have hall := isTight_range_of_tight_tail P N ht
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hall
  intro ε hε
  obtain ⟨K, hK, hmass⟩ := hall ε hε
  exact ⟨K, hK, fun n => (NlsGge.InfiniteVolume.Probability.compl_le_iff_one_sub_le
    (P n : Measure X) hK.measurableSet ε).mp (hmass _ ⟨n, rfl⟩)⟩

/-- A sequence of real periods tending to infinity has a tail at least one. -/
theorem exists_period_tail_ge_one (L : ℕ → {L : ℝ // 0 < L})
    (hL : Tendsto (fun n => (L n).val) atTop atTop) :
    ∃ N : ℕ, ∀ n, 1 ≤ (L (n + N)).val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually (eventually_ge_atTop (1 : ℝ)))
  exact ⟨N, fun n => hN (n + N) (Nat.le_add_left N n)⟩

end NlsGge.Thermodynamic.ST01Generic
