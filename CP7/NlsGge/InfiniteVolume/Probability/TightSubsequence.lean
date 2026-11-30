import Mathlib

/-!
# Polish tight subsequences (spec `thm:PB-12`)

Production module for CP7 node PB-12 (crosswalk: NlsGge/InfiniteVolume/Probability/TightSubsequence.lean).

Route: Prokhorov (`isCompact_closure_of_isTightMeasureSet`) on the range of the probability
measures, sequential compactness (`IsCompact.tendsto_subseq`) in the metrizable space
`ProbabilityMeasure X`, then `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`.

-/


open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NlsGge.InfiniteVolume.Probability

/-- For a probability measure, `μ Kᶜ ≤ ε` iff `1 - ε ≤ μ K` (K measurable). -/
lemma compl_le_iff_one_sub_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {K : Set X} (hK : MeasurableSet K) (ε : ℝ≥0∞) :
    μ Kᶜ ≤ ε ↔ 1 - ε ≤ μ K := by
  rw [prob_compl_eq_one_sub hK, tsub_le_iff_right, tsub_le_iff_right, add_comm]

/-- Tightness of the range of a sequence of probability measures, from the uniform
compact-containment hypothesis. -/
lemma isTight_range_probabilityMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] (lam : ℕ → Measure X) [∀ n, IsProbabilityMeasure (lam n)]
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ n, 1 - ε ≤ lam n K) :
    IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) |
      μ ∈ Set.range (fun n => (⟨lam n, inferInstance⟩ : ProbabilityMeasure X))} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hKc, hK⟩ := htight ε hε
  refine ⟨K, hKc, ?_⟩
  rintro _ ⟨p, ⟨n, rfl⟩, rfl⟩
  show lam n Kᶜ ≤ ε
  exact (compl_le_iff_one_sub_le (lam n) (hKc.isClosed.measurableSet) ε).mpr (hK n)

/-- Polish tight subsequences (spec `thm:PB-12`).
Index convention: Lean sequences are indexed from 0, the spec from 1 (same content).
Tightness is the spec's own form: for every `ε > 0` a compact `K` with
`lam n K ≥ 1 - ε` for every `n`. Conclusion: a strictly increasing `φ`, a Borel
probability `μ` with `∫ f d(lam (φ k)) → ∫ f dμ` for every bounded continuous real `f`,
and each individual Borel probability on `X` is tight in the same sense. -/
theorem exists_tight_subsequence
    {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (lam : ℕ → Measure X) [∀ n, IsProbabilityMeasure (lam n)]
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ n, 1 - ε ≤ lam n K) :
    (∃ (φ : ℕ → ℕ) (μ : Measure X), StrictMono φ ∧ IsProbabilityMeasure μ ∧
        ∀ f : X →ᵇ ℝ, Tendsto (fun k => ∫ x, f x ∂(lam (φ k))) atTop (𝓝 (∫ x, f x ∂μ))) ∧
    (∀ μ : Measure X, IsProbabilityMeasure μ → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ K : Set X, IsCompact K ∧ 1 - ε ≤ μ K) := by
  classical
  -- the measures as points of the probability-measure space
  set pm : ℕ → ProbabilityMeasure X := fun n => ⟨lam n, inferInstance⟩ with hpm
  set S : Set (ProbabilityMeasure X) := Set.range pm with hS
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} :=
    isTight_range_probabilityMeasure lam htight
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hT
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) := instMetrizableSpaceProbabilityMeasure X
  have hmem : ∀ n, pm n ∈ closure S := fun n => subset_closure ⟨n, rfl⟩
  obtain ⟨μ0, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  refine ⟨⟨φ, (μ0 : Measure X), hφ, μ0.2, fun f => ?_⟩, ?_⟩
  · have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f
    exact h
  · intro μ hμ ε hε
    have hT1 : IsTightMeasureSet ({μ} : Set (Measure X)) := isTightMeasureSet_singleton
    obtain ⟨K, hKc, hK⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT1) ε hε
    exact ⟨K, hKc, (compl_le_iff_one_sub_le μ hKc.isClosed.measurableSet ε).mp (hK μ rfl)⟩

end NlsGge.InfiniteVolume.Probability
