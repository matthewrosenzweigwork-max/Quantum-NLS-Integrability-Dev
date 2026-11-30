import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasuresAux
import NlsGge.InfiniteVolume.Probability.RieszRepresentation
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.MeasureUniqueness

open MeasureTheory
open scoped CompactlySupported ENNReal

namespace NlsGge.InfiniteVolume.Probability

/-!
PB-14 production theorem and its reviewed component wrappers.
-/

theorem pb14_localPositiveMeasure_regular (μ : LocalPositiveMeasure) : μ.1.Regular :=
  localPositiveMeasure_regular μ

theorem pb14_rationalPLTestSpace_countable :
    (rationalPLTestSpace : Set (C_c(ℝ, ℝ))).Countable :=
  rationalPLTestSpace_countable

theorem pb14_exists_rationalPL_cutoff (m : ℕ) (hm : 1 ≤ m) :
    ∃ ψ : C_c(ℝ, ℝ),
      ψ ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
      (∀ x ∈ Set.Icc (-(m : ℝ)) (m : ℝ), ψ x = 1) ∧
      (∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      tsupport ψ ⊆ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1) :=
  exists_rationalPL_cutoff m hm

theorem pb14_vagueTopology_eq_rationalPLCoordinateTopology :
    vagueTopology = coordinateTopology (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) :=
  vagueTopology_eq_rationalPLCoordinateTopology

theorem pb14_rationalPLCoordinateMap_secondCountable :
    @SecondCountableTopology LocalPositiveMeasure vagueTopology :=
  rationalPLCoordinateMap_secondCountable

theorem pb14_rationalPLCoordinateMap_isEmbedding :
    @Topology.IsEmbedding LocalPositiveMeasure (RationalPLIndex → ℝ) vagueTopology inferInstance
      rationalPLCoordinateMap :=
  rationalPLCoordinateMap_isEmbedding

theorem pb14_rationalPLCoordinateMap_range_isClosed :
    IsClosed (Set.range rationalPLCoordinateMap) :=
  rationalPLCoordinateMap_range_isClosed

theorem pb14_localPositiveMeasure_polish :
    Nonempty (PolishSpace LocalPositiveMeasure) :=
  rationalPLCoordinateMap_source_polish

theorem pb14_rationalPLCoordinateCodomain_polish :
    Nonempty (PolishSpace (RationalPLIndex → ℝ)) :=
  rationalPLCoordinateCodomain_polish

theorem pb14_measurable_rationalIntervalUnion_evaluation (F : Finset (ℚ × ℚ)) :
    Measurable (fun μ : LocalPositiveMeasure => μ.1 (rationalIntervalUnion F)) :=
  measurable_rationalIntervalUnion_evaluation F

theorem polish_localPositiveMeasures_and_borel_ac :
    Nonempty (PolishSpace LocalPositiveMeasure) ∧
    (∀ μ : LocalPositiveMeasure, μ.1.Regular) ∧
    (rationalPLTestSpace : Set (C_c(ℝ, ℝ))).Countable ∧
    (∀ m : ℕ, 1 ≤ m → ∃ ψ : C_c(ℝ, ℝ),
      ψ ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
      (∀ x ∈ Set.Icc (-(m : ℝ)) (m : ℝ), ψ x = 1) ∧
      (∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      tsupport ψ ⊆ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1)) ∧
    vagueTopology = coordinateTopology (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
    MeasurableSet {μ : LocalPositiveMeasure | μ.1 ≪ (volume : Measure ℝ)} ∧
    (∀ μ : LocalPositiveMeasure,
      (μ.1 ≪ (volume : Measure ℝ) ↔
        ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
          ∃ ℓ : ℕ, 1 ≤ ℓ ∧
            ∀ F : Finset (ℚ × ℚ),
              rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) →
              volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ)) →
              μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ)))) ∧
    (∀ F : Finset (ℚ × ℚ),
      Measurable fun μ : LocalPositiveMeasure => μ.1 (rationalIntervalUnion F)) := by
  refine ⟨rationalPLCoordinateMap_source_polish,
    localPositiveMeasure_regular, rationalPLTestSpace_countable, ?_,
    vagueTopology_eq_rationalPLCoordinateTopology, ?_, ?_,
    measurable_rationalIntervalUnion_evaluation⟩
  · intro m hm
    exact exists_rationalPL_cutoff m hm
  · have hset : {μ : LocalPositiveMeasure | μ.1 ≪ (volume : Measure ℝ)} =
        rationalACCriterionSet := by
      ext μ
      exact localPositiveMeasure_absolutelyContinuous_iff_rationalSmallCriterion μ
    rw [hset]
    exact measurable_rationalACCriterionSet
  · intro μ
    exact (localPositiveMeasure_absolutelyContinuous_iff_rationalSmallCriterion μ).trans
      (mem_rationalACCriterionSet_iff μ)

end NlsGge.InfiniteVolume.Probability
