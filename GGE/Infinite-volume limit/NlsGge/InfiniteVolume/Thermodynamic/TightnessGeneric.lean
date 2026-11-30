import NlsGge.InfiniteVolume.Probability.TightSubsequence

/-! Generic support for ST-01. These results make no assertion about the
physical canonical family. No approval-sensitive definition is introduced. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Thermodynamic.ST01Generic

/-- The stronger damping exponent used in proof:ST-01, at unchanged p. -/
theorem exists_stronger_damping_exponent {p s : ℝ} (hp : 2 < p)
    (hs : 1 / 2 < s) (hsp : s < 1 - 1 / p) :
    ∃ a : ℝ, p / 2 < a ∧ a < p * s ∧ a / p < s ∧ a < p - 1 := by
  have hp0 : 0 < p := lt_trans two_pos hp
  have hgap : p / 2 < p * s := by nlinarith only [hs, hp0]
  obtain ⟨a, ha, has⟩ := exists_between hgap
  refine ⟨a, ha, has, (div_lt_iff₀ hp0).mpr ?_, ?_⟩
  · simpa only [mul_comm] using has
  · have ht : p * s < p - 1 := by
      have ht := mul_lt_mul_of_pos_left hsp hp0
      rw [mul_sub, mul_one, mul_one_div_cancel hp0.ne'] at ht
      exact ht
    exact has.trans ht

/-- Adding any finite prefix of Polish probability laws preserves tightness. -/
theorem isTight_range_of_tight_tail {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : ℕ → ProbabilityMeasure X) (N : ℕ)
    (htail : IsTightMeasureSet (Set.range (fun n => (ν (n + N) : Measure X)))) :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure X))) := by
  induction N generalizing ν with
  | zero => simpa only [Nat.add_zero] using htail
  | succ N ih =>
    have hshift : IsTightMeasureSet
        (Set.range (fun n => (ν (n + 1) : Measure X))) := by
      apply ih (fun n => ν (n + 1))
      simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using htail
    have hsingle : IsTightMeasureSet ({(ν 0 : Measure X)} : Set (Measure X)) :=
      isTightMeasureSet_singleton
    apply (hsingle.union hshift).subset
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact Set.mem_union_left _ rfl
    | succ n => exact Set.mem_union_right _ ⟨n, rfl⟩

/-- Compact containment passes to continuous images, with the same epsilon. -/
theorem compact_containment_image {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : ℕ → ProbabilityMeasure X) (f : X → Y) (hf : Continuous f)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X,
      IsCompact K ∧ ∀ n, 1 - ε ≤ (ν n : Measure X) K) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y,
      IsCompact K ∧ ∀ n, 1 - ε ≤ ((ν n).map f : Measure Y) K := by
  intro ε hε
  obtain ⟨K, hK, hmass⟩ := htight ε hε
  refine ⟨f '' K, hK.image hf, fun n => ?_⟩
  rw [ProbabilityMeasure.map_apply' (ν n) hf.measurable.aemeasurable
    (hK.image hf).measurableSet]
  exact (hmass n).trans (measure_mono (Set.subset_preimage_image f K))

/-- PB-12 gives a subsequence and convergence of its continuous images along
that same subsequence. The compact containment premise is generic input. -/
theorem subsequence_and_image_of_compact_containment {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : ℕ → ProbabilityMeasure X) (f : X → Y) (hf : Continuous f)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X,
      IsCompact K ∧ ∀ n, 1 - ε ≤ (ν n : Measure X) K) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (ν (φ k)).map f) atTop (𝓝 (μ.map f)) := by
  obtain ⟨⟨φ, μ, hφ, hμ, hweak⟩, -⟩ :=
    NlsGge.InfiniteVolume.Probability.exists_tight_subsequence
      (fun n => (ν n : Measure X)) htight
  let μp : ProbabilityMeasure X := ⟨μ, hμ⟩
  have hlim : Tendsto (ν ∘ φ) atTop (𝓝 μp) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak
  exact ⟨φ, μp, hφ, hlim,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hf⟩

end NlsGge.Thermodynamic.ST01Generic
