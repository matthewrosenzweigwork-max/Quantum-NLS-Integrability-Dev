import NlsGge.InfiniteVolume.Thermodynamic.TightnessGeneric
import NlsGge.InfiniteVolume.Fields.LocalSpaces
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishClosed

/-! The countable product / closed compatibility step of proof:ST-01.
These generic implications do not assert the physical moment estimates. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace NlsGge.Thermodynamic.ST01Product

/-- Compact coordinate containment assembles through a closed embedding.
The product compact set is intersected with the closed range automatically
by taking its preimage. The summable budgets retain every coordinate. -/
theorem compact_containment_of_coordinates {X : Type*} {Y : ℕ → Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [∀ m, TopologicalSpace (Y m)] [∀ m, T2Space (Y m)]
    (e : X → ∀ m, Y m) (he : IsClosedEmbedding e)
    (P : ℕ → ProbabilityMeasure X)
    (hcoord : ∀ m, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (Y m),
      IsCompact K ∧ ∀ n, (P n : Measure X) ((fun u => e u m) ⁻¹' K)ᶜ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X,
      IsCompact K ∧ ∀ n, 1 - ε ≤ (P n : Measure X) K := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne'
    (fun _ : ℕ => (1 : ℝ≥0∞)) (fun _ => ENNReal.one_ne_top)
  choose K hK hmass using fun m => hcoord m (δ m) (by exact_mod_cast hδ m)
  let C : Set X := e ⁻¹' Set.pi Set.univ K
  have hC : IsCompact C := he.isCompact_preimage (isCompact_univ_pi hK)
  refine ⟨C, hC, fun n => ?_⟩
  apply (NlsGge.InfiniteVolume.Probability.compl_le_iff_one_sub_le
    (P n : Measure X) hC.measurableSet ε).mp
  have hsub : Cᶜ ⊆ ⋃ m : ℕ, ((fun u => e u m) ⁻¹' K m)ᶜ := by
    intro u hu
    have hn : ¬ ∀ m, e u m ∈ K m := by
      intro hall
      exact hu (fun m _ => hall m)
    obtain ⟨m, hm⟩ := not_forall.mp hn
    exact Set.mem_iUnion.mpr ⟨m, hm⟩
  calc
    _ ≤ (P n : Measure X) (⋃ m : ℕ, ((fun u => e u m) ⁻¹' K m)ᶜ) := measure_mono hsub
    _ ≤ ∑' m, (P n : Measure X) ((fun u => e u m) ⁻¹' K m)ᶜ := measure_iUnion_le _
    _ ≤ ∑' m, (δ m : ℝ≥0∞) := ENNReal.tsum_le_tsum (fun m => hmass m n)
    _ ≤ ε := by simpa only [one_mul] using hsum.le

/-- The same compact set gives PB-12 extraction and a continuous image limit. -/
theorem subsequence_and_image_of_coordinates {X Z : Type*} {Y : ℕ → Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [∀ m, TopologicalSpace (Y m)] [∀ m, T2Space (Y m)]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : X → ∀ m, Y m) (he : IsClosedEmbedding e)
    (P : ℕ → ProbabilityMeasure X) (f : X → Z) (hf : Continuous f)
    (hcoord : ∀ m, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (Y m),
      IsCompact K ∧ ∀ n, (P n : Measure X) ((fun u => e u m) ⁻¹' K)ᶜ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (P ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (P (φ k)).map f) atTop (𝓝 (μ.map f)) :=
  ST01Generic.subsequence_and_image_of_compact_containment P f hf
    (compact_containment_of_coordinates e he P hcoord)

open NlsGge.InfiniteVolume NlsGge.Signed

/-- The closed compatible-product assembly on the actual ST-01 carrier.
ST-07 supplies the adjacent multipliers; no compatibility or reconstruction
hypothesis is required of the caller. This remains a generic probability
implication, pending the physical estimate of each cutoff marginal. -/
theorem localWeighted_compact_containment_of_cutoffs
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ)
    (hsc : IsConvexReference p b sc) (σ : ℝ) (hσ : 1 < σ)
    (hσp : σ < p / 2) (sys : GevreyCutoffSystem σ) (s : ℝ)
    (P : ℕ → ProbabilityMeasure
      (LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)))
    (hcoord : ∀ m, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set (WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hsc s) (sys.T m)),
      IsCompact K ∧ ∀ n, (P n : Measure _) ((fun u =>
        localCoords sys (convexSobolevWeight (lt_trans two_pos hp) hsc s) u m) ⁻¹' K)ᶜ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)),
      IsCompact K ∧ ∀ n, 1 - ε ≤ (P n : Measure _) K := by
  obtain ⟨A, hA⟩ := exists_convexMultiplierST07 sys hp hb hsc
    (zero_lt_one.trans hσ) hσp s
  let : PolishSpace (LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)) :=
    localConvexWeighted_polishSpace sys _ hb hsc s A hA
  exact compact_containment_of_coordinates
    (localEmbedding sys (convexSobolevWeight (lt_trans two_pos hp) hsc s))
    (localEmbedding_isClosedEmbedding sys _ (convex_periodicRealization sys _ hb hsc s)
      A hA.cutoffMultiplier) P hcoord

/-- Actual weighted and smooth compact containment and PB-12 extraction,
with the same subsequence. Every convergent weighted subsequence has the
stated smooth image limit. No physical moment assumption is hidden here. -/
theorem localWeighted_limits_of_cutoffs
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ)
    (hsc : IsConvexReference p b sc) (σ : ℝ) (hσ : 1 < σ)
    (hσp : σ < p / 2) (sys : GevreyCutoffSystem σ) (s : ℝ)
    (P : ℕ → ProbabilityMeasure
      (LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)))
    (hcoord : ∀ m, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set (WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hsc s) (sys.T m)),
      IsCompact K ∧ ∀ n, (P n : Measure _) ((fun u =>
        localCoords sys (convexSobolevWeight (lt_trans two_pos hp) hsc s) u m) ⁻¹' K)ᶜ ≤ ε) :
    let X := LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X,
      IsCompact K ∧ ∀ n, 1 - ε ≤ (P n : Measure X) K) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal,
      IsCompact K ∧ ∀ n, 1 - ε ≤ ((P n).map (fun u : X => u.val) : Measure SmoothLocal) K) ∧
    (∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (P ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (P (φ k)).map (fun u : X => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ →
      Tendsto (P ∘ φ) atTop (𝓝 μ) →
      Tendsto (fun k => (P (φ k)).map (fun u : X => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) := by
  let : PolishSpace (LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)) :=
    localConvexWeighted_polishSpace' sys hp hb hsc (zero_lt_one.trans hσ) hσp s
  have hc := localWeighted_compact_containment_of_cutoffs p b hp hb sc hsc σ hσ hσp sys s P hcoord
  have hi : Continuous (fun u : LocalSpace sys
      (convexSobolevWeight (lt_trans two_pos hp) hsc s) => u.val) :=
    continuous_localSpace_inclusion_convex (lt_trans two_pos hp) hb hsc sys
  refine ⟨hc, ST01Generic.compact_containment_image P _ hi hc,
    ST01Generic.subsequence_and_image_of_compact_containment P _ hi hc, ?_⟩
  intro φ μ _ hlim
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hi

end NlsGge.Thermodynamic.ST01Product
