import NlsGge.InfiniteVolume.Fields.SmoothMetric
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.InfiniteVolume.Probability.BorelInverse

/-!
Small, source-independent ingredients for ST-06.  The local weighted-space
Polish construction itself still needs the cutoff multiplier and supported
circle-identification interfaces from ST-07/ST-08.
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume

open SmoothField
open scoped ContDiff ENNReal

/-- Coefficients of a compactly supported field lying strictly inside a
period cell, with the supported smooth field retained as part of the carrier. -/
abbrev SupportedWeightedCircle (w : PositiveWeight) (T a : ℝ) :=
  {c : WeightedCircle w T //
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Set.Ioo a (a + T) ∧
      ∀ n : ℤ, (c : ℤ → ℂ) n = cellFourierCoeff T f n}

/-- The adjacent-cutoff compatibility predicate for a sequence of local
Hilbert coordinates. -/
def cutoffArrayCompatible {H : ℕ → Type*}
    (restrict : ∀ n, H (n + 1) → H n) (x : ∀ n, H n) : Prop :=
  ∀ n, x n = restrict n (x (n + 1))

/-- Adjacent compatibility is a closed condition in the countable product
whenever every restriction map is continuous and every coordinate is
Hausdorff. -/
theorem isClosed_cutoffArrayCompatible {H : ℕ → Type*}
    [∀ n, TopologicalSpace (H n)] [∀ n, T2Space (H n)]
    (restrict : ∀ n, H (n + 1) → H n)
    (hrestrict : ∀ n, Continuous (restrict n)) :
    IsClosed {x : ∀ n, H n | cutoffArrayCompatible restrict x} := by
  change IsClosed {x : ∀ n, H n | ∀ n, x n = restrict n (x (n + 1))}
  have heq : {x : ∀ n, H n | ∀ n, x n = restrict n (x (n + 1))} =
      ⋂ n, {x : ∀ n, H n | x n = restrict n (x (n + 1))} := by
    ext x
    simp
  rw [heq]
  apply isClosed_iInter
  intro n
  exact isClosed_eq (continuous_apply n)
    ((hrestrict n).comp (continuous_apply (n + 1)))

/-- If the coordinate Hilbert spaces are Polish, the closed compatible-array
subspace is Polish. This is the product-space part of the ST-06 weighted
realization and does not assume that any field realization is already
Polish. -/
theorem polishSpace_cutoffArrayCompatible {H : ℕ → Type*}
    [∀ n, TopologicalSpace (H n)] [∀ n, PolishSpace (H n)]
    (restrict : ∀ n, H (n + 1) → H n)
    (hrestrict : ∀ n, Continuous (restrict n)) :
    PolishSpace {x : ∀ n, H n // cutoffArrayCompatible restrict x} := by
  have hs : IsClosed {x : ∀ n, H n | cutoffArrayCompatible restrict x} :=
    isClosed_cutoffArrayCompatible restrict hrestrict
  exact hs.polishSpace

/-- The declared whole-line smooth topology is Polish for the explicit
derivative-sup metric from DEF-SMOOTH. -/
instance instPolishSpaceSmoothLocal : PolishSpace SmoothLocal := by
  rcases smoothMetric_complete_metric with
    ⟨_, _, _, hself, hcomm, htriangle, hzero, hopen, hcomplete, _⟩
  letI : MetricSpace SmoothLocal :=
    MetricSpace.ofDistTopology smoothMetric hself hcomm htriangle hopen hzero
  letI : CompleteSpace SmoothLocal :=
    Metric.complete_of_cauchySeq_tendsto (fun u hu => by
      rw [Metric.cauchySeq_iff] at hu
      have hC : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          smoothMetric (u m) (u n) < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hu ε hε
        exact ⟨N, fun m hm n hn => by
          change smoothMetric (u m) (u n) < ε
          exact hN m hm n hn⟩
      exact hcomplete u hC)
  infer_instance

/-- PB-10 applied to a continuous injection between Polish Borel spaces:
its range is Borel and it identifies the source Borel structure with the
sigma-field induced from the target. -/
theorem polish_injective_borel_identification
    {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    (f : α → β) (hf : Continuous f) (hinj : Function.Injective f) :
    @MeasurableSet β (inferInstance : MeasurableSpace β) (Set.range f) ∧
      MeasurableSpace.comap f (inferInstance : MeasurableSpace β) =
        (inferInstance : MeasurableSpace α) := by
  let he : MeasurableEmbedding f := hf.measurable.measurableEmbedding hinj
  exact ⟨he.measurableSet_range, he.comap_eq⟩

/-- Evaluation of a whole-line smooth field on the rational points. -/
def rationalEvaluationMap (u : SmoothLocal) : ℚ → ℂ := fun q => u.toFun q

theorem continuous_rationalEvaluationMap :
    Continuous rationalEvaluationMap := by
  apply continuous_pi
  intro q
  have hq : Continuous (fun u : SmoothLocal =>
      (SmoothField.jet (U := (⊤ : TopologicalSpace.Opens ℝ)) 0 u)
        ⟨(q : ℝ), by simp⟩) := by
    exact (continuous_eval_const ⟨(q : ℝ), by simp⟩).comp
      (SmoothField.continuous_jet (U := (⊤ : TopologicalSpace.Opens ℝ)) 0)
  exact hq.congr fun u => by simp [rationalEvaluationMap, SmoothField.jet]

theorem injective_rationalEvaluationMap :
    Function.Injective rationalEvaluationMap := by
  intro u v huv
  apply SmoothField.ext
  have hu : Continuous u.toFun := contDiff_toFun u |>.continuous
  have hv : Continuous v.toFun := contDiff_toFun v |>.continuous
  have hrat : Set.EqOn u.toFun v.toFun (Set.range (fun q : ℚ => (q : ℝ))) := by
    rintro x ⟨q, rfl⟩
    exact congrFun huv q
  have hd : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
  exact Continuous.ext_on hd hu hv hrat

/-- The raw Borel sigma-field of `C^∞(ℝ;ℂ)` is generated by its values at
the countable dense set of rational points. -/
theorem smoothLocal_borel_generated_by_rational_evaluations :
    MeasurableSpace.comap rationalEvaluationMap (borel (ℚ → ℂ)) =
      borel SmoothLocal := by
  have h := polish_injective_borel_identification rationalEvaluationMap
    continuous_rationalEvaluationMap injective_rationalEvaluationMap
  simpa only [← BorelSpace.measurable_eq (α := ℚ → ℂ),
    ← BorelSpace.measurable_eq (α := SmoothLocal)] using h.2

/-- The canonical inclusion of a finite-local-norm smooth subtype has the
PB-10 Borel conclusion as soon as its local Polishness and continuity have
been established. -/
theorem localSpace_borel_identification
    {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight)
    (hpol : PolishSpace (LocalSpace sys w))
    (hcont : Continuous (fun u : LocalSpace sys w => u.1)) :
    MeasurableSet (Set.range (fun u : LocalSpace sys w => u.1)) ∧
      MeasurableSpace.comap (fun u : LocalSpace sys w => u.1) (borel SmoothLocal) =
        borel (LocalSpace sys w) := by
  letI : PolishSpace (LocalSpace sys w) := hpol
  letI : PolishSpace SmoothLocal := instPolishSpaceSmoothLocal
  have hinj : Function.Injective (fun u : LocalSpace sys w => u.1) :=
    fun u v h => Subtype.ext h
  exact polish_injective_borel_identification
    (fun u : LocalSpace sys w => u.1) hcont hinj

/-- The same Borel conclusion specialized to the polynomially weighted local
space `LocalWeighted`. -/
theorem localWeighted_borel_identification
    {σ : ℝ} (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (s : ℝ)
    (sys : GevreyCutoffSystem σ)
    (hpol : PolishSpace (LocalWeighted S hS s sys))
    (hcont : Continuous (fun u : LocalWeighted S hS s sys => u.1)) :
    MeasurableSet (Set.range (fun u : LocalWeighted S hS s sys => u.1)) ∧
      MeasurableSpace.comap (fun u : LocalWeighted S hS s sys => u.1)
        (borel SmoothLocal) = borel (LocalWeighted S hS s sys) := by
  exact localSpace_borel_identification sys (sobolevWeight S hS s) hpol hcont

end NlsGge.InfiniteVolume
