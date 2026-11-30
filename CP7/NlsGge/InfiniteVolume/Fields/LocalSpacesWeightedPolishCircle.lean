import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# ST-06 (static block), O3: the weighted circle carriers are Polish

`WeightedCircle w T` is the project's weighted `ℓ²` Hilbert space `WeightedHilbert`, isometric to
`ℓ²(ℤ, ℂ)` through `weightedIsometry`.  It is complete (existing instance) and separable: the image of
the standard Hilbert basis has dense span, and the span of a countable family is separable.
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume

/-- The Hilbert basis of the weighted carrier obtained by pulling back the standard basis of `ℓ²(ℤ, ℂ)`. -/
noncomputable def weightedHilbertBasis (v : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < v n)] :
    HilbertBasis ℤ ℂ (NlsGge.Pilot.WeightedHilbert v) :=
  HilbertBasis.ofRepr (NlsGge.Pilot.weightedIsometry v)

/-- The weighted coefficient Hilbert space is separable. -/
instance weightedHilbert_separableSpace (v : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < v n)] :
    TopologicalSpace.SeparableSpace (NlsGge.Pilot.WeightedHilbert v) := by
  have hdense := (weightedHilbertBasis v).dense_span
  have hsep : TopologicalSpace.IsSeparable
      ((Submodule.span ℂ (Set.range (weightedHilbertBasis v)) :
        Submodule ℂ (NlsGge.Pilot.WeightedHilbert v)) : Set (NlsGge.Pilot.WeightedHilbert v)) :=
    (Set.countable_range _).isSeparable.span
  have huniv : TopologicalSpace.IsSeparable (Set.univ : Set (NlsGge.Pilot.WeightedHilbert v)) := by
    refine hsep.closure.mono ?_
    intro x _
    have hx : x ∈ (Submodule.span ℂ (Set.range (weightedHilbertBasis v))).topologicalClosure := by
      rw [hdense]; trivial
    have := (Submodule.topologicalClosure_coe (Submodule.span ℂ (Set.range (weightedHilbertBasis v)))); rw [← this]; exact hx
  exact TopologicalSpace.isSeparable_univ_iff.mp huniv

/-- Each weighted circle carrier is a Polish space. -/
instance weightedCircle_polishSpace (w : PositiveWeight) (T : ℝ) :
    PolishSpace (WeightedCircle w T) := by
  infer_instance

end NlsGge.InfiniteVolume
