import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Generic lifting of equal laws for FP-07

These lemmas separate uniqueness of the metric-space limit from lifting equality
to the source sigma-algebra. The physical smooth/H¹ trace identity is a separate
obligation; these results make no assertion that it has been established.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology

namespace NlsGge.Signed.Periodic.ReferenceIndependence

/-- A map generating the entire source sigma-algebra distinguishes measures.
The two sigma-algebras are explicit, to prevent local-instance shadowing. -/
theorem map_injective_of_comap_eq {X Y : Type*}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] (f : X → Y)
    (hf : Measurable f) (htrace : MeasurableSpace.comap f mY = mX) :
    Function.Injective (Measure.map f) := by
  intro μ ν heq
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.comap f mY] A := htrace.symm ▸ hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  calc
    μ (f ⁻¹' B) = (μ.map f) B := (Measure.map_apply hf hB).symm
    _ = (ν.map f) B := congrArg (fun ρ : Measure Y => ρ B) heq
    _ = ν (f ⁻¹' B) := Measure.map_apply hf hB

/-- Equality of all bounded continuous tests after a Borel-generating map
implies equality of the original finite measures. -/
theorem measure_eq_of_integral_comp_eq {X Y : Type*}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (f : X → Y) (hf : Measurable f)
    (htrace : MeasurableSpace.comap f mY = mX)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ G : BoundedContinuousFunction Y ℝ,
      ∫ x, G (f x) ∂μ = ∫ x, G (f x) ∂ν) : μ = ν := by
  apply map_injective_of_comap_eq f hf htrace
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro G
  rw [integral_map_of_stronglyMeasurable hf G.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hf G.continuous.stronglyMeasurable]
  exact h G

/-- Two full-sequence limits of the same real test expectations agree as
measures whenever the tests are taken after a Borel-generating map. -/
theorem measure_eq_of_common_test_limits {X Y : Type*}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (f : X → Y) (hf : Measurable f)
    (htrace : MeasurableSpace.comap f mY = mX)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ℕ → BoundedContinuousFunction Y ℝ → ℝ)
    (hμ : ∀ G, Tendsto (fun n => a n G) atTop (𝓝 (∫ x, G (f x) ∂μ)))
    (hν : ∀ G, Tendsto (fun n => a n G) atTop (𝓝 (∫ x, G (f x) ∂ν))) :
    μ = ν := by
  apply measure_eq_of_integral_comp_eq f hf htrace
  intro G
  exact tendsto_nhds_unique (hμ G) (hν G)

end NlsGge.Signed.Periodic.ReferenceIndependence
