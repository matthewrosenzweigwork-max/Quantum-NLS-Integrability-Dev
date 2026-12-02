import LiebLiniger.FixedPeriod.Conditional.Nls004G20Laws
import LiebLiniger.FixedPeriod.Conditional.Nls004G19Laws

/-!
G20 final assembly on the literal geometric physical carrier.
The bridge identifies the original normalized plane laws by equality of their
actual physical lifts, with both values equal to planeL2. The final theorem
then discharges precisely G20 A's explicit G19 input using accepted geom_G19_weak.
All Sobolev orders r are real. No new convergence or analytic premise is added.

Pins: G20 A 647cce3ba4c7e5f1f57b8909c63bfc2ed2ecf876;
G19 reviewed 9619d197c, accepted main d74edb2899fef326384e2c1ad78404495a65d64b.
G19Laws SHA256 3d2243c4e11f45112362430370d5c56c16efde281c0d0204922eec9d352e986f.
Support only; fresh independent Sol review is required before merge.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
variable {lo up : ℝ}
local instance g20FinalTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance g20FinalMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g20FinalBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩
local instance g20FinalHrMeasurableSpace (r : ℝ) : MeasurableSpace (PhysicalHr 1 r) := borel _
local instance g20FinalHrBorelSpace (r : ℝ) : BorelSpace (PhysicalHr 1 r) := ⟨rfl⟩

/-- The two original normalized plane-law lifts are the same physical measure. -/
theorem geomFourierLawPhysical_eq_geomFourierLaw (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    geomFourierLawPhysical b hb d s hs N = geomFourierLaw b hb d s hs N := by
  unfold geomFourierLawPhysical geomFourierLaw
  have hLift : geomFinitePhysicalLift b hb d s hs N =
      geomFourierPhysicalLift b hb d s hs N :=
    funext fun z => Subtype.ext
      ((geomFinitePhysicalLift_val b hb d s hs N z).trans
        (geomFourierPhysicalLift_val b hb d s hs N z).symm)
  exact congrArg (fun lift : FourierPlane N → PhysicalGeomE b d s =>
    (nuN b d.val N).map lift) hLift

/-- G20: continuity and weak convergence of the original Fourier laws in every
fixed real nonnegative physical Sobolev order, without an assumed G19 premise. -/
theorem geom_G20 (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) :
    (∀ r : ℝ, 0 ≤ r → Continuous (embedEToHr b hb d s r)) ∧
    (∀ r : ℝ, 0 ≤ r → ∀ F : PhysicalHr 1 r →ᵇ ℝ,
      Tendsto (fun N : ℕ => ∫ u, F u ∂(geomFourierLaw b hb d s hs N).map
        (embedEToHr b hb d s r)) atTop
        (𝓝 (∫ u, F u ∂(geomCandidateLaw b hb d s).map (embedEToHr b hb d s r)))) := by
  have hG19 : ∀ F : PhysicalGeomE b d s →ᵇ ℝ,
      Tendsto (fun N : ℕ => ∫ u, F u ∂geomFourierLawPhysical b hb d s hs N) atTop
        (𝓝 (∫ u, F u ∂geomCandidateLaw b hb d s)) := by
    intro F
    simpa only [geomFourierLawPhysical_eq_geomFourierLaw] using
      geom_G19_weak b hb d s hs hs' F
  refine ⟨fun r _hr => continuous_embedEToHr b hb d s r, ?_⟩
  intro r hr F
  simpa only [geomFourierLawPhysical_eq_geomFourierLaw] using
    geom_G20_of_G19 b hb d s hs hs' hG19 r hr F

end LiebLiniger.FixedPeriod.Conditional.Nls004
