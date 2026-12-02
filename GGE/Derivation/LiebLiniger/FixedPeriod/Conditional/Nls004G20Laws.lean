import LiebLiniger.FixedPeriod.Conditional.Nls004G20Embedding
import LiebLiniger.FixedPeriod.Conditional.Nls004G16

/-! G20 A: actual finite-plane and candidate Sobolev laws. The final test
convergence is CONDITIONAL on precisely the last G19 clause. It is not G19,
and does not identify the candidate with the Fourier limit without hG19.
All physical carriers have the G13 transported topology and its Borel algebra.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Birkhoff MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
variable {lo up : ℝ}
local instance g20LawsUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance g20LawsTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance g20LawsMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g20LawsBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩
local instance g20LawsHrMeasurableSpace (r : ℝ) : MeasurableSpace (PhysicalHr 1 r) := borel _
local instance g20LawsHrBorelSpace (r : ℝ) : BorelSpace (PhysicalHr 1 r) := ⟨rfl⟩

theorem measurable_embedEToHr (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) :
    Measurable (embedEToHr b hb d s r) := (continuous_embedEToHr b hb d s r).measurable

/-- Lift the original Fourier plane, undoing the reflected-coordinate convention. -/
def geomFinitePhysicalLift (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) : PhysicalGeomE b d s :=
  geomPhysicalLift b hb d s (geomPlaneSection b d s hs N (reflectPlane N z))

theorem continuous_geomFinitePhysicalLift (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    Continuous (geomFinitePhysicalLift b hb d s hs N) :=
  (continuous_geomPhysicalLift b hb d s).comp
    ((continuous_geomPlaneSection b d s hs N).comp (by
      unfold reflectPlane
      exact continuous_pi fun i => (continuous_apply _).neg))

theorem geomFinitePhysicalLift_val (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) :
    (geomFinitePhysicalLift b hb d s hs N z).val = planeL2 N z := by
  change geomPhys b hb d s (geomPlaneSection b d s hs N (reflectPlane N z)) = _
  rw [← geomPlaneSection_supported b d s hs N (reflectPlane N z),
    geomPhys_projection_eq_planeL2]
  congr 1
  unfold planeOfSeq38
  rw [geomPlaneSection_coordinates, reflectPlane_involutive]

/-- The original normalized plane law lifted by the actual finite physical map. -/
def geomFourierLawPhysical (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) : Measure (PhysicalGeomE b d s) :=
  (nuN b d.val N).map (geomFinitePhysicalLift b hb d s hs N)

theorem geomFourierLawPhysical_probability (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    IsProbabilityMeasure (geomFourierLawPhysical b hb d s hs N) := by
  letI := isProbabilityMeasure_nuN lo up b hb d.property.1 d.property.2.1 d N
  unfold geomFourierLawPhysical
  infer_instance

theorem geomFourierLawHr_probability (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (r : ℝ) (N : ℕ) :
    IsProbabilityMeasure ((geomFourierLawPhysical b hb d s hs N).map
      (embedEToHr b hb d s r)) := by
  letI := geomFourierLawPhysical_probability b hb d s hs N
  infer_instance

theorem geomCandidateLawHr_probability (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs' : s < 3 / 4) (r : ℝ) :
    IsProbabilityMeasure ((geomCandidateLaw b hb d s).map (embedEToHr b hb d s r)) := by
  letI := geomCandidateLaw_probability b hb d s hs'
  infer_instance

/-- On the common E_s space the Sobolev lift synthesizes to the same physical map. -/
theorem physicalHrSynthesis_embedEToHr_geomPhysicalLift (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) (hr : 0 ≤ r) (x : GeomE b d s) :
    geomHrPhysicalSynthesis r hr (embedEToHr b hb d s r (geomPhysicalLift b hb d s x)) =
      geomPhys b hb d s x := physicalHrSynthesis_embedEToHr b hb d s r hr _

/-- The common-space finite physical lift is the same original Fourier field. -/
theorem geomFinitePhysicalLift_planeOfSeq (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) (x : GeomE b d s) :
    geomFinitePhysicalLift b hb d s hs N (planeOfSeq38 N (geomCoordinates b d s x)) =
      geomPhysicalLift b hb d s (geomProjection b d s N x) := by
  unfold geomFinitePhysicalLift planeOfSeq38
  rw [reflectPlane_involutive, geomPlaneSection_head]

/-- Exact normalized finite-law test binding to f_N on the common Gaussian.
In particular this uses the original raw plane law and its relative normalizer. -/
theorem geomFourierLawPhysical_integral (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ)
    (F : PhysicalGeomE b d s →ᵇ ℝ) :
    (∫ x, F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomDensityOnE b d s N x ∂gamma b d s) =
      relativeZ b d.val N * ∫ u, F u ∂geomFourierLawPhysical b hb d s hs N := by
  let lift := geomFinitePhysicalLift b hb d s hs N
  have hl : Continuous lift := continuous_geomFinitePhysicalLift b hb d s hs N
  letI := isProbabilityMeasure_nuN lo up b hb d.property.1 d.property.2.1 d N
  have ht : Integrable (fun z => F (lift z)) (nuN b d.val N) := by
    apply Integrable.of_bound (F.continuous.comp hl).aestronglyMeasurable ‖F‖
    exact Filter.Eventually.of_forall fun z => F.norm_coe_le_norm (lift z)
  obtain ⟨hi, he⟩ := geomFourierDensity_test_identity b lo up hb d.property.1
    d.property.2.1 d N (fun z => F (lift z)) ht
  have hm : Measurable (fun x : GeomE b d s => planeOfSeq38 N (geomCoordinates b d s x)) :=
    (measurable_planeOfSeq38 N).comp (measurable_geomCoordinates b d s)
  have hg : AEStronglyMeasurable (fun z => geomFourierDensity b d.val N z * F (lift z))
      ((gamma b d s).map (fun x => planeOfSeq38 N (geomCoordinates b d s x))) := by
    rw [gamma_planeOfSeq b d s hs N]
    exact hi.aestronglyMeasurable
  have htransfer := integral_map hm.aemeasurable hg
  rw [gamma_planeOfSeq b d s hs N, he] at htransfer
  rw [geomFourierLawPhysical, integral_map hl.measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  rw [htransfer]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [lift]
    rw [geomFinitePhysicalLift_planeOfSeq]
    exact mul_comm _ _

/-- Conditional G20 piece: hG19 is exactly bounded-continuous test convergence
on the actual physical E_s. No convergence or integrability premise is hidden. -/
theorem geom_G20_of_G19 (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (_hs' : s < 3 / 4)
    (hG19 : ∀ F : PhysicalGeomE b d s →ᵇ ℝ,
      Tendsto (fun N : ℕ => ∫ u, F u ∂geomFourierLawPhysical b hb d s hs N) atTop
        (𝓝 (∫ u, F u ∂geomCandidateLaw b hb d s))) :
    ∀ r : ℝ, 0 ≤ r → ∀ F : PhysicalHr 1 r →ᵇ ℝ,
      Tendsto (fun N : ℕ => ∫ u, F u ∂(geomFourierLawPhysical b hb d s hs N).map
        (embedEToHr b hb d s r)) atTop
        (𝓝 (∫ u, F u ∂(geomCandidateLaw b hb d s).map (embedEToHr b hb d s r))) := by
  intro r _hr F
  have hm := measurable_embedEToHr b hb d s r
  simp_rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using
    hG19 (F.compContinuous ⟨embedEToHr b hb d s r, continuous_embedEToHr b hb d s r⟩)

end LiebLiniger.FixedPeriod.Conditional.Nls004
