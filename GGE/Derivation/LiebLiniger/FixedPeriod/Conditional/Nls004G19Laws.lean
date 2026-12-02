import LiebLiniger.FixedPeriod.Conditional.Nls004G19Cutoff

/-!
Literal original-plane Fourier law on G13's physical carrier, and its exact
Gaussian numerator identity. Support only; no independent acceptance claimed.
The inverse reflected Fourier section uses the same coefficients and same
actual physical map as G16. The proof parameter hs supplies the existing G16
finite section, and is not an additional mathematical hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot NlsGge.Birkhoff NlsGge.Weights
open NlsGge.ThirdConsultation.Common MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
variable {lo up : ℝ}
local instance (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩

/-- Lift the original Fourier plane by the actual inverse reflected Fourier map. -/
def geomFourierPhysicalLift (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) : PhysicalGeomE b d s :=
  geomPhysicalLift b hb d s (geomPlaneSection b d s hs N (reflectPlane N z))

theorem continuous_geomFourierPhysicalLift (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    Continuous (geomFourierPhysicalLift b hb d s hs N) := by
  apply (continuous_geomPhysicalLift b hb d s).comp
  apply (continuous_geomPlaneSection b d s hs N).comp
  exact continuous_pi fun i => (continuous_apply _).neg

/-- The plane lift agrees pointwise with the actual finite physical projection. -/
theorem geomFourierPhysicalLift_planeOfSeq (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) (x : GeomE b d s) :
    geomFourierPhysicalLift b hb d s hs N (planeOfSeq38 N (geomCoordinates b d s x)) =
      geomPhysicalLift b hb d s (geomProjection b d s N x) := by
  unfold geomFourierPhysicalLift planeOfSeq38
  rw [reflectPlane_involutive, geomPlaneSection_head]

/-- The physical potential is literally the original Fourier-plane field. -/
theorem geomFourierPhysicalLift_val (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) :
    (geomFourierPhysicalLift b hb d s hs N z).val = planeL2 N z := by
  have hp : planeOfSeq38 N (geomCoordinates b d s
      (geomPlaneSection b d s hs N (reflectPlane N z))) = z := by
    unfold planeOfSeq38
    rw [geomPlaneSection_coordinates, reflectPlane_involutive]
  have h := geomPhys_projection_eq_planeL2 b hb d s N
    (geomPlaneSection b d s hs N (reflectPlane N z))
  rw [geomPlaneSection_supported, hp] at h
  exact h

/-- The original normalized raw plane law, pushed to the genuine physical E_s carrier. -/
def geomFourierLaw (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) : Measure (PhysicalGeomE b d s) :=
  (nuN b d.val N).map (geomFourierPhysicalLift b hb d s hs N)

theorem geomFourierLaw_probability (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    IsProbabilityMeasure (geomFourierLaw b hb d s hs N) := by
  have := isProbabilityMeasure_nuN lo up b hb d.property.1 d.property.2.1 d N
  unfold geomFourierLaw
  infer_instance

/-- The common-Gaussian numerator is Z_N times the original Fourier-law test integral. -/
theorem geomFourierLaw_test_identity (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) :
    (∫ x, F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomDensityOnE b d s N x ∂gamma b d s) =
      relativeZ b d.val N * ∫ u, F u ∂geomFourierLaw b hb d s hs N := by
  have := isProbabilityMeasure_nuN lo up b hb d.property.1 d.property.2.1 d N
  have htest : Integrable (fun z => F (geomFourierPhysicalLift b hb d s hs N z))
      (nuN b d.val N) :=
    Integrable.of_bound (F.continuous.comp
      (continuous_geomFourierPhysicalLift b hb d s hs N)).aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm _)
  obtain ⟨hi, he⟩ := geomFourierDensity_test_identity b lo up hb d.property.1
    d.property.2.1 d N _ htest
  have hm : Measurable (fun x : GeomE b d s =>
        planeOfSeq38 N (geomCoordinates b d s x)) :=
      (measurable_planeOfSeq38 N).comp (measurable_geomCoordinates b d s)
  have hg : AEStronglyMeasurable (fun z => geomFourierDensity b d.val N z *
      F (geomFourierPhysicalLift b hb d s hs N z))
      ((gamma b d s).map (fun x => planeOfSeq38 N (geomCoordinates b d s x))) := by
    rw [gamma_planeOfSeq b d s hs N]
    exact hi.aestronglyMeasurable
  rw [geomFourierLaw, integral_map
    (continuous_geomFourierPhysicalLift b hb d s hs N).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  rw [← he, ← gamma_planeOfSeq b d s hs N, integral_map hm.aemeasurable hg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [geomFourierPhysicalLift_planeOfSeq]
    exact mul_comm _ _

/-- Original Fourier laws converge on the actual G13 physical topology. -/
theorem geom_G19_weak (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) (F : PhysicalGeomE b d s →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ u, F u ∂geomFourierLaw b hb d s hs N) atTop
      (𝓝 (∫ u, F u ∂geomCandidateLaw b hb d s)) := by
  obtain ⟨hZ, hlim, _⟩ := geom_G19_normalizers b hb d s hs hs'
  have ht := (geom_unnormalized_test_limit b hb d s hs hs' F).div hlim hZ.ne'
  rw [mul_div_cancel_left₀ _ hZ.ne'] at ht
  apply ht.congr
  intro N
  change (∫ x, F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
    geomDensityOnE b d s N x ∂gamma b d s) / relativeZ b d.val N = _
  rw [geomFourierLaw_test_identity]
  exact mul_div_cancel_left₀ _ (div_pos
    (rawZ_pos lo up b hb d.property.1 d.property.2.1 d N)
    (freeZ_pos b lo up d.property.1 d.property.2.1 d N)).ne'

/-- G19, with the four literal clauses and no additional hypotheses. -/
theorem geom_G19 (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) :
    0 < geomCandidateZ b hb d s ∧
    Tendsto (relativeZ b d.val) atTop (𝓝 (geomCandidateZ b hb d s)) ∧
    (∃ zmin : ℝ, 0 < zmin ∧ ∀ N : ℕ, zmin ≤ relativeZ b d.val N) ∧
    ∀ F : PhysicalGeomE b d s →ᵇ ℝ,
      Tendsto (fun N : ℕ => ∫ u, F u ∂geomFourierLaw b hb d s hs N) atTop
        (𝓝 (∫ u, F u ∂geomCandidateLaw b hb d s)) := by
  obtain ⟨hZ, hlim, hlow⟩ := geom_G19_normalizers b hb d s hs hs'
  exact ⟨hZ, hlim, hlow, geom_G19_weak b hb d s hs hs'⟩
end LiebLiniger.FixedPeriod.Conditional.Nls004
