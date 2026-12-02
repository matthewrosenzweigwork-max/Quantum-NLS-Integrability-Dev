import LiebLiniger.FixedPeriod.Conditional.Nls004G24Polar
import LiebLiniger.FixedPeriod.Conditional.Nls004G19Laws

/-! G24 support: polar disintegration of G19's same candidate normalizer and law.
All parameters are the existing positive geometric scale and bounded base;
1/2 < s < 3/4 is exactly G19's carrier range. The law equality is in physical
L², so the existing PhysicalGeomE law is pushed through its literal value map.
No new target law, inverse, remainder, phase law, or analytic premise is defined.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open MeasureTheory Filter Topology NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.Birkhoff
open NlsGge.ThirdConsultation.Common
open scoped ENNReal
variable {lo up : ℝ}
local instance g24PhysicalTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance g24PhysicalMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g24PhysicalBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩

private theorem measurable_raw_inverse :
    Measurable NlsGge.ThirdConsultation.I.physicalOfSequence := by
  have heq : NlsGge.ThirdConsultation.I.physicalOfSequence =
      NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38.cleanΦinv :=
    funext fun z => (NlsGge.ThirdConsultation.I.actual_inverse_eq_physicalOfSequence z).symm
  rw [heq]
  exact NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38.measurable_cleanΦinv

/-- The physical subtype inclusion is measurable for its transported topology. -/
theorem G24_measurable_physicalVal (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    Measurable (fun u : PhysicalGeomE b d s => u.val) := by
  have hp : Continuous (physicalGeomToE b d s) := continuous_induced_dom
  have hm := measurable_raw_inverse.comp ((measurable_geomCoordinates b d s).comp
    ((geomWeightedHomeo b hb d s).continuous.measurable.comp hp.measurable))
  convert hm using 1
  funext u
  dsimp only [Function.comp_apply]
  rw [geomWeightedHomeo_actualPhi]
  change u.val = NlsGge.ThirdConsultation.I.physicalOfSequence
    (actualPhi (geomPhys b hb d s (physicalGeomToE b d s u)))
  rw [geomPhys_physicalGeomToE, NlsUnit.unit_inverse_on_L2]
  exact (NlsGge.GKDefinitionDesign.G6013.2.2.2.2.1 u.val).symm

/-- Reflected actions and Circle phases of gamma have the exact PW × Haar law. -/
theorem G24_gamma_joint (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) :
    (gamma b d s).map (NlsTwo.reflectedActionAngles ∘ geomCoordinates b d s) =
      (PW b d).prod NlsTwo.circlePhaseLaw := by
  rw [← Measure.map_map NlsTwo.measurable_reflectedActionAngles
    (measurable_geomCoordinates b d s), gamma_coordinates b d s hs,
    G24_gaussian_reflected_joint]

/-- The same inverse of G19 reconstructs the field from its polar coordinates. -/
theorem G24_inverse_reconstruction (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (z : GeomE b d s) :
    inverseActionAngle (NlsTwo.reflectedActionAngles (geomCoordinates b d s z)) =
      (geomInversePhysicalLift b hb d s z).val := by
  change NlsTwo.inverseReflectedPolar
    (NlsTwo.reflectedActionAngles (geomCoordinates b d s z)) = _
  rw [NlsTwo.inverseReflectedPolar_actionAngles,
    geomInversePhysicalLift_eq_actualPhiInv]
  exact NlsUnit.unit_inverse_on_L2
    (seqToLp38 (geomCoordinates b d s z) (geomCoordinates_mem_sobolev b hb d s 0 z))

/-- G19's original Gaussian weight is literally the action-only G23 weight. -/
theorem G24_candidateWeight_action (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs' : s < 3 / 4) (z : GeomE b d s) :
    geomCandidateWeight b hb d s z =
      Real.exp (-Rcl b d.val (fun m => ‖geomCoordinates b d s z (-m)‖ ^ 2)) := by
  have hPhi : actualPhi (geomInversePhysicalLift b hb d s z).val =
      seqToLp38 (geomCoordinates b d s z) (geomCoordinates_mem_sobolev b hb d s 0 z) := by
    rw [geomInversePhysicalLift_eq_actualPhiInv]
    exact NlsGge.GKDefinitionDesign.G6013.2.2.2.2.2 _
  have hR := geomRemainder_eq_Rcl b hb d s hs'
    ((geomWeightedHomeo b hb d s).symm z)
  change actualPhi (geomPhys b hb d s ((geomWeightedHomeo b hb d s).symm z)) = _ at hPhi
  rw [hPhi] at hR
  exact congrArg (fun r : ℝ => Real.exp (-r)) hR

/-- The action integrand is integrable before its real integral is used. -/
theorem G24_integrable_actionWeight (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) :
    Integrable (fun E => Real.exp (-Rcl b d.val E)) (PW b d) := by
  apply (integrable_const (1 : ℝ)).mono'
    (G23_iii b hb d).1.neg.exp.aestronglyMeasurable
  filter_upwards [(G23_i b d).2] with E hE
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((G23_iii b hb d).2 E hE).1)

/-- Measurable Fubini for the action-only weight and normalized product Haar. -/
theorem G24_action_integral_prod (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) :
    (∫ p : (ℤ → ℝ) × (ℤ → Circle), Real.exp (-Rcl b d.val p.1)
      ∂(PW b d).prod NlsTwo.circlePhaseLaw) =
      ∫ E, Real.exp (-Rcl b d.val E) ∂PW b d := by
  rw [integral_prod _ ((G24_integrable_actionWeight b hb d).comp_fst NlsTwo.circlePhaseLaw)]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- The normalizer is exactly G19's already identified Fourier normalizer. -/
theorem G24_normalizer (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) :
    geomCandidateZ b hb d s = ∫ E, Real.exp (-Rcl b d.val E) ∂PW b d := by
  have hI : Integrable (fun p : (ℤ → ℝ) × (ℤ → Circle) =>
      Real.exp (-Rcl b d.val p.1))
      ((gamma b d s).map (NlsTwo.reflectedActionAngles ∘ geomCoordinates b d s)) := by
    rw [G24_gamma_joint b d s hs]
    exact (G24_integrable_actionWeight b hb d).comp_fst NlsTwo.circlePhaseLaw
  rw [← G24_action_integral_prod b hb d, ← G24_gamma_joint b d s hs,
    integral_map (NlsTwo.measurable_reflectedActionAngles.comp
      (measurable_geomCoordinates b d s)).aemeasurable hI.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (G24_candidateWeight_action b hb d s hs'))

private theorem map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA),
    withDensity_apply _ hA, setLIntegral_map hA hg hf]
  rfl

/-- The normalized Gaussian joint image factors into the weighted SAME PW and Haar. -/
theorem G24_weighted_joint (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) :
    ((gamma b d s).withDensity (fun z =>
      ENNReal.ofReal (geomCandidateWeight b hb d s z / geomCandidateZ b hb d s))).map
      (NlsTwo.reflectedActionAngles ∘ geomCoordinates b d s) =
    ((PW b d).withDensity (fun E =>
      ENNReal.ofReal (Real.exp (-Rcl b d.val E) / geomCandidateZ b hb d s))).prod
        NlsTwo.circlePhaseLaw := by
  let g : (ℤ → ℝ) × (ℤ → Circle) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-Rcl b d.val p.1) / geomCandidateZ b hb d s)
  have hg : Measurable g :=
    ((((G23_iii b hb d).1.comp measurable_fst).neg.exp.div_const _).ennreal_ofReal)
  have heq : (fun z : GeomE b d s =>
      ENNReal.ofReal (geomCandidateWeight b hb d s z / geomCandidateZ b hb d s)) =
      g ∘ (NlsTwo.reflectedActionAngles ∘ geomCoordinates b d s) := by
    funext z
    exact congrArg (fun t : ℝ => ENNReal.ofReal (t / geomCandidateZ b hb d s))
      (G24_candidateWeight_action b hb d s hs' z)
  rw [heq, map_density_comp _ (NlsTwo.measurable_reflectedActionAngles.comp
    (measurable_geomCoordinates b d s)) hg, G24_gamma_joint b d s hs]
  exact (prod_withDensity_left
    (((G23_iii b hb d).1.neg.exp.div_const _).ennreal_ofReal)).symm

/-- Normalizing the existing Gaussian weight commutes with withDensity. -/
theorem G24_normalized_gamma (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs' : s < 3 / 4) :
    (gamma b d s).withDensity (fun z =>
      ENNReal.ofReal (geomCandidateWeight b hb d s z / geomCandidateZ b hb d s)) =
      ENNReal.ofReal ((geomCandidateZ b hb d s)⁻¹) •
        (gamma b d s).withDensity (fun z => ENNReal.ofReal (geomCandidateWeight b hb d s z)) := by
  have hZ := geomCandidateZ_pos b hb d s hs'
  rw [← withDensity_smul _ (continuous_geomCandidateWeight b hb d s hs').measurable.ennreal_ofReal]
  congr 1
  funext z
  change ENNReal.ofReal (_ / _) = ENNReal.ofReal ((geomCandidateZ b hb d s)⁻¹) * _
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]

/-- G19's candidate law in L² is the image of its normalized original density. -/
theorem G24_candidateLaw_L2_density (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs' : s < 3 / 4) :
    (geomCandidateLaw b hb d s).map (fun u : PhysicalGeomE b d s => u.val) =
      ((gamma b d s).withDensity (fun z =>
        ENNReal.ofReal (geomCandidateWeight b hb d s z / geomCandidateZ b hb d s))).map
          (fun z => (geomInversePhysicalLift b hb d s z).val) := by
  have hm := G24_measurable_physicalVal b hb d s
  have hi := (continuous_geomInversePhysicalLift b hb d s).measurable
  have hmi : Measurable (fun z : GeomE b d s =>
      (geomInversePhysicalLift b hb d s z).val) := hm.comp hi
  rw [G24_normalized_gamma b hb d s hs', Measure.map_smul _ hmi.aemeasurable]
  unfold geomCandidateLaw
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hi]
  rfl

/-- G19's same Fourier target, in physical L², is the frozen action-angle mixture. -/
theorem G24_law (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) :
    (geomCandidateLaw b hb d s).map (fun u : PhysicalGeomE b d s => u.val) =
      Measure.map inverseActionAngle
        (((PW b d).withDensity (fun E =>
          ENNReal.ofReal (Real.exp (-Rcl b d.val E) / geomCandidateZ b hb d s))).prod
            NlsTwo.circlePhaseLaw) := by
  rw [G24_candidateLaw_L2_density b hb d s hs']
  have heq : (fun z => (geomInversePhysicalLift b hb d s z).val) =
      inverseActionAngle ∘ (NlsTwo.reflectedActionAngles ∘ geomCoordinates b d s) :=
    (funext (G24_inverse_reconstruction b hb d s)).symm
  rw [heq, ← Measure.map_map G23_ii.1
    (NlsTwo.measurable_reflectedActionAngles.comp (measurable_geomCoordinates b d s)),
    G24_weighted_joint b hb d s hs hs']

end LiebLiniger.FixedPeriod.Conditional.Nls004
