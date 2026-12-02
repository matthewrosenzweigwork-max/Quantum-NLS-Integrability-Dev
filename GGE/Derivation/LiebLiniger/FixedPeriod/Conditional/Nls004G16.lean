import LiebLiniger.FixedPeriod.Conditional.Nls004G21aEnergy
import LiebLiniger.FixedPeriod.Conditional.Nls004G21aB
import LiebLiniger.FixedPeriod.Conditional.Nls004G21aDet
import LiebLiniger.FixedPeriod.Conditional.Nls004G13b
import LiebLiniger.FixedPeriod.Conditional.Nls004G04b
import LiebLiniger.FixedPeriod.Conditional.Nls004G15b
import LiebLiniger.FixedPeriod.Conditional.Nls004G18
import NlsGge.Birkhoff.W10Localized38c

/-!
G16: localized unnormalized convergence for the original Fourier density.
Support only; source-aware independent review is required before acceptance.

The candidate normalizer is the Gaussian integral of exp(-R_V(Phi^{-1} z)).
The candidate law is its normalized weighted Gaussian image by the SAME inverse.
No Ramer density or global uniform integrability is assumed. The proof uses
actual finite-dimensional change of variables, the Energy full-series split,
G15 inverse branches, uniform real Jacobian control, and dominated convergence.
G19 still removes the cutoff and identifies the normalized Fourier laws.

Reuse: owner-provided imported NLS closure at 5f82a1b1c9ff8f6569756bbc4e8d9dca0a573775,
W10Localized38 and W10Localized38f; no public redistribution license inferred.
Mathlib integral_map, integral_exp_pos and withDensity integration are read from
Apache-2.0 mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

Binders: b>0 is the geometric scale; d has positive bounded base coefficients;
s<3/4 is the remainder continuity/nonnegativity range. The Gaussian carrier law
is G04b's gamma (its coordinate identification additionally requires s>1/2).
The physical carrier uses G13's transported E_s topology and its Borel sigma
algebra. Tests below are bounded continuous functions on this physical carrier.
The final geom_G16 statement is the localized unnormalized test limit for
the original f_N. It assumes no probability-density convergence theorem.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot NlsGge.Birkhoff NlsGge.Weights NlsGge.Ramer
open NlsGge.ThirdConsultation.PDE NlsGge.ThirdConsultation.Common
open MeasureTheory Filter Topology NlsGge.Ramer.General
open scoped ENNReal BoundedContinuousFunction
variable {lo up : ℝ}

local instance g16PhysicalTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance g16PhysicalMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g16PhysicalBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩

/-- The actual inverse reflected Fourier map, with its literal physical subtype. -/
def geomPhysicalLift (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) : PhysicalGeomE b d s :=
  ⟨geomPhys b hb d s x, by
    rw [geomPhys_fourier]
    exact x.property⟩

theorem physicalGeomToE_geomPhysicalLift (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    physicalGeomToE b d s (geomPhysicalLift b hb d s x) = x := by
  apply Subtype.ext
  exact geomPhys_fourier b hb d s x

theorem continuous_geomPhysicalLift (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    Continuous (geomPhysicalLift b hb d s) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => physicalGeomToE b d s (geomPhysicalLift b hb d s x))
  have heq : (fun x : GeomE b d s =>
      physicalGeomToE b d s (geomPhysicalLift b hb d s x)) = id :=
    funext (physicalGeomToE_geomPhysicalLift b hb d s)
  rw [heq]
  exact continuous_id

/-- The physical lift of the same inverse Birkhoff map of G12. -/
def geomInversePhysicalLift (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (z : GeomE b d s) : PhysicalGeomE b d s :=
  geomPhysicalLift b hb d s ((geomWeightedHomeo b hb d s).symm z)

theorem continuous_geomInversePhysicalLift (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    Continuous (geomInversePhysicalLift b hb d s) :=
  (continuous_geomPhysicalLift b hb d s).comp (geomWeightedHomeo b hb d s).symm.continuous

theorem geomInversePhysicalLift_eq_actualPhiInv (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (z : GeomE b d s) :
    (geomInversePhysicalLift b hb d s z).val =
      actualPhiInv (seqToLp38 (geomCoordinates b d s z)
        (geomCoordinates_mem_sobolev b hb d s 0 z)) := by
  apply fourierSeq38_injective
  change fourierSeq38 (geomPhys b hb d s ((geomWeightedHomeo b hb d s).symm z)) = _
  rw [geomPhys_fourier, geomWeightedHomeo_symm_actualPhiInv]

/-- Literal exp(-R_V(Phi^{-1} z)); R_V is G13's absolutely convergent remainder. -/
def geomCandidateWeight (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (z : GeomE b d s) : ℝ :=
  Real.exp (-geomRemainder b d.val (geomInversePhysicalLift b hb d s z).val)

theorem continuous_geomCandidateWeight (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4) :
    Continuous (geomCandidateWeight b hb d s) :=
  (((continuous_geomRemainder_geomPhys b hb d s hs).comp
    (geomWeightedHomeo b hb d s).symm.continuous).neg.rexp)

theorem geomCandidateWeight_bounds (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4) (z : GeomE b d s) :
    0 < geomCandidateWeight b hb d s z ∧ geomCandidateWeight b hb d s z ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (geomRemainder_nonneg b hb d s hs _)

theorem integrable_geomCandidateWeight (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4) :
    Integrable (geomCandidateWeight b hb d s) (gamma b d s) := by
  apply Integrable.of_bound (continuous_geomCandidateWeight b hb d s hs).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (geomCandidateWeight_bounds b hb d s hs z).1]
    exact (geomCandidateWeight_bounds b hb d s hs z).2

/-- Z(V) is defined by the displayed candidate integral, before any Fourier limit. -/
def geomCandidateZ (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) : ℝ :=
  ∫ z, geomCandidateWeight b hb d s z ∂gamma b d s

theorem geomCandidateZ_pos (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4) :
    0 < geomCandidateZ b hb d s :=
  integral_exp_pos (integrable_geomCandidateWeight b hb d s hs)

/-- The normalized weighted Gaussian image under the actual inverse map.
This definition precedes Fourier convergence; the unlocalized normalized-law
identification remains G19. The localized unnormalized identity is geom_G16. -/
def geomCandidateLaw (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    Measure (PhysicalGeomE b d s) :=
  ENNReal.ofReal (geomCandidateZ b hb d s)⁻¹ •
    ((gamma b d s).withDensity (fun z => ENNReal.ofReal (geomCandidateWeight b hb d s z))).map
      (geomInversePhysicalLift b hb d s)

/-- The candidate exactly has the required unnormalized test integral.
This is the limit-identification step only; it needs no geometric Ramer theorem. -/
theorem geomCandidateLaw_integral (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4)
    (G : PhysicalGeomE b d s →ᵇ ℝ) :
    (∫ z, G (geomInversePhysicalLift b hb d s z) * geomCandidateWeight b hb d s z
      ∂gamma b d s) = geomCandidateZ b hb d s * ∫ u, G u ∂geomCandidateLaw b hb d s := by
  have hZ := geomCandidateZ_pos b hb d s hs
  have hw := (continuous_geomCandidateWeight b hb d s hs).measurable.ennreal_ofReal
  have hm := (continuous_geomInversePhysicalLift b hb d s).measurable
  rw [geomCandidateLaw, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le),
    smul_eq_mul, integral_map hm.aemeasurable G.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (geomCandidateWeight_bounds b hb d s hs _).1.le, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => mul_comm _ _


/-- The candidate has total mass one, proved before interpreting its test integrals. -/
theorem geomCandidateLaw_probability (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4) :
    IsProbabilityMeasure (geomCandidateLaw b hb d s) := by
  have hZ := geomCandidateZ_pos b hb d s hs
  have hm := (continuous_geomInversePhysicalLift b hb d s).measurable
  refine ⟨?_⟩
  rw [geomCandidateLaw, Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_geomCandidateWeight b hb d s hs)
      (Filter.Eventually.of_forall fun z => (geomCandidateWeight_bounds b hb d s hs z).1.le),
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
  change ENNReal.ofReal ((geomCandidateZ b hb d s)⁻¹ * geomCandidateZ b hb d s) = 1
  rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- The reflected plane coordinates have the exact original Fourier Gaussian law. -/
theorem gamma_planeOfSeq (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) :
    (gamma b d s).map (fun x => planeOfSeq38 N (geomCoordinates b d s x)) = gammaN b d N := by
  have hm : Measurable (fun x : GeomE b d s =>
      fun i : Fin (2 * N + 1) => geomCoordinates b d s x (modeIndex N i)) :=
    Measurable.of_eval (fun i => (geomCoordinate_continuous b d s _).measurable)
  change (gamma b d s).map (reflectPlane N ∘ (fun x : GeomE b d s =>
    fun i : Fin (2 * N + 1) => geomCoordinates b d s x (modeIndex N i))) = _
  rw [← Measure.map_map (NlsGge.Measure.measurable_reflectPlane N) hm,
    gamma_finite_marginal b d s hs N]
  exact NlsGge.Measure.fourierPlaneGaussian_map_reflectPlane N (rate b d.val) (fun n => by
    simp only [rate, V, Int.cast_neg, mul_neg, weight_even])

/-- The physical field in G16 is literally F^{-1}(P_N x), with the correct minus reflection. -/
theorem geomPhys_projection_eq_planeL2 (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) (x : GeomE b d s) :
    geomPhys b hb d s (geomProjection b d s N x) =
      planeL2 N (planeOfSeq38 N (geomCoordinates b d s x)) := by
  apply fourierSeq38_injective
  rw [geomPhys_fourier]
  funext n
  rw [geomProjection_apply, fourierSeq38_planeOfSeq38]

/-- The original finite-section density on the common geometric Gaussian space. -/
def geomDensityOnE (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) : ℝ :=
  geomFourierDensity b d.val N (planeOfSeq38 N (geomCoordinates b d s x))

/-- G06's common-space identity for the literal G16 density, including integrability. -/
theorem geomDensityOnE_integral (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    Integrable (geomDensityOnE b d s N) (gamma b d s) ∧
      (∫ x, geomDensityOnE b d s N x ∂gamma b d s) = relativeZ b d.val N := by
  have := isProbabilityMeasure_nuN lo up b hb d.property.1 d.property.2.1 d N
  obtain ⟨hi, he⟩ := geomFourierDensity_test_identity b lo up hb d.property.1
    d.property.2.1 d N (fun _ => 1) (integrable_const 1)
  simp only [mul_one] at hi he
  have hm : Measurable (fun x : GeomE b d s => planeOfSeq38 N (geomCoordinates b d s x)) :=
    (measurable_planeOfSeq38 N).comp (measurable_geomCoordinates b d s)
  have hmp : MeasurePreserving (fun x : GeomE b d s =>
      planeOfSeq38 N (geomCoordinates b d s x)) (gamma b d s) (gammaN b d N) :=
    ⟨hm, gamma_planeOfSeq b d s hs N⟩
  refine ⟨(hmp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  have hg : AEStronglyMeasurable (geomFourierDensity b d.val N)
      ((gamma b d s).map (fun x => planeOfSeq38 N (geomCoordinates b d s x))) := by
    rw [gamma_planeOfSeq b d s hs N]
    exact hi.aestronglyMeasurable
  change (∫ x, geomFourierDensity b d.val N (planeOfSeq38 N (geomCoordinates b d s x))
    ∂gamma b d s) = _
  rw [← integral_map hm.aemeasurable hg, gamma_planeOfSeq b d s hs N, he]
  simp

/-- Along the actual G15 branch, the localized remainder-weighted numerator converges.
This is a pointwise branch lemma, not convergence of the original Gaussian integrals.
Only continuity of chi is used; no unlisted bound on the cutoff is inserted. -/
theorem geom_localized_inverse_branch_limit (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4)
    (chi : PhysicalGeomE b d s → ℝ) (hchi : Continuous chi)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (z : GeomE b d s) :
    ∃ xN : ℕ → GeomE b d s,
      (∀ᶠ N in atTop, geomProjection b d s N (xN N) = xN N ∧
        geomProjection b d s N (geomWeightedHomeo b hb d s (xN N)) = geomProjection b d s N z) ∧
      Tendsto xN atTop (𝓝 ((geomWeightedHomeo b hb d s).symm z)) ∧
      Tendsto (fun N => F (geomPhysicalLift b hb d s (xN N)) *
        chi (geomPhysicalLift b hb d s (xN N)) *
        Real.exp (-geomRemainder b d.val (geomPhys b hb d s (xN N)))) atTop
        (𝓝 (F (geomInversePhysicalLift b hb d s z) *
          chi (geomInversePhysicalLift b hb d s z) * geomCandidateWeight b hb d s z)) := by
  obtain ⟨xN, hsol, hlim⟩ := geom_exists_finite_section_inverse b hb d s
    ((geomWeightedHomeo b hb d s).symm z)
  have hc : Continuous (fun x : GeomE b d s =>
      F (geomPhysicalLift b hb d s x) * chi (geomPhysicalLift b hb d s x) *
        Real.exp (-geomRemainder b d.val (geomPhys b hb d s x))) :=
    ((F.continuous.comp (continuous_geomPhysicalLift b hb d s)).mul
      (hchi.comp (continuous_geomPhysicalLift b hb d s))).mul
      (continuous_geomRemainder_geomPhys b hb d s hs).neg.rexp
  refine ⟨xN, ?_, hlim, (hc.tendsto _).comp hlim⟩
  simpa only [Homeomorph.apply_symm_apply] using hsol


/-- Manuscript paper/v2.tex:1581-1584: chi_R(u)=chi(norm_H2(u)/R).
CutoffProfile38 records exactly continuity on [0,infinity), nonincrease,
range [0,1], value 1 on [0,1], and value 0 on [2,infinity).
The TASKS.md summary omitted the range; it is part of the standing source definition.
G13's geomPhys_sobolev_norm identifies this norm with the physical H2 norm. -/
def geomChiR (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (chi : ℝ → ℝ) (R : ℝ) (u : PhysicalGeomE b d s) : ℝ :=
  chi (‖geomIota b hb d s 2 (physicalGeomToE b d s u)‖ / R)

theorem continuous_geomChiR (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R) :
    Continuous (geomChiR b hb d s chi R) := by
  have hp : Continuous (physicalGeomToE b d s) := continuous_induced_dom
  exact hchi.continuousOn.comp_continuous
    (((continuous_geomIota b hb d s 2).comp hp).norm.div_const R)
    (fun u => div_nonneg (norm_nonneg _) hR.le)

theorem geomChiR_mem_Icc (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (u : PhysicalGeomE b d s) : geomChiR b hb d s chi R u ∈ Set.Icc (0 : ℝ) 1 :=
  hchi.mem_Icc _ (div_nonneg (norm_nonneg _) hR.le)

theorem abs_geomChiR_le_one (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (u : PhysicalGeomE b d s) : |geomChiR b hb d s chi R u| ≤ 1 := by
  rw [abs_of_nonneg (geomChiR_mem_Icc b hb d s chi hchi R hR u).1]
  exact (geomChiR_mem_Icc b hb d s chi hchi R hR u).2

theorem geomChiR_eq_one (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (u : PhysicalGeomE b d s)
    (hu : ‖geomIota b hb d s 2 (physicalGeomToE b d s u)‖ ≤ R) :
    geomChiR b hb d s chi R u = 1 :=
  hchi.eq_one _ (div_nonneg (norm_nonneg _) hR.le) ((div_le_one hR).mpr hu)

theorem geomChiR_eq_zero (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (u : PhysicalGeomE b d s)
    (hu : 2 * R ≤ ‖geomIota b hb d s 2 (physicalGeomToE b d s u)‖) :
    geomChiR b hb d s chi R u = 0 :=
  hchi.eq_zero _ ((le_div_iff₀ hR).mpr hu)

/-- The source cutoff as a bounded continuous physical test. -/
def geomChiRBCF (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R) :
    PhysicalGeomE b d s →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨geomChiR b hb d s chi R, continuous_geomChiR b hb d s chi hchi R hR⟩ 1 (fun u v => by
      have hu := geomChiR_mem_Icc b hb d s chi hchi R hR u
      have hv := geomChiR_mem_Icc b hb d s chi hchi R hR v
      change |geomChiR b hb d s chi R u - geomChiR b hb d s chi R v| ≤ 1
      rw [abs_le]
      constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2])

/-- Limit identification for the literal localized test, without any Ramer density. -/
theorem geomCandidateLaw_localized_integral (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) :
    (∫ z, F (geomInversePhysicalLift b hb d s z) *
      geomChiR b hb d s chi R (geomInversePhysicalLift b hb d s z) *
      geomCandidateWeight b hb d s z ∂gamma b d s) =
      geomCandidateZ b hb d s * ∫ u, F u * geomChiR b hb d s chi R u
        ∂geomCandidateLaw b hb d s :=
  geomCandidateLaw_integral b hb d s hs (F * geomChiRBCF b hb d s chi hchi R hR)

/-- Every original localized finite-section test is genuinely integrable. -/
theorem integrable_geomLocalized (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi)
    (R : ℝ) (hR : 0 < R) (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) :
    Integrable (fun x : GeomE b d s =>
      F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomChiR b hb d s chi R (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomDensityOnE b d s N x) (gamma b d s) := by
  have hp := (continuous_geomPhysicalLift b hb d s).comp (geomProjection b d s N).continuous
  apply Integrable.bdd_mul (c := ‖F‖) (geomDensityOnE_integral b hb d s hs N).1
    ((F.continuous.comp hp).mul ((continuous_geomChiR b hb d s chi hchi R hR).comp hp)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomChiR b hb d s chi R (geomPhysicalLift b hb d s (geomProjection b d s N x))‖ ≤ ‖F‖
    rw [norm_mul, Real.norm_eq_abs (geomChiR b hb d s chi R _)]
    exact (mul_le_mul (F.norm_coe_le_norm _) (abs_geomChiR_le_one b hb d s chi hchi R hR _)
      (abs_nonneg _) (norm_nonneg F)).trans_eq (mul_one _)


/-- The actual finite Gaussian quadratic form, with complex rates and no factor 1/2. -/
def geomPlaneQuadratic (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (z : FourierPlane N) : ℝ :=
  ∑ i : Fin (2 * N + 1), rate b d.val (modeIndex N i) * ‖z i‖ ^ 2

/-- Extend the local inverse integrand by zero outside the image, as in W10. -/
def geomPlanePush (N : ℕ) (phi : FourierPlane N → FourierPlane N)
    (U : Set (FourierPlane N)) (psi : U → ℝ) : FourierPlane N → ℝ :=
  Function.extend (U.domRestrict phi) psi 0

theorem geomPlanePush_apply (N : ℕ) (phi : FourierPlane N → FourierPlane N)
    (U : Set (FourierPlane N)) (hinj : Set.InjOn phi U) (psi : U → ℝ)
    (x : FourierPlane N) (hx : x ∈ U) :
    geomPlanePush N phi U psi (phi x) = psi ⟨x, hx⟩ :=
  hinj.injective.extend_apply psi 0 ⟨x, hx⟩

theorem geomPlanePush_eq_zero (N : ℕ) (phi : FourierPlane N → FourierPlane N)
    (U : Set (FourierPlane N)) (psi : U → ℝ) (z : FourierPlane N) (hz : z ∉ phi '' U) :
    geomPlanePush N phi U psi z = 0 := by
  unfold geomPlanePush
  rw [Function.extend_apply']
  · rfl
  · rintro ⟨a, ha⟩
    exact hz ⟨a, a.2, ha⟩

theorem measurable_geomPlanePush (N : ℕ) (phi : FourierPlane N → FourierPlane N)
    (phi' : FourierPlane N → FourierPlane N →L[ℝ] FourierPlane N)
    (U : Set (FourierPlane N)) (hU : MeasurableSet U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt phi (phi' x) U x) (hinj : Set.InjOn phi U)
    (psi : U → ℝ) (hpsi : Measurable psi) : Measurable (geomPlanePush N phi U psi) :=
  (measurableEmbedding_of_fderivWithin hU hd hinj).measurable_extend hpsi measurable_const

/-- The finite-dimensional real change-of-variables identity for the exact gammaN.
This universal calculus lemma is NOT G16 conditional on an assumed local-limit
provider: phi is an arbitrary finite-dimensional differentiable injection here.
The G16 application must still discharge its conditions for the actual finite map.
The integral identity itself is valid for totalized Bochner integrals (as in the
pinned Jacobian theorem); integrability of the original G16 tests was proved above. -/
theorem geomPlane_localCoV (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (phi : FourierPlane N → FourierPlane N)
    (phi' : FourierPlane N → FourierPlane N →L[ℝ] FourierPlane N)
    (U : Set (FourierPlane N)) (hU : MeasurableSet U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt phi (phi' x) U x) (hinj : Set.InjOn phi U)
    (hdet : ∀ x ∈ U, (phi' x).det ≠ 0)
    (H : FourierPlane N → ℝ) (hHU : ∀ x, x ∉ U → H x = 0) :
    (∫ x, H x * Real.exp (-(geomPlaneQuadratic b d N (phi x) - geomPlaneQuadratic b d N x))
      ∂gammaN b d N) =
      ∫ z, geomPlanePush N phi U (fun x => H x / |(phi' x).det|) z ∂gammaN b d N := by
  let rho : FourierPlane N → ℝ := fun x =>
    (∏ i : Fin (2 * N + 1), rate b d.val (modeIndex N i) / Real.pi) *
      Real.exp (-geomPlaneQuadratic b d N x)
  have hrhom : Measurable (fun x => ENNReal.ofReal (rho x)) := by
    dsimp only [rho, geomPlaneQuadratic]
    fun_prop
  have hrho0 : ∀ x, 0 < rho x := fun x => mul_pos
    (Finset.prod_pos (fun i _ => div_pos (geomRate_pos b d _) Real.pi_pos)) (Real.exp_pos _)
  have hW : ∀ g : FourierPlane N → ℝ, (∫ x, g x ∂gammaN b d N) =
      ∫ x, rho x * g x ∂planeVolume N := by
    intro g
    rw [gammaN_density]
    change (∫ x, g x ∂(planeVolume N).withDensity (fun x => ENNReal.ofReal (rho x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hrhom
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hrho0 _).le, smul_eq_mul]
  have hrhophi : ∀ x, rho x *
      Real.exp (-(geomPlaneQuadratic b d N (phi x) - geomPlaneQuadratic b d N x)) = rho (phi x) := by
    intro x
    dsimp only [rho]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hW, hW]
  have hmul : ∀ x, rho x * (H x *
      Real.exp (-(geomPlaneQuadratic b d N (phi x) - geomPlaneQuadratic b d N x))) =
        H x * rho (phi x) := by
    intro x
    rw [← hrhophi]
    ring
  simp only [hmul]
  let Psi := geomPlanePush N phi U (fun x => H x / |(phi' x).det|)
  have hU0 : (∫ x, H x * rho (phi x) ∂planeVolume N) =
      ∫ x in U, H x * rho (phi x) ∂planeVolume N := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hHU x hx, zero_mul])
  have : (planeVolume N).IsAddHaarMeasure := by unfold planeVolume; infer_instance
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (planeVolume N) hU hd hinj
    (fun z => rho z * Psi z)
  have hcongr : (∫ x in U, |(phi' x).det| • (rho (phi x) * Psi (phi x)) ∂planeVolume N) =
      ∫ x in U, H x * rho (phi x) ∂planeVolume N := by
    refine setIntegral_congr_fun hU (fun x hx => ?_)
    simp only [smul_eq_mul]
    rw [show Psi (phi x) = H x / |(phi' x).det| from geomPlanePush_apply N phi U hinj _ x hx]
    have h0 : |(phi' x).det| ≠ 0 := abs_ne_zero.mpr (hdet x hx)
    field_simp
  have hsupp : (∫ z in phi '' U, rho z * Psi z ∂planeVolume N) =
      ∫ z, rho z * Psi z ∂planeVolume N := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [show Psi z = 0 from geomPlanePush_eq_zero N phi U _ z hz, mul_zero]
  rw [hU0, ← hcongr, ← hcov, hsupp]

/-- The inverse-Jacobian bound two gives the required finite transformed bound. -/
theorem geomPlanePush_bound (N : ℕ) (phi : FourierPlane N → FourierPlane N)
    (U : Set (FourierPlane N)) (hinj : Set.InjOn phi U)
    (D H : FourierPlane N → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ x ∈ U, |H x| ≤ M) (hD : ∀ x ∈ U, |D x|⁻¹ ≤ 2) (z : FourierPlane N) :
    |geomPlanePush N phi U (fun x => H x / |D x|) z| ≤ 2 * M := by
  by_cases hz : z ∈ phi '' U
  · obtain ⟨x, hx, rfl⟩ := hz
    rw [geomPlanePush_apply N phi U hinj _ x hx, abs_div, abs_abs, div_eq_mul_inv]
    exact (mul_le_mul (hH x hx) (hD x hx) (inv_nonneg.mpr (abs_nonneg _)) hM).trans_eq (mul_comm _ _)
  · rw [geomPlanePush_eq_zero N phi U _ z hz, abs_zero]
    exact mul_nonneg (by norm_num) hM


/-- Coordinate model of the actual finite map. The bounded base d is used only
as a finite-dimensional coordinate carrier; no bound on geom b d is asserted. -/
def geomPlaneMap (d : BoundedCoefficients lo up) (s : ℝ) (hs1 : s ≤ 1) (N : ℕ)
    (z : FourierPlane N) : FourierPlane N :=
  (actualCMHeadCoord d N).toContinuousLinearEquiv
    (actualBirkhoffInput38.TNfin38 actualOneSmoothingInput38 d hs1 N
      ((actualCMHeadCoord d N).toContinuousLinearEquiv.symm z))

/-- The slightly larger open H2 ball in the same finite coordinate model. -/
def geomPlaneBall (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) (R : ℝ) :
    Set (FourierPlane N) :=
  (actualCMHeadCoord d N).toContinuousLinearEquiv.symm ⁻¹' ballU38 d s N R

theorem isOpen_geomPlaneBall (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) (R : ℝ) :
    IsOpen (geomPlaneBall d s N R) :=
  (isOpen_ballU38 d s N R).preimage (actualCMHeadCoord d N).toContinuousLinearEquiv.symm.continuous

/-- Same actual finite compression, by the coefficient-free W07 intertwining. -/
theorem geomPlaneMap_same_actual (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) (N : ℕ) (z : FourierPlane N) :
    headEquiv d s N ((actualCMHeadCoord d N).symm (geomPlaneMap d s hs1 N z)) =
      actualBirkhoffInput38.TN N (headEquiv d s N ((actualCMHeadCoord d N).symm z)) := by
  change headEquiv d s N ((actualCMHeadCoord d N).symm
    ((actualCMHeadCoord d N) (actualBirkhoffInput38.TNfin38 actualOneSmoothingInput38 d hs1 N
      ((actualCMHeadCoord d N).symm z)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact actualBirkhoffInput38.headEquiv_TNfin38 actualOneSmoothingInput38 d hs1 N _

theorem fderiv_geomPlaneMap (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) (N : ℕ) (z : FourierPlane N) :
    fderiv ℝ (geomPlaneMap d s hs1 N) z =
      (actualCMHeadCoord d N).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ (actualBirkhoffInput38.TNfin38 actualOneSmoothingInput38 d hs1 N)
          ((actualCMHeadCoord d N).toContinuousLinearEquiv.symm z)).comp
            (actualCMHeadCoord d N).toContinuousLinearEquiv.symm.toContinuousLinearMap) := by
  let e := (actualCMHeadCoord d N).toContinuousLinearEquiv
  have h := (actualBirkhoffInput38.hasFDerivAt_TNfin38 actualOneSmoothingInput38 d hs1 N
    (e.symm z)).differentiableAt.hasFDerivAt
  exact (e.hasFDerivAt.comp z (h.comp z e.symm.hasFDerivAt)).fderiv

theorem hasFDerivAt_geomPlaneMap (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) (N : ℕ) (z : FourierPlane N) :
    HasFDerivAt (geomPlaneMap d s hs1 N) (fderiv ℝ (geomPlaneMap d s hs1 N) z) z := by
  let e := (actualCMHeadCoord d N).toContinuousLinearEquiv
  have h := (actualBirkhoffInput38.hasFDerivAt_TNfin38 actualOneSmoothingInput38 d hs1 N
    (e.symm z)).differentiableAt.hasFDerivAt
  exact (e.hasFDerivAt.comp z (h.comp z e.symm.hasFDerivAt)).differentiableAt.hasFDerivAt

/-- Real Jacobians are invariant under the finite coordinate change. -/
theorem det_geomPlaneMap (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) (N : ℕ) (z : FourierPlane N) :
    (fderiv ℝ (geomPlaneMap d s hs1 N) z).det =
      (fderiv ℝ (actualBirkhoffInput38.TNfin38 actualOneSmoothingInput38 d hs1 N)
        ((actualCMHeadCoord d N).symm z)).det := by
  rw [fderiv_geomPlaneMap]
  exact LinearMap.det_conj
    (fderiv ℝ (actualBirkhoffInput38.TNfin38 actualOneSmoothingInput38 d hs1 N)
      ((actualCMHeadCoord d N).symm z)).toLinearMap (actualCMHeadCoord d N)

/-- G14 transferred to the actual finite Fourier map, with no geometric-coefficient
bound. It provides injectivity, inverse absolute Jacobian <=2, and uniform limit 1. -/
theorem geomPlaneMap_local_geometry (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) (R : ℝ) :
    (∀ᶠ N : ℕ in atTop, Set.InjOn (geomPlaneMap d s hs1 N) (geomPlaneBall d s N R) ∧
      ∀ z ∈ geomPlaneBall d s N R, (fderiv ℝ (geomPlaneMap d s hs1 N) z).det ≠ 0 ∧
        |(fderiv ℝ (geomPlaneMap d s hs1 N) z).det|⁻¹ ≤ 2) ∧
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ geomPlaneBall d s N R,
      abs (abs ((fderiv ℝ (geomPlaneMap d s hs1 N) z).det) - 1) < ε) := by
  obtain ⟨N0, hN0⟩ := actualBirkhoffInput38.eventually_injOn_ballU38 actualOneSmoothingInput38 d hs1 R
  have hd := actualBirkhoffInput38.eventually_det_ballU38 actualOneSmoothingInput38 d hs1 R
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop N0, hd.1] with N hN hdet
    refine ⟨?_, fun z hz => ?_⟩
    · intro z hz w hw hzw
      let e := (actualCMHeadCoord d N).toContinuousLinearEquiv
      change e (actualBirkhoffInput38.TNfin38 actualOneSmoothingInput38 d hs1 N (e.symm z)) =
        e (actualBirkhoffInput38.TNfin38 actualOneSmoothingInput38 d hs1 N (e.symm w)) at hzw
      exact e.symm.injective (hN0 N hN hz hw (e.injective hzw))
    · rw [det_geomPlaneMap]
      exact hdet _ hz
  · filter_upwards [hd.2 ε hε] with N hN z hz
    rw [det_geomPlaneMap]
    exact hN _ hz

/-- The exact weighted Gaussian change of variables instantiated at the actual
NLS finite map. The full-energy decomposition still has to identify H with the
localized physical numerator; this theorem does not assume that decomposition. -/
theorem geomActualPlane_localCoV (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : FourierPlane N → ℝ,
      (∀ x, x ∉ geomPlaneBall d s N R → H x = 0) →
      (∫ x, H x * Real.exp (-(geomPlaneQuadratic b d N (geomPlaneMap d s hs1 N x) -
        geomPlaneQuadratic b d N x)) ∂gammaN b d N) =
      ∫ z, geomPlanePush N (geomPlaneMap d s hs1 N) (geomPlaneBall d s N R)
        (fun x => H x / |(fderiv ℝ (geomPlaneMap d s hs1 N) x).det|) z ∂gammaN b d N := by
  filter_upwards [(geomPlaneMap_local_geometry d s hs1 R).1] with N hN
  intro H hH
  exact geomPlane_localCoV b d N _ _ _ (isOpen_geomPlaneBall d s N R).measurableSet
    (fun x _ => (hasFDerivAt_geomPlaneMap d s hs1 N x).hasFDerivWithinAt) hN.1
    (fun x hx => (hN.2 x hx).1) H hH

/-- The transformed finite-plane integrand, extended by zero outside the actual image. -/
def geomActualPlanePsi (d : BoundedCoefficients lo up) (s : ℝ) (hs1 : s ≤ 1)
    (R : ℝ) (N : ℕ) (H : FourierPlane N → ℝ) : FourierPlane N → ℝ :=
  geomPlanePush N (geomPlaneMap d s hs1 N) (geomPlaneBall d s N R)
    (fun x => H x / |(fderiv ℝ (geomPlaneMap d s hs1 N) x).det|)

/-- Actual finite-map change of variables coupled through the genuine geometric
Gaussian finite marginal. The remaining physical energy step must identify H;
no physical-energy assertion is a premise of this calculus theorem. -/
theorem geomActualPlane_localChange (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s ≤ 1) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : FourierPlane N → ℝ, Measurable H →
      (∀ x, x ∉ geomPlaneBall d s N R → H x = 0) →
      Measurable (geomActualPlanePsi d s hs1 R N H) ∧
      (∫ x : GeomE b d s, H (fun i => geomCoordinates b d s x (modeIndex N i)) *
        Real.exp (-(geomPlaneQuadratic b d N
          (geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s x (modeIndex N i))) -
            geomPlaneQuadratic b d N (fun i => geomCoordinates b d s x (modeIndex N i))))
        ∂gamma b d s) =
      ∫ x : GeomE b d s, geomActualPlanePsi d s hs1 R N H
        (fun i => geomCoordinates b d s x (modeIndex N i)) ∂gamma b d s := by
  filter_upwards [(geomPlaneMap_local_geometry d s hs1 R).1,
    geomActualPlane_localCoV b d s hs1 R] with N hgeom hcov
  intro H hH hHU
  have hphi : Continuous (geomPlaneMap d s hs1 N) :=
    continuous_iff_continuousAt.mpr (fun z => (hasFDerivAt_geomPlaneMap d s hs1 N z).continuousAt)
  have hQ : Continuous (geomPlaneQuadratic b d N) := by
    unfold geomPlaneQuadratic
    fun_prop
  have hD : Measurable (fun z : FourierPlane N => |(fderiv ℝ (geomPlaneMap d s hs1 N) z).det|) :=
    continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _))
  have hPsi : Measurable (geomActualPlanePsi d s hs1 R N H) :=
    measurable_geomPlanePush N _ _ _ (isOpen_geomPlaneBall d s N R).measurableSet
      (fun x _ => (hasFDerivAt_geomPlaneMap d s hs1 N x).hasFDerivWithinAt) hgeom.1 _
      ((hH.comp measurable_subtype_coe).div (hD.comp measurable_subtype_coe))
  refine ⟨hPsi, ?_⟩
  have hm : Measurable (fun x : GeomE b d s =>
      fun i : Fin (2 * N + 1) => geomCoordinates b d s x (modeIndex N i)) :=
    Measurable.of_eval (fun i => (geomCoordinate_continuous b d s _).measurable)
  have htransfer : ∀ g : FourierPlane N → ℝ, Measurable g →
      (∫ x : GeomE b d s, g (fun i => geomCoordinates b d s x (modeIndex N i)) ∂gamma b d s) =
        ∫ z, g z ∂gammaN b d N := by
    intro g hg
    have hg' : AEStronglyMeasurable g ((gamma b d s).map
        (fun x => fun i : Fin (2 * N + 1) => geomCoordinates b d s x (modeIndex N i))) := by
      rw [gamma_finite_marginal b d s hs N]
      exact hg.aestronglyMeasurable
    rw [← integral_map hm.aemeasurable hg', gamma_finite_marginal b d s hs N]
  have hG : Measurable (fun z => H z * Real.exp
      (-(geomPlaneQuadratic b d N (geomPlaneMap d s hs1 N z) - geomPlaneQuadratic b d N z))) :=
    hH.mul (((hQ.comp hphi).sub hQ).neg.rexp.measurable)
  calc _ = ∫ z, H z * Real.exp (-(geomPlaneQuadratic b d N (geomPlaneMap d s hs1 N z) -
        geomPlaneQuadratic b d N z)) ∂gammaN b d N := htransfer _ hG
    _ = ∫ z, geomActualPlanePsi d s hs1 R N H z ∂gammaN b d N := hcov H hHU
    _ = _ := (htransfer _ hPsi).symm

/-- Actual finite-map version of the displayed domination by twice the numerator bound. -/
theorem geomActualPlanePsi_bound (d : BoundedCoefficients lo up) (s : ℝ) (hs1 : s ≤ 1)
    (R : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ (H : FourierPlane N → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ geomPlaneBall d s N R, |H x| ≤ M) →
      ∀ z, |geomActualPlanePsi d s hs1 R N H z| ≤ 2 * M := by
  filter_upwards [(geomPlaneMap_local_geometry d s hs1 R).1] with N hN
  intro H M hM hH z
  exact geomPlanePush_bound N _ _ hN.1 _ H M hM hH (fun x hx => (hN.2 x hx).2) z

/-- The auxiliary bounded head and the genuine geometric cutoff have identical
complex coordinates. Only their finite-dimensional coordinate identification is used. -/
theorem geomPlane_head_coordinates (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) :
    eCoe38 d s (headToE d s N ((actualCMHeadCoord d N).symm
      (fun i => geomCoordinates b d s x (modeIndex N i)))) =
      geomCoordinates b d s (geomProjection b d s N x) := by
  funext n
  change cmCoord (headPt d N (geomCoordinates b d s x) : ActualCM d) n = _
  rw [cmCoord_headPt]
  exact (geomProjection_apply b d s N x n).symm

/-- Same-map compatibility of the finite map with the geometric weighted homeomorphism. -/
theorem geomPlaneMap_coordinates (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs1 : s ≤ 1) (N : ℕ) (x : GeomE b d s) :
    geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s x (modeIndex N i)) =
      (fun i => geomCoordinates b d s
        (geomWeightedHomeo b hb d s (geomProjection b d s N x)) (modeIndex N i)) := by
  funext i
  let v := headPt d N (geomCoordinates b d s x)
  let w : ECarrier38 d s := headToE d s N v
  have hi : modeIndex N i ∈ symmetricModes N :=
    (geom_mem_symmetricModes N _).mpr (abs_le.mpr (modeIndex_bounds N i))
  rw [geomWeightedHomeo_coordinates]
  change cmCoord (v : ActualCM d) (modeIndex N i) +
    cmCoord ((cmTrunc d N (actualBirkhoffInput38.KW06_38 actualOneSmoothingInput38 d hs1 w) :
      actualCMHead d N) : ActualCM d) (modeIndex N i) = _
  rw [cmCoord_cmTrunc, ite_eq_left hi]
  have hK := actualBirkhoffInput38.cmCoord_KW06_38 actualOneSmoothingInput38 d hs1 w (modeIndex N i)
  have hw : eCoe38 d s w = geomCoordinates b d s (geomProjection b d s N x) :=
    geomPlane_head_coordinates b d s N x
  rw [hK, hw, cmCoord_headPt, ite_eq_left hi, geomProjection_apply, ite_eq_left hi]
  ring

/-- The finite open-ball norm agrees with the genuine geometric H2 norm. -/
theorem geomPlane_ball_norm (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (N : ℕ) (x : GeomE b d s) :
    hn2V38 d s N ((actualCMHeadCoord d N).symm
      (fun i => geomCoordinates b d s x (modeIndex N i))) =
      ‖geomIota b hb d s 2 (geomProjection b d s N x)‖ := by
  let w : ECarrier38 d s := headToE d s N ((actualCMHeadCoord d N).symm
    (fun i => geomCoordinates b d s x (modeIndex N i)))
  have h : eToSob38 d s 2 w = geomIota b hb d s 2 (geomProjection b d s N x) := by
    apply carrierExt38
    exact (carrierCoe_eToSob38 d s 2 w).trans
      ((geomPlane_head_coordinates b d s N x).trans
        (geomIota_coordinates b hb d s 2 (geomProjection b d s N x)).symm)
  exact congrArg norm h

/-- The genuine geometric finite section of a complex coordinate vector. -/
def geomPlaneSection (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) : GeomE b d s :=
  (geomRamerEquiv b d s hs).symm ((geomRamerSetting b d s hs).headToE N
    (((geomRamerSetting b d s hs).headCoord N).symm z))

theorem continuous_geomPlaneSection (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) : Continuous (geomPlaneSection b d s hs N) :=
  (geomRamerEquiv b d s hs).symm.continuous.comp
    (((geomRamerSetting b d s hs).headToE N).continuous.comp
      ((geomRamerSetting b d s hs).headCoord N).symm.toContinuousLinearEquiv.continuous)

/-- Taking the section of the actual finite coordinate vector gives exactly P_N x. -/
theorem geomPlaneSection_head (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) (x : GeomE b d s) :
    geomPlaneSection b d s hs N (fun i => geomCoordinates b d s x (modeIndex N i)) =
      geomProjection b d s N x := by
  let S := geomRamerSetting b d s hs
  let e := geomRamerEquiv b d s hs
  apply Subtype.ext
  change geomCoordinates b d s _ = geomCoordinates b d s _
  funext n
  rw [← geomRamerEquiv_coord b d s hs _ n]
  change S.coord n (e (e.symm (S.headToE N (S.headPt N (geomCoordinates b d s x))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, S.headToE_coord, S.hcoord_headPt]
  exact (geomProjection_apply b d s N x n).symm

theorem geomPlaneSection_coordinates (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) :
    (fun i => geomCoordinates b d s (geomPlaneSection b d s hs N z) (modeIndex N i)) = z := by
  let S := geomRamerSetting b d s hs
  let e := geomRamerEquiv b d s hs
  funext i
  rw [← geomRamerEquiv_coord b d s hs _ (modeIndex N i)]
  change S.coord (modeIndex N i) (e (e.symm (S.headToE N ((S.headCoord N).symm z)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, S.headToE_coord]
  exact congrFun ((S.headCoord N).apply_symm_apply z) i

theorem geomPlaneSection_supported (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) :
    geomProjection b d s N (geomPlaneSection b d s hs N z) = geomPlaneSection b d s hs N z := by
  have h := geomPlaneSection_head b d s hs N (geomPlaneSection b d s hs N z)
  rw [geomPlaneSection_coordinates] at h
  exact h.symm

/-- Accepted generic CM projection continuity applied to the actual G15 branch.
This extends B's fixed-cutoff scalar limit to any convergent sequence x_N. -/
theorem geomKCM_tail_of_tendsto (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (xs : ℕ → GeomE b d s) (x : GeomE b d s)
    (hx : Tendsto xs atTop (𝓝 x)) :
    let S := geomRamerSetting b d s hs
    let y : ℕ → S.H := fun N => geomKCM b hb d s hs1 (xs N)
    Tendsto (fun N => ‖y N - ((S.cmTrunc N (y N) : S.head N) : S.H)‖ ^ 2 / 2)
      atTop (𝓝 0) := by
  let S := geomRamerSetting b d s hs
  let e := geomRamerEquiv b d s hs
  let K := geomRamerK b hb d s hs hs1
  have hK : Continuous K := (geomRamer_core_hypotheses b hb d s hs hs1).2.2.1.continuous
  have hx' := (e.continuous.tendsto x).comp hx
  have h1 := (hK.tendsto (e x)).comp hx'
  have h2 := S.tendsto_cmTrunc_comp K hK (fun N => e (xs N)) (e x) hx'
  have h3 := h1.sub h2
  rw [sub_self] at h3
  have h4 := (h3.norm.pow 2).div_const 2
  simpa only [Function.comp_apply, K, geomRamerK, e, LinearIsometryEquiv.symm_apply_apply,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] using h4

/-- High Cameron-Martin energy, retaining the real-component factor two. -/
def geomTailEnergy (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s ≤ 1) (N : ℕ) (x : GeomE b d s) : ℝ :=
  let S := geomRamerSetting b d s hs
  let y : S.H := geomKCM b hb d s hs1 x
  ‖y - ((S.cmTrunc N y : S.head N) : S.H)‖ ^ 2 / 2

theorem geomTailEnergy_nonneg (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s ≤ 1) (N : ℕ) (x : GeomE b d s) :
    0 ≤ geomTailEnergy b hb d s hs hs1 N x := div_nonneg (sq_nonneg _) (by norm_num)

theorem continuous_geomTailEnergy (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s ≤ 1) (N : ℕ) :
    Continuous (geomTailEnergy b hb d s hs hs1 N) := by
  let S := geomRamerSetting b d s hs
  let K : GeomE b d s → S.H := geomKCM b hb d s hs1
  have hK : Continuous K := (geomCM_analytic_and_inverse b hb d s hs hs1).1.continuous
  change Continuous (fun x => ‖K x - S.headProj N (K x)‖ ^ 2 / 2)
  exact ((hK.sub ((S.headProj N).continuous.comp hK)).norm.pow 2).div_const 2

/-- Reflection preserves the literal geometric finite Gaussian quadratic form. -/
theorem geomPlaneQuadratic_reflect (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (z : FourierPlane N) :
    geomPlaneQuadratic b d N (reflectPlane N z) = geomPlaneQuadratic b d N z := by
  unfold geomPlaneQuadratic
  rw [← Equiv.sum_comp (reflectMode_involutive N).toPerm
    (fun i => rate b d.val (modeIndex N i) * ‖z i‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [reflectPlane, norm_neg, Function.Involutive.coe_toPerm]
  have hr : rate b d.val (-modeIndex N i) = rate b d.val (modeIndex N i) := by
    simp only [rate, V, Int.cast_neg, mul_neg, weight_even]
  rw [modeIndex_reflect, hr]

/-- The finite map has exactly the generic geometric CM head coordinates. -/
theorem geomPlaneMap_eq_cmHead (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (N : ℕ) (x : GeomE b d s) :
    let S := geomRamerSetting b d s hs
    let v := S.headPt N (geomCoordinates b d s x)
    let y : S.H := geomKCM b hb d s hs1 (geomProjection b d s N x)
    geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s x (modeIndex N i)) =
      S.headCoord N (v + S.cmTrunc N y) := by
  let S := geomRamerSetting b d s hs
  let v := S.headPt N (geomCoordinates b d s x)
  let y : S.H := geomKCM b hb d s hs1 (geomProjection b d s N x)
  rw [geomPlaneMap_coordinates b hb d s hs1 N x]
  funext i
  have hi : modeIndex N i ∈ symmetricModes N :=
    (geom_mem_symmetricModes N _).mpr (abs_le.mpr (modeIndex_bounds N i))
  have hy : S.hcoord y (modeIndex N i) =
      actualBirkhoffInput38.T (geomCoordinates b d s (geomProjection b d s N x)) (modeIndex N i) -
        geomCoordinates b d s (geomProjection b d s N x) (modeIndex N i) :=
    congrFun (geomK_coordinates b hb d s (geomProjection b d s N x)) _
  rw [geomWeightedHomeo_coordinates]
  change _ = S.hcoord ((v : S.H) + ((S.cmTrunc N y : S.head N) : S.H)) (modeIndex N i)
  rw [S.hcoord_add, S.hcoord_headPt, S.hcoord_cmTrunc, ite_eq_left hi, hy,
    geomProjection_apply]
  simp only [ite_eq_left hi]
  ring

/-- The finite quadratic form is half the genuine geometric CM head norm. -/
theorem geomPlaneQuadratic_map_eq_head_norm (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1)
    (N : ℕ) (x : GeomE b d s) :
    let S := geomRamerSetting b d s hs
    let v := S.headPt N (geomCoordinates b d s x)
    let y : S.H := geomKCM b hb d s hs1 (geomProjection b d s N x)
    geomPlaneQuadratic b d N
      (geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s x (modeIndex N i))) =
      ‖(v : S.H) + ((S.cmTrunc N y : S.head N) : S.H)‖ ^ 2 / 2 := by
  let S := geomRamerSetting b d s hs
  let v := S.headPt N (geomCoordinates b d s x)
  let y : S.H := geomKCM b hb d s hs1 (geomProjection b d s N x)
  have hnorm := S.head_norm_sq N (v + S.cmTrunc N y)
  have heq := geomPlaneMap_eq_cmHead b hb d s hs hs1 N x
  change geomPlaneQuadratic b d N _ = _
  rw [heq]
  unfold geomPlaneQuadratic
  have hsum : ‖(v : S.H) + ((S.cmTrunc N y : S.head N) : S.H)‖ ^ 2 =
      2 * ∑ i : Fin (2 * N + 1), rate b d.val (modeIndex N i) *
        ‖S.headCoord N (v + S.cmTrunc N y) i‖ ^ 2 := by
    change ‖(v + S.cmTrunc N y : S.head N)‖ ^ 2 = _
    rw [hnorm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change 2 * rate b d.val (modeIndex N i) * ‖_‖ ^ 2 = 2 * (rate b d.val (modeIndex N i) * ‖_‖ ^ 2)
    ring
  linarith only [hsum]

/-- Consume the exact Energy chain-pin theorem; this is a rewrite to the finite
Fourier-plane quadratic form, not a new physical energy argument. -/
theorem geomEnergy_plane_split (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4) (N : ℕ) (x : GeomE b d s) :
    geomEnergy b d.val N (planeOfSeq38 N (geomCoordinates b d s x)) =
      geomPlaneQuadratic b d N
        (geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s x (modeIndex N i))) +
      geomTailEnergy b hb d s hs hs1 N (geomProjection b d s N x) +
      geomRemainder b d.val (geomPhys b hb d s (geomProjection b d s N x)) := by
  have hp : planeOfSeq38 N (geomCoordinates b d s x) =
      (fun i => -geomCoordinates b d s x (-modeIndex N i)) := by
    funext i
    simp only [planeOfSeq38, reflectPlane, modeIndex_reflect]
  rw [hp, geomPlaneQuadratic_map_eq_head_norm b hb d s hs hs1 N x]
  exact geomRamer_energy_decomposition b hb d s hs hs1 hs' N x

/-- Exact physical density factorization. Every energy conversion is supplied by
Energy's finite-ENN proof before this real exponential identity is used. -/
theorem geomDensityOnE_factorization (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4) (N : ℕ) (x : GeomE b d s) :
    geomDensityOnE b d s N x =
      Real.exp (-geomRemainder b d.val (geomPhys b hb d s (geomProjection b d s N x))) *
      Real.exp (-geomTailEnergy b hb d s hs hs1 N (geomProjection b d s N x)) *
      Real.exp (-(geomPlaneQuadratic b d N
        (geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s x (modeIndex N i))) -
          geomPlaneQuadratic b d N (fun i => geomCoordinates b d s x (modeIndex N i)))) := by
  unfold geomDensityOnE geomFourierDensity
  change Real.exp (-geomEnergy b d.val N (planeOfSeq38 N (geomCoordinates b d s x)) +
    geomPlaneQuadratic b d N (reflectPlane N (fun i => geomCoordinates b d s x (modeIndex N i)))) = _
  rw [geomPlaneQuadratic_reflect, geomEnergy_plane_split b hb d s hs hs1 hs' N x,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The source's localized numerator before the finite Gaussian quadratic correction. -/
def geomLocalizedNumerator (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s ≤ 1) (chi : ℝ → ℝ) (R : ℝ)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) (x : GeomE b d s) : ℝ :=
  F (geomPhysicalLift b hb d s x) * geomChiR b hb d s chi R (geomPhysicalLift b hb d s x) *
    Real.exp (-geomRemainder b d.val (geomPhys b hb d s x)) *
    Real.exp (-geomTailEnergy b hb d s hs hs1 N x)

def geomPlaneNumerator (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s ≤ 1) (chi : ℝ → ℝ) (R : ℝ)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) (z : FourierPlane N) : ℝ :=
  geomLocalizedNumerator b hb d s hs hs1 chi R F N (geomPlaneSection b d s hs N z)

theorem continuous_geomLocalizedNumerator (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) :
    Continuous (geomLocalizedNumerator b hb d s hs hs1 chi R F N) :=
  ((((F.continuous.comp (continuous_geomPhysicalLift b hb d s)).mul
    ((continuous_geomChiR b hb d s chi hchi R hR).comp (continuous_geomPhysicalLift b hb d s))).mul
    (continuous_geomRemainder_geomPhys b hb d s hs').neg.rexp).mul
    (continuous_geomTailEnergy b hb d s hs hs1 N).neg.rexp)

theorem continuous_geomPlaneNumerator (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) :
    Continuous (geomPlaneNumerator b hb d s hs hs1 chi R F N) :=
  (continuous_geomLocalizedNumerator b hb d s hs hs1 hs' chi hchi R hR F N).comp
    (continuous_geomPlaneSection b d s hs N)

theorem geomLocalizedNumerator_bound_chi (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) (x : GeomE b d s) :
    |geomLocalizedNumerator b hb d s hs hs1 chi R F N x| ≤
      ‖F‖ * geomChiR b hb d s chi R (geomPhysicalLift b hb d s x) := by
  have hc := geomChiR_mem_Icc b hb d s chi hchi R hR (geomPhysicalLift b hb d s x)
  have hf : |F (geomPhysicalLift b hb d s x)| ≤ ‖F‖ := by
    simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (geomPhysicalLift b hb d s x)
  have hr : Real.exp (-geomRemainder b d.val (geomPhys b hb d s x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (geomRemainder_nonneg b hb d s hs' x))
  have ht : Real.exp (-geomTailEnergy b hb d s hs hs1 N x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (geomTailEnergy_nonneg b hb d s hs hs1 N x))
  unfold geomLocalizedNumerator
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  calc _ ≤ (‖F‖ * geomChiR b hb d s chi R (geomPhysicalLift b hb d s x)) * 1 * 1 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hf hc.1) hr
        (Real.exp_pos _).le (mul_nonneg (norm_nonneg F) hc.1)) ht (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (norm_nonneg F) hc.1) zero_le_one)
    _ = _ := by ring

theorem geomPlaneNumerator_bound (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) (z : FourierPlane N) :
    |geomPlaneNumerator b hb d s hs hs1 chi R F N z| ≤ ‖F‖ := by
  exact (geomLocalizedNumerator_bound_chi b hb d s hs hs1 hs' chi hchi R hR F N
    (geomPlaneSection b d s hs N z)).trans ((mul_le_mul_of_nonneg_left
      (geomChiR_mem_Icc b hb d s chi hchi R hR _).2 (norm_nonneg F)).trans_eq (mul_one _))

theorem geomPlaneNumerator_head (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (chi : ℝ → ℝ) (R : ℝ)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) (x : GeomE b d s) :
    geomPlaneNumerator b hb d s hs hs1 chi R F N
      (fun i => geomCoordinates b d s x (modeIndex N i)) =
    geomLocalizedNumerator b hb d s hs hs1 chi R F N (geomProjection b d s N x) := by
  unfold geomPlaneNumerator
  rw [geomPlaneSection_head]

theorem geomPlaneNumerator_support (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) (z : FourierPlane N)
    (hz : z ∉ geomPlaneBall d s N (2 * R + 1)) :
    geomPlaneNumerator b hb d s hs hs1 chi R F N z = 0 := by
  let x := geomPlaneSection b d s hs N z
  have hn := geomPlane_ball_norm b hb d s N x
  rw [geomPlaneSection_coordinates, geomPlaneSection_supported] at hn
  have hz' : ¬ hn2V38 d s N ((actualCMHeadCoord d N).symm z) < 2 * R + 1 := hz
  have hx : 2 * R ≤ ‖geomIota b hb d s 2 x‖ := by rw [← hn]; linarith [not_lt.mp hz']
  have hc := geomChiR_eq_zero b hb d s chi hchi R hR (geomPhysicalLift b hb d s x)
    (by simpa only [physicalGeomToE_geomPhysicalLift] using hx)
  change F (geomPhysicalLift b hb d s x) * geomChiR b hb d s chi R (geomPhysicalLift b hb d s x) *
    Real.exp (-geomRemainder b d.val (geomPhys b hb d s x)) *
    Real.exp (-geomTailEnergy b hb d s hs hs1 N x) = 0
  rw [hc]
  ring

theorem geomLocalizedNumerator_tendsto (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (xs : ℕ → GeomE b d s) (x : GeomE b d s)
    (hx : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun N => geomLocalizedNumerator b hb d s hs hs1 chi R F N (xs N)) atTop
      (𝓝 (F (geomPhysicalLift b hb d s x) * geomChiR b hb d s chi R (geomPhysicalLift b hb d s x) *
        Real.exp (-geomRemainder b d.val (geomPhys b hb d s x)))) := by
  have hF := ((F.continuous.comp (continuous_geomPhysicalLift b hb d s)).tendsto x).comp hx
  have hc := (((continuous_geomChiR b hb d s chi hchi R hR).comp
    (continuous_geomPhysicalLift b hb d s)).tendsto x).comp hx
  have hr := ((continuous_geomRemainder_geomPhys b hb d s hs').tendsto x).comp hx
  have ht := geomKCM_tail_of_tendsto b hb d s hs hs1 xs x hx
  have h := ((hF.mul hc).mul hr.neg.rexp).mul ht.neg.rexp
  simpa only [geomLocalizedNumerator, geomTailEnergy, Function.comp_apply,
    neg_zero, Real.exp_zero, mul_one] using h

def geomLocalizedPsi (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s ≤ 1) (chi : ℝ → ℝ) (R : ℝ)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) : FourierPlane N → ℝ :=
  geomActualPlanePsi d s hs1 (2 * R + 1) N (geomPlaneNumerator b hb d s hs hs1 chi R F N)

/-- The actual localized change of variables, for the original physical density. -/
theorem geomLocalized_localChange (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) :
    ∀ᶠ N : ℕ in atTop, Measurable (geomLocalizedPsi b hb d s hs hs1 chi R F N) ∧
      (∀ z, |geomLocalizedPsi b hb d s hs hs1 chi R F N z| ≤ 2 * ‖F‖) ∧
      (∫ x : GeomE b d s,
        F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
        geomChiR b hb d s chi R (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
        geomDensityOnE b d s N x ∂gamma b d s) =
      ∫ x : GeomE b d s, geomLocalizedPsi b hb d s hs hs1 chi R F N
        (fun i => geomCoordinates b d s x (modeIndex N i)) ∂gamma b d s := by
  filter_upwards [geomActualPlane_localChange b d s hs hs1 (2 * R + 1),
    geomActualPlanePsi_bound d s hs1 (2 * R + 1)] with N hcov hbound
  have hc := hcov (geomPlaneNumerator b hb d s hs hs1 chi R F N)
    (continuous_geomPlaneNumerator b hb d s hs hs1 hs' chi hchi R hR F N).measurable
    (geomPlaneNumerator_support b hb d s hs hs1 chi hchi R hR F N)
  refine ⟨hc.1, hbound _ ‖F‖ (norm_nonneg F)
    (fun z _ => geomPlaneNumerator_bound b hb d s hs hs1 hs' chi hchi R hR F N z), ?_⟩
  calc
    _ = ∫ x : GeomE b d s, geomPlaneNumerator b hb d s hs hs1 chi R F N
        (fun i => geomCoordinates b d s x (modeIndex N i)) *
        Real.exp (-(geomPlaneQuadratic b d N
          (geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s x (modeIndex N i))) -
            geomPlaneQuadratic b d N (fun i => geomCoordinates b d s x (modeIndex N i))))
        ∂gamma b d s := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [geomPlaneNumerator_head, geomDensityOnE_factorization b hb d s hs hs1 hs' N x]
        unfold geomLocalizedNumerator
        ring
    _ = _ := hc.2

/-- Pointwise convergence of the actual transformed localized integrand.
The fixed larger ball is chosen after the individual z. -/
theorem geomLocalizedPsi_tendsto (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (z : GeomE b d s) :
    Tendsto (fun N => geomLocalizedPsi b hb d s hs hs1 chi R F N
      (fun i => geomCoordinates b d s z (modeIndex N i))) atTop
      (𝓝 (F (geomInversePhysicalLift b hb d s z) *
        geomChiR b hb d s chi R (geomInversePhysicalLift b hb d s z) *
        geomCandidateWeight b hb d s z)) := by
  let x := (geomWeightedHomeo b hb d s).symm z
  let A := F (geomPhysicalLift b hb d s x) * geomChiR b hb d s chi R (geomPhysicalLift b hb d s x) *
    Real.exp (-geomRemainder b d.val (geomPhys b hb d s x))
  change Tendsto _ atTop (𝓝 A)
  obtain ⟨xs, hsol0, hlim⟩ := geom_exists_finite_section_inverse b hb d s x
  have hsol : ∀ᶠ N in atTop, geomProjection b d s N (xs N) = xs N ∧
      geomProjection b d s N (geomWeightedHomeo b hb d s (xs N)) = geomProjection b d s N z := by
    simpa only [x, Homeomorph.apply_symm_apply] using hsol0
  let u : (N : ℕ) → FourierPlane N := fun N i => geomCoordinates b d s (xs N) (modeIndex N i)
  let qz : (N : ℕ) → FourierPlane N := fun N i => geomCoordinates b d s z (modeIndex N i)
  let rho := ‖geomIota b hb d s 2 x‖
  let B := max (2 * R + 1) (rho + 1)
  have hnorm : Tendsto (fun N => ‖geomIota b hb d s 2 (xs N)‖) atTop (𝓝 rho) :=
    (((continuous_geomIota b hb d s 2).norm).tendsto x).comp hlim
  have hbranch : ∀ᶠ N in atTop, u N ∈ geomPlaneBall d s N B := by
    filter_upwards [hnorm.eventually_lt_const (lt_of_lt_of_le (lt_add_one rho) (le_max_right _ _)),
      hsol] with N hN hS
    change hn2V38 d s N ((actualCMHeadCoord d N).symm (u N)) < B
    rw [geomPlane_ball_norm b hb d s N (xs N), hS.1]
    exact hN
  have heqn : ∀ᶠ N in atTop, geomPlaneMap d s hs1 N (u N) = qz N := by
    filter_upwards [hsol] with N hS
    change geomPlaneMap d s hs1 N (fun i => geomCoordinates b d s (xs N) (modeIndex N i)) = _
    rw [geomPlaneMap_coordinates b hb d s hs1 N (xs N), hS.1]
    funext i
    have hi : modeIndex N i ∈ symmetricModes N :=
      (geom_mem_symmetricModes N _).mpr (abs_le.mpr (modeIndex_bounds N i))
    have h := congrArg (fun y => geomCoordinates b d s y (modeIndex N i)) hS.2
    simpa only [geomProjection_apply, ite_eq_left hi] using h
  have hdet : Tendsto (fun N => |(fderiv ℝ (geomPlaneMap d s hs1 N) (u N)).det|)
      atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    filter_upwards [(geomPlaneMap_local_geometry d s hs1 B).2 eps heps, hbranch] with N hN hu
    rw [Real.dist_eq]
    exact hN _ hu
  have hnum : Tendsto (fun N => geomPlaneNumerator b hb d s hs hs1 chi R F N (u N)) atTop (𝓝 A) := by
    have h := geomLocalizedNumerator_tendsto b hb d s hs hs1 hs' chi hchi R hR F xs x hlim
    apply h.congr'
    filter_upwards [hsol] with N hS
    symm
    rw [geomPlaneNumerator_head b hb d s hs hs1 chi R F N (xs N), hS.1]
  let quot : ℕ → ℝ := fun N => geomPlaneNumerator b hb d s hs hs1 chi R F N (u N) /
    |(fderiv ℝ (geomPlaneMap d s hs1 N) (u N)).det|
  have hquot : Tendsto quot atTop (𝓝 A) := by
    have h := hnum.div hdet one_ne_zero
    rw [div_one] at h
    apply h.congr
    intro N
    rfl
  have henv : ∀ᶠ N in atTop,
      |geomLocalizedPsi b hb d s hs hs1 chi R F N (qz N)| ≤ |quot N| := by
    filter_upwards [heqn, hbranch, (geomPlaneMap_local_geometry d s hs1 B).1] with N hEq hu hG
    have hsub : geomPlaneBall d s N (2 * R + 1) ⊆ geomPlaneBall d s N B := by
      intro w hw
      change hn2V38 d s N ((actualCMHeadCoord d N).symm w) < B
      change hn2V38 d s N ((actualCMHeadCoord d N).symm w) < 2 * R + 1 at hw
      exact lt_of_lt_of_le hw (le_max_left _ _)
    have hinj := hG.1.mono hsub
    change |geomPlanePush N (geomPlaneMap d s hs1 N) (geomPlaneBall d s N (2 * R + 1))
      (fun w => geomPlaneNumerator b hb d s hs hs1 chi R F N w /
        |(fderiv ℝ (geomPlaneMap d s hs1 N) w).det|) (qz N)| ≤ |quot N|
    by_cases hz : qz N ∈ geomPlaneMap d s hs1 N '' geomPlaneBall d s N (2 * R + 1)
    · obtain ⟨w, hw, hwe⟩ := hz
      have hwu : w = u N := hG.1 (hsub hw) hu (hwe.trans hEq.symm)
      rw [← hwe, geomPlanePush_apply N _ _ hinj _ w hw]
      change abs (geomPlaneNumerator b hb d s hs hs1 chi R F N w /
        abs ((fderiv ℝ (geomPlaneMap d s hs1 N) w).det)) ≤ abs (quot N)
      rw [hwu]
    · rw [geomPlanePush_eq_zero N _ _ _ _ hz, abs_zero]
      exact abs_nonneg _
  by_cases hzero : geomChiR b hb d s chi R (geomPhysicalLift b hb d s x) = 0
  · have hA : A = 0 := by simp only [A, hzero, mul_zero, zero_mul]
    rw [hA]
    have hq0 : Tendsto (fun N => |quot N|) atTop (𝓝 0) := by
      simpa only [hA, Real.norm_eq_abs, norm_zero] using hquot.norm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Filter.Eventually.of_forall fun N => abs_nonneg _) henv hq0
  · have hrho : rho < 2 * R := by
      by_contra hbad
      have hc := geomChiR_eq_zero b hb d s chi hchi R hR (geomPhysicalLift b hb d s x)
        (by simpa only [physicalGeomToE_geomPhysicalLift] using (not_lt.mp hbad))
      exact hzero hc
    have hsmall : ∀ᶠ N in atTop, u N ∈ geomPlaneBall d s N (2 * R + 1) := by
      filter_upwards [hnorm.eventually_lt_const (lt_trans hrho (lt_add_one _)), hsol] with N hN hS
      change hn2V38 d s N ((actualCMHeadCoord d N).symm (u N)) < 2 * R + 1
      rw [geomPlane_ball_norm b hb d s N (xs N), hS.1]
      exact hN
    have hval : ∀ᶠ N in atTop,
        geomLocalizedPsi b hb d s hs hs1 chi R F N (qz N) = quot N := by
      filter_upwards [heqn, hsmall, (geomPlaneMap_local_geometry d s hs1 (2 * R + 1)).1] with N hEq hu hG
      change geomPlanePush N (geomPlaneMap d s hs1 N) (geomPlaneBall d s N (2 * R + 1))
        (fun w => geomPlaneNumerator b hb d s hs hs1 chi R F N w /
          |(fderiv ℝ (geomPlaneMap d s hs1 N) w).det|) (qz N) = _
      rw [← hEq, geomPlanePush_apply N _ _ hG.1 _ (u N) hu]
    exact hquot.congr' (by filter_upwards [hval] with N hN; exact hN.symm)

/-- G16: the original localized unnormalized Fourier tests converge to the same
inverse-Birkhoff weighted-Gaussian candidate. No global uniform integrability
or density probability limit is assumed. -/
theorem geom_G16 (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4)
    (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi) (R : ℝ) (hR : 0 < R) :
    ∀ F : PhysicalGeomE b d s →ᵇ ℝ,
      Tendsto (fun N : ℕ => ∫ x : GeomE b d s,
        F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
        geomChiR b hb d s chi R (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
        geomDensityOnE b d s N x ∂gamma b d s) atTop
        (𝓝 (geomCandidateZ b hb d s * ∫ u : PhysicalGeomE b d s,
          F u * geomChiR b hb d s chi R u ∂geomCandidateLaw b hb d s)) := by
  intro F
  have hs1 : s ≤ 1 := by linarith only [hs']
  have hloc := geomLocalized_localChange b hb d s hs hs1 hs' chi hchi R hR F
  have hm (N : ℕ) : Measurable (fun x : GeomE b d s =>
      fun i : Fin (2 * N + 1) => geomCoordinates b d s x (modeIndex N i)) :=
    Measurable.of_eval (fun i => (geomCoordinate_continuous b d s _).measurable)
  have ht : Tendsto (fun N : ℕ => ∫ x : GeomE b d s,
      geomLocalizedPsi b hb d s hs hs1 chi R F N
        (fun i => geomCoordinates b d s x (modeIndex N i)) ∂gamma b d s) atTop
      (𝓝 (∫ z : GeomE b d s, F (geomInversePhysicalLift b hb d s z) *
        geomChiR b hb d s chi R (geomInversePhysicalLift b hb d s z) *
        geomCandidateWeight b hb d s z ∂gamma b d s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ‖F‖)
    · filter_upwards [hloc] with N hN
      exact (hN.1.comp (hm N)).aestronglyMeasurable
    · filter_upwards [hloc] with N hN
      exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact hN.2.1 _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun z =>
        geomLocalizedPsi_tendsto b hb d s hs hs1 hs' chi hchi R hR F z
  rw [geomCandidateLaw_localized_integral b hb d s hs' chi hchi R hR F] at ht
  apply ht.congr'
  filter_upwards [hloc] with N hN
  exact hN.2.2.symm

/-
Historical producer interfaces, retained as a source-route record.
Energy is now accepted support at 153d0cc0f, and A/B/Det are accepted on main.
The proof above consumes their actual declarations; these comments are not hypotheses.
Definitions geomRamerSetting/geomRamerK/geomKCM here refer to verified-A pin
 a6ba44933:LiebLiniger/FixedPeriod/Conditional/Nls004G21aA.lean.
The Energy file was first copied byte-identically at the explicit coordinator chain pin;
its accepted main version has the same recorded SHA-256. A/B/Det are imported from main.

G16_energy_decomposition (the G21a-Energy target):
∀ {lo up : ℝ} (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
  (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1) (hs' : s < 3 / 4)
  (N : ℕ) (x : GeomE b d s),
  let S := geomRamerSetting b d s hs
  let v := S.headPt N (geomCoordinates b d s x)
  let y : S.H := geomKCM b hb d s hs1 (geomProjection b d s N x)
  geomEnergy b d.val N (fun i => -geomCoordinates b d s x (-modeIndex N i)) =
    ‖(v : S.H) + ((S.cmTrunc N y : S.head N) : S.H)‖ ^ 2 / 2 +
    ‖y - ((S.cmTrunc N y : S.head N) : S.H)‖ ^ 2 / 2 +
    geomRemainder b d.val (geomPhys b hb d s (geomProjection b d s N x))

G16_derivative_conjugacy (the G21a-Det target; open NlsGge.Ramer):
∀ {lo up : ℝ} (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
  (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1)
  (N : ℕ) (v : (geomRamerSetting b d s hs).head N),
  let S := geomRamerSetting b d s hs
  let K := geomRamerK b hb d s hs hs1
  let e : S.head N ≃L[ℝ] (cp38 N).V :=
    ((S.headCoord N).trans
      ((actualCMHeadCoord d N).symm.trans (headEquiv d s N))).toContinuousLinearEquiv
  fderiv ℝ (fun w : S.head N => w + S.truncField K N w) v =
    e.symm.toContinuousLinearMap.comp
      ((actualBirkhoffInput38.DTN N (e v)).comp e.toContinuousLinearMap)

G16_determinant_limit (the G21a-Det target):
∀ {lo up : ℝ} (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
  (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1) (x : GeomE b d s),
  let S := geomRamerSetting b d s hs
  let K := geomRamerK b hb d s hs hs1
  Tendsto (fun N : ℕ =>
    |(fderiv ℝ (fun v : S.head N => v + S.truncField K N v)
      (S.headPt N (geomCoordinates b d s x))).det|) atTop (𝓝 1)

The local use also needs the fixed-H2-ball uniform version of the determinant
bound; derivative conjugacy plus G14 transfers it, including the inverse bound 2.
Do not replace that uniform bound by the pointwise determinant limit alone.
-/

end LiebLiniger.FixedPeriod.Conditional.Nls004
end
