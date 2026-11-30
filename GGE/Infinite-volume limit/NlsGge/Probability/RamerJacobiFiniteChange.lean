import NlsGge.Probability.RamerJacobiProjection
import NlsGge.Ramer.RamerStep2Fibrewise
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Nonlinear Jacobi substitution for finite CM sections in a Banach AWS

The section field is evaluated at the original ambient point. The finite
nonlinear substitution uses only the actual H derivative. No ambient derivative
or second derivative is assumed. This is the finite approximation step; it does
not assert the infinite-dimensional local Jacobi identity.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiFiniteChange
open NlsGge.Analysis.RegularizedDeterminant NlsGge.Ramer
open RamerJacobiProjection RamerJacobiSlicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]
  {ι : Type*} [Fintype ι]

local instance cmComplete : CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

/-- Actual ambient dual coordinates in the finite real Euclidean carrier. -/
def coordinates (ell : ι → E →L[ℝ] ℝ) : E →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ i, (ell i).smulRight (EuclideanSpace.basisFun ι ℝ i)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
@[simp] theorem coordinates_apply (ell : ι → E →L[ℝ] ℝ) (x : E) (i : ι) :
    coordinates ell x i = ell i x := by
  classical
  simp [coordinates, sum_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.basisFun_apply, Pi.single_apply, mul_ite]

/-- The projected map retains the original argument of K. -/
def sectionTransform (e : ι → CameronMartinSpace γ)
    (K : E → CameronMartinSpace γ) (x : E) : E :=
  x + cameronMartinInclusion γ (synthesis e (analysis e (K x)))

/-- The corresponding nonlinear map on the finite affine fiber based at y. -/
def fiberTransform (e : ι → CameronMartinSpace γ)
    (K : E → CameronMartinSpace γ) (y : E) (u : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := u + sectionField γ e K y u

/-- Reconstruction commutes with the actual nonlinear finite-section map. -/
theorem reconstruct_fiberTransform (e : ι → CameronMartinSpace γ)
    (K : E → CameronMartinSpace γ) (y : E) (u : EuclideanSpace ℝ ι) :
    y + cameronMartinInclusion γ (synthesis e (fiberTransform γ e K y u)) =
      sectionTransform γ e K (y + cameronMartinInclusion γ (synthesis e u)) := by
  simp only [fiberTransform, sectionField, sectionTransform, map_add]
  abel

/-- A joint-kernel base point has exactly the specified finite coordinates. -/
theorem coordinates_reconstruct
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {y : E} (hy : ∀ i, ell i y = 0) (u : EuclideanSpace ℝ ι) :
    coordinates ell (y + cameronMartinInclusion γ (synthesis e u)) = u := by
  ext i
  simpa only [coordinates_apply] using dual_reconstruction γ hcenter he hell hy u i

/-- The finite reconstruction and complementary projection recover every x. -/
theorem reconstruct_coordinates (e : ι → CameronMartinSpace γ)
    (ell : ι → E →L[ℝ] ℝ) (x : E) :
    finiteAmbientRemainder γ e ell x +
      cameronMartinInclusion γ (synthesis e (coordinates ell x)) = x := by
  rw [RamerJacobiProjection.synthesis_apply, map_sum, finiteAmbientRemainder, sub_apply,
    ContinuousLinearMap.id_apply, finiteAmbientProjection_apply]
  simp only [coordinates_apply, map_smul]
  abel

/-- Finite shifts leave the actual complementary point fixed. -/
theorem remainder_reconstruct
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (y : E) (u : EuclideanSpace ℝ ι) :
    finiteAmbientRemainder γ e ell
      (y + cameronMartinInclusion γ (synthesis e u)) =
        finiteAmbientRemainder γ e ell y := by
  rw [map_add, RamerJacobiProjection.synthesis_apply, map_sum, map_sum]
  simp only [map_smul, remainder_inclusion γ hcenter he hell, smul_zero,
    Finset.sum_const_zero, add_zero]

/-- Complementary projection is the identity on the joint coordinate kernel. -/
theorem remainder_eq_self {e : ι → CameronMartinSpace γ}
    {ell : ι → E →L[ℝ] ℝ} {y : E} (hy : ∀ i, ell i y = 0) :
    finiteAmbientRemainder γ e ell y = y := by
  simp only [finiteAmbientRemainder, sub_apply, ContinuousLinearMap.id_apply,
    finiteAmbientProjection_apply, hy, zero_smul, Finset.sum_const_zero, sub_zero]

/-- A finite affine fiber intersects an image exactly in the image of the
corresponding finite domain slice. This uses no surjectivity of a projected map. -/
theorem mem_image_iff_fiber_image
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (K : E → CameronMartinSpace γ) (B : Set E)
    {y : E} (hy : ∀ i, ell i y = 0) (u : EuclideanSpace ℝ ι) :
    y + cameronMartinInclusion γ (synthesis e u) ∈ sectionTransform γ e K '' B ↔
      u ∈ fiberTransform γ e K y ''
        {v | y + cameronMartinInclusion γ (synthesis e v) ∈ B} := by
  constructor
  · rintro ⟨x, hx, hxu⟩
    have hry : finiteAmbientRemainder γ e ell x = y := by
      have h := congrArg (finiteAmbientRemainder γ e ell) hxu
      rw [sectionTransform, remainder_reconstruct γ hcenter he hell,
        remainder_reconstruct γ hcenter he hell, remainder_eq_self γ hy] at h
      exact h
    have hrec : y + cameronMartinInclusion γ (synthesis e (coordinates ell x)) = x := by
      rw [← hry]
      exact reconstruct_coordinates γ e ell x
    refine ⟨coordinates ell x, ?_, ?_⟩
    · change y + cameronMartinInclusion γ (synthesis e (coordinates ell x)) ∈ B
      rw [hrec]
      exact hx
    · have h := congrArg (coordinates ell) (by
        rw [reconstruct_fiberTransform, hrec]
        exact hxu : y + cameronMartinInclusion γ
          (synthesis e (fiberTransform γ e K y (coordinates ell x))) =
            y + cameronMartinInclusion γ (synthesis e u))
      simpa only [coordinates_reconstruct γ hcenter he hell hy] using h
  · rintro ⟨v, hv, rfl⟩
    rw [reconstruct_fiberTransform]
    exact mem_image_of_mem _ hv

/-- The actual H derivative compressed to this finite section. -/
def compressedDerivative (e : ι → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (x : E) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (analysis e).comp ((HilbertSchmidt.toCLM (D x)).comp (synthesis e))

/-- Ordinary real finite-dimensional Gaussian Jacobian, at the original x. -/
def sectionJacobian (e : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (x : E) : ℝ :=
  |(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) + compressedDerivative γ e D x).det| *
    Real.exp (-(∑ j, inner ℝ (K x) (e j) * ell j x) - ‖analysis e (K x)‖ ^ 2 / 2)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The finite Jacobian is continuous already at the approved H-C¹ regularity. -/
theorem continuous_sectionJacobian (e : ι → CameronMartinSpace γ)
    (ell : ι → E →L[ℝ] ℝ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K) (hDc : Continuous D) :
    Continuous (sectionJacobian γ e ell K D) := by
  have hc : Continuous (compressedDerivative γ e D) :=
    continuous_const.clm_comp
      ((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_comp continuous_const)
  have hp : Continuous (fun x => ∑ j, inner ℝ (K x) (e j) * ell j x) :=
    continuous_finsetSum _ fun j _ => (hK.inner continuous_const).mul (ell j).continuous
  exact ((ContinuousLinearMap.continuous_det.comp (continuous_const.add hc)).abs).mul
    (Real.continuous_exp.comp (hp.neg.sub (((analysis e).continuous.comp hK).norm.pow 2 |>.div_const 2)))

/-- On each genuine complementary fiber the ordinary Jacobian is exactly the
standard finite Gaussian substitution density, including zero dimension. -/
theorem sectionJacobian_reconstruct
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    {y : E} (hy : ∀ i, ell i y = 0) (u : EuclideanSpace ℝ ι) :
    sectionJacobian γ e ell K D (y + cameronMartinInclusion γ (synthesis e u)) =
      finiteRamerDensity (fiberTransform γ e K y) u := by
  have hd : HasFDerivAt (fiberTransform γ e K y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
        compressedDerivative γ e D (y + cameronMartinInclusion γ (synthesis e u))) u :=
    (hasFDerivAt_id u).add (hasFDerivAt_sectionField γ e hD y u)
  have hpair : inner ℝ u (sectionField γ e K y u) =
      ∑ j, inner ℝ (K (y + cameronMartinInclusion γ (synthesis e u))) (e j) *
        ell j (y + cameronMartinInclusion γ (synthesis e u)) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sectionField, RCLike.inner_apply, conj_trivial, analysis_apply,
      dual_reconstruction γ hcenter he hell hy, real_inner_comm]
  rw [finiteRamerDensity, hd.fderiv, sectionJacobian]
  change _ = |(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
    compressedDerivative γ e D (y + cameronMartinInclusion γ (synthesis e u))).det| * _
  congr 2
  rw [fiberTransform, norm_add_sq_real, hpair]
  dsimp only [sectionField]
  ring

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The very same finite Jacobian in pairing-minus-trace / det₂ form.
The trace cancels only against the exponential in this finite identity. -/
theorem sectionJacobian_eq_det2_form
    (e : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) (x : E) :
    sectionJacobian γ e ell K D x =
      |NlsGge.Ramer.finiteDet2 (compressedDerivative γ e D x)| *
        Real.exp (-(∑ j, (inner ℝ (K x) (e j) * ell j x -
          inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))) -
            ‖analysis e (K x)‖ ^ 2 / 2) := by
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ ι)
      (compressedDerivative γ e D x).toLinearMap =
        ∑ j, inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j) := by
    rw [← traceCLM_apply, traceCLM_eq_sum (EuclideanSpace.basisFun ι ℝ)]
    simp only [compressedDerivative, ContinuousLinearMap.comp_apply,
      synthesis_basisFun, EuclideanSpace.basisFun_inner, analysis_apply, real_inner_comm]
  rw [NlsGge.Ramer.finiteDet2, abs_mul, abs_of_pos (Real.exp_pos _),
    mul_assoc, ← Real.exp_add, htr, Finset.sum_sub_distrib]
  unfold sectionJacobian
  congr 2
  ring

/-- Finite nonlinear Jacobi identity on any Borel domain on which the actual
projected map is injective. No global inverse or ambient derivative is required.
This theorem concerns finite approximants and does not assume a local Jacobi law. -/
theorem lintegral_image_sectionTransform
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (B : Set E) (hB : MeasurableSet B) (hinj : InjOn (sectionTransform γ e K) B)
    (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y in sectionTransform γ e K '' B, F y ∂γ =
      ∫⁻ x in B, F (sectionTransform γ e K x) *
        ENNReal.ofReal (sectionJacobian γ e ell K D x) ∂γ := by
  have hT : Continuous (sectionTransform γ e K) :=
    continuous_id.add ((cameronMartinInclusion γ).continuous.comp
      ((synthesis e).continuous.comp ((analysis e).continuous.comp hK)))
  have hJ := continuous_sectionJacobian γ e ell hK hDc
  have hTB := hB.image_of_continuousOn_injOn hT.continuousOn hinj
  let R := finiteAmbientRemainder γ e ell
  have hker : ∀ᵐ y ∂γ.map R, ∀ j, ell j y = 0 := by
    apply ae_all_iff.mpr
    intro j
    apply (ae_map_iff R.measurable.aemeasurable
      (isClosed_eq (ell j).continuous (continuous_const (y := (0 : ℝ)))).measurableSet).mpr
    exact Filter.Eventually.of_forall fun x => dual_remainder γ hcenter he hell x j
  rw [← lintegral_indicator hTB, ← lintegral_indicator hB]
  rw [lintegral_reconstruct_euclidean γ hcenter he hell _ (hF.indicator hTB),
    lintegral_reconstruct_euclidean γ hcenter he hell
      (B.indicator (fun x => F (sectionTransform γ e K x) *
        ENNReal.ofReal (sectionJacobian γ e ell K D x)))
      (((hF.comp hT.measurable).mul hJ.measurable.ennreal_ofReal).indicator hB)]
  apply lintegral_congr_ae
  filter_upwards [hker] with y hy
  let r : EuclideanSpace ℝ ι → E := fun u =>
    y + cameronMartinInclusion γ (synthesis e u)
  have hrc : Continuous r := continuous_const.add
    ((cameronMartinInclusion γ).continuous.comp (synthesis e).continuous)
  let Bs : Set (EuclideanSpace ℝ ι) := r ⁻¹' B
  have hBs : MeasurableSet Bs := hrc.measurable hB
  have hsDiff : Differentiable ℝ (fiberTransform γ e K y) :=
    fun u => ((hasFDerivAt_id u).add (hasFDerivAt_sectionField γ e hD y u)).differentiableAt
  have hsInj : InjOn (fiberTransform γ e K y) Bs := by
    intro u hu v hv huv
    have heq : sectionTransform γ e K (r u) = sectionTransform γ e K (r v) := by
      rw [← reconstruct_fiberTransform, ← reconstruct_fiberTransform, huv]
    have hruv := hinj hu hv heq
    have hc := congrArg (coordinates ell) hruv
    simpa only [r, coordinates_reconstruct γ hcenter he hell hy] using hc
  have hsB : MeasurableSet (fiberTransform γ e K y '' Bs) :=
    hBs.image_of_continuousOn_injOn hsDiff.continuous.continuousOn hsInj
  calc
    _ = ∫⁻ u in fiberTransform γ e K y '' Bs, F (r u) ∂finiteStdGaussian _ := by
      rw [← lintegral_indicator hsB]
      apply lintegral_congr
      intro u
      change (sectionTransform γ e K '' B).indicator F (r u) =
        (fiberTransform γ e K y '' Bs).indicator (fun v => F (r v)) u
      by_cases hu : r u ∈ sectionTransform γ e K '' B
      · have hv : u ∈ fiberTransform γ e K y '' Bs :=
          (mem_image_iff_fiber_image γ hcenter he hell K B hy u).mp hu
        simp only [indicator_of_mem hu, indicator_of_mem hv]
      · have hv : u ∉ fiberTransform γ e K y '' Bs :=
          fun hv => hu ((mem_image_iff_fiber_image γ hcenter he hell K B hy u).mpr hv)
        simp only [indicator_of_notMem hu, indicator_of_notMem hv]
    _ = ∫⁻ u in Bs, F (r (fiberTransform γ e K y u)) *
        ENNReal.ofReal (finiteRamerDensity (fiberTransform γ e K y) u) ∂finiteStdGaussian _ :=
      lintegral_image_finiteStdGaussian _ _ hBs (fun u _ => hsDiff u) hsInj _
        (hF.comp hrc.measurable)
    _ = _ := by
      rw [← lintegral_indicator hBs]
      apply lintegral_congr
      intro u
      change Bs.indicator (fun v => F (r (fiberTransform γ e K y v)) *
        ENNReal.ofReal (finiteRamerDensity (fiberTransform γ e K y) v)) u =
          B.indicator (fun x => F (sectionTransform γ e K x) *
            ENNReal.ofReal (sectionJacobian γ e ell K D x)) (r u)
      by_cases hu : u ∈ Bs
      · have hx : r u ∈ B := hu
        simp only [indicator_of_mem hu, indicator_of_mem hx]
        dsimp only [r]
        rw [sectionJacobian_reconstruct γ hcenter he hell hD hy,
          ← reconstruct_fiberTransform]
      · have hx : r u ∉ B := hu
        simp only [indicator_of_notMem hu, indicator_of_notMem hx]

/-- Measure-valued finite nonlinear Jacobi identity with the source's image
orientation. All measurable images and Gaussian fiber marginals are explicit. -/
theorem restrict_image_eq_map_withDensity_sectionTransform
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (B : Set E) (hB : MeasurableSet B) (hinj : InjOn (sectionTransform γ e K) B) :
    γ.restrict (sectionTransform γ e K '' B) =
      Measure.map (sectionTransform γ e K)
        ((γ.restrict B).withDensity
          (fun x => ENNReal.ofReal (sectionJacobian γ e ell K D x))) := by
  have hT : Continuous (sectionTransform γ e K) :=
    continuous_id.add ((cameronMartinInclusion γ).continuous.comp
      ((synthesis e).continuous.comp ((analysis e).continuous.comp hK)))
  ext A hA
  rw [Measure.map_apply hT.measurable hA,
    withDensity_apply _ (hT.measurable hA)]
  have h := lintegral_image_sectionTransform γ hcenter he hell hK hD hDc B hB hinj
    (A.indicator 1) (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at h
  rw [h, ← lintegral_indicator (hT.measurable hA)]
  apply lintegral_congr
  intro x
  by_cases hx : sectionTransform γ e K x ∈ A
  · simp only [indicator_of_mem hx, Pi.one_apply, one_mul,
      indicator_of_mem (show x ∈ sectionTransform γ e K ⁻¹' A from hx)]
  · simp only [indicator_of_notMem hx, zero_mul,
      indicator_of_notMem (show x ∉ sectionTransform γ e K ⁻¹' A from hx)]

end NlsGge.Probability.RamerJacobiFiniteChange
