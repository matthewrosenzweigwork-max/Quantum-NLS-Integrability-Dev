import NlsGge.Probability.NoncenteredCameronMartin

/-!
# Finite Gaussian slicing in a Banach abstract Wiener space

A finite orthonormal family in the canonical Cameron–Martin space with actual
ambient dual representatives determines a continuous ambient projection.
Its Gaussian law is independent of the complementary Gaussian law. The product
of those laws reconstructs the original measure by addition. These are genuine
finite sections of the ambient Gaussian, without evaluating a field at Pₙx.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiSlicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (γ : Measure E) [IsGaussian γ]
  {ι : Type*} [Fintype ι]

/-- The ambient finite section determined by actual continuous dual elements. -/
def finiteAmbientProjection (e : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ) :
    E →L[ℝ] E :=
  ∑ i, (ell i).smulRight (cameronMartinInclusion γ (e i))

/-- The complementary ambient section; no ambient inner product is required. -/
def finiteAmbientRemainder (e : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ) :
    E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - finiteAmbientProjection γ e ell

theorem finiteAmbientProjection_apply (e : ι → CameronMartinSpace γ)
    (ell : ι → E →L[ℝ] ℝ) (x : E) :
    finiteAmbientProjection γ e ell x = ∑ i, ell i x • cameronMartinInclusion γ (e i) := by
  simp only [finiteAmbientProjection, sum_apply,
    ContinuousLinearMap.smulRight_apply]

/-- Covariance with an ambient dual is evaluation at its covariance vector.
The dual functions have finite second moments by the Gaussian hypothesis. -/
theorem covariance_dual (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (L M : E →L[ℝ] ℝ) :
    cov[L, M; γ] = M (cameronMartinInclusion γ (gaussianDualInFirstChaos γ L)) := by
  rw [covariance_eq_sub (IsGaussian.memLp_dual γ L 2 (by norm_num))
    (IsGaussian.memLp_dual γ M 2 (by norm_num)), hcenter L, hcenter M,
    zero_mul, sub_zero]
  change (∫ x, L x * M x ∂γ) = _
  calc
    _ = ∫ x, M x * L x ∂γ := integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
    _ = _ := (gaussianCovarianceVector_dual γ hcenter L M).symm


omit [Fintype ι] in
/-- Dual representatives pair with actual ambient CM inclusions by the
intrinsic real CM inner product, at the source's standard Gaussian parameter one. -/
theorem dual_inclusion (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (i j : ι) : ell i (cameronMartinInclusion γ (e j)) = inner ℝ (e i) (e j) := by
  rw [cameronMartinInclusion_dual γ hcenter]
  change inner ℝ (gaussianDualInFirstChaos γ (ell i)) (e j) = _
  rw [hell i]

/-- The finite section fixes each included CM basis vector. -/
theorem projection_inclusion (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (j : ι) :
    finiteAmbientProjection γ e ell (cameronMartinInclusion γ (e j)) =
      cameronMartinInclusion γ (e j) := by
  classical
  rw [finiteAmbientProjection_apply]
  simp only [dual_inclusion γ hcenter hell, orthonormal_iff_ite.mp he,
    ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem remainder_inclusion (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (j : ι) :
    finiteAmbientRemainder γ e ell (cameronMartinInclusion γ (e j)) = 0 := by
  rw [finiteAmbientRemainder, sub_apply,
    ContinuousLinearMap.id_apply, projection_inclusion γ hcenter he hell, sub_self]

/-- Every dual of the finite projection is uncorrelated with every dual of the
remainder. The zero-dimensional finite section is included. -/
theorem covariance_projection_remainder
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (L M : E →L[ℝ] ℝ) :
    cov[L ∘ finiteAmbientProjection γ e ell, M ∘ finiteAmbientRemainder γ e ell; γ] = 0 := by
  have hrepr : L ∘ finiteAmbientProjection γ e ell =
      fun x => ∑ i, ell i x * L (cameronMartinInclusion γ (e i)) := by
    ext x
    simp only [Function.comp_apply, finiteAmbientProjection_apply, map_sum, map_smul,
      smul_eq_mul]
  rw [hrepr]
  change cov[(fun x => ∑ i, ell i x * L (cameronMartinInclusion γ (e i))),
    M.comp (finiteAmbientRemainder γ e ell); γ] = 0
  rw [covariance_fun_sum_left
    (fun i => (IsGaussian.memLp_dual γ (ell i) 2 (by norm_num)).mul_const _)
    (IsGaussian.memLp_dual γ (M.comp (finiteAmbientRemainder γ e ell)) 2 (by norm_num))]
  apply Finset.sum_eq_zero
  intro i _
  rw [covariance_mul_const_left]
  change cov[ell i, M.comp (finiteAmbientRemainder γ e ell); γ] * _ = 0
  rw [covariance_dual γ hcenter, hell i, ContinuousLinearMap.comp_apply,
    remainder_inclusion γ hcenter he hell, map_zero, zero_mul]

/-- Actual Gaussian finite/remainder independence on an arbitrary separable
Banach ambient, rather than on a specialized sequence-space carrier. -/
theorem indepFun_projection_remainder
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    IndepFun (finiteAmbientProjection γ e ell) (finiteAmbientRemainder γ e ell) γ := by
  have hG : HasGaussianLaw
      (fun x => (finiteAmbientProjection γ e ell x, finiteAmbientRemainder γ e ell x)) γ :=
    (IsGaussian.hasGaussianLaw_id (μ := γ)).map
      ((finiteAmbientProjection γ e ell).prod (finiteAmbientRemainder γ e ell))
  exact hG.indepFun_of_covariance_strongDual
    (covariance_projection_remainder γ hcenter he hell)

/-- The joint section law is the product of its actual Gaussian marginals. -/
theorem map_pair_projection_remainder
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    γ.map (fun x => (finiteAmbientProjection γ e ell x, finiteAmbientRemainder γ e ell x)) =
      (γ.map (finiteAmbientProjection γ e ell)).prod
        (γ.map (finiteAmbientRemainder γ e ell)) :=
  (indepFun_projection_remainder γ hcenter he hell).map_prod_eq_prod_map_map
    (finiteAmbientProjection γ e ell).measurable.aemeasurable
    (finiteAmbientRemainder γ e ell).measurable.aemeasurable

/-- Addition of independent finite and complementary sections reconstructs the
original Gaussian. All maps in this measure identity are continuous. -/
theorem map_add_product
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    Measure.map (fun p : E × E => p.1 + p.2)
      ((γ.map (finiteAmbientProjection γ e ell)).prod
        (γ.map (finiteAmbientRemainder γ e ell))) = γ := by
  rw [← map_pair_projection_remainder γ hcenter he hell,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hsum : (fun p : E × E => p.1 + p.2) ∘
      (fun x => (finiteAmbientProjection γ e ell x, finiteAmbientRemainder γ e ell x)) = id := by
    ext x
    simp only [Function.comp_apply, finiteAmbientRemainder, sub_apply,
      ContinuousLinearMap.id_apply, add_sub_cancel, id_eq]
  rw [hsum, Measure.map_id]


/-- The finite ambient section is a projection in the algebraic sense. -/
theorem projection_idempotent
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) (x : E) :
    finiteAmbientProjection γ e ell (finiteAmbientProjection γ e ell x) =
      finiteAmbientProjection γ e ell x := by
  rw [finiteAmbientProjection_apply γ e ell x, map_sum]
  simp only [map_smul, projection_inclusion γ hcenter he hell]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The finite Gaussian coordinates have a jointly Gaussian law. -/
theorem coordinates_hasGaussianLaw (ell : ι → E →L[ℝ] ℝ) :
    HasGaussianLaw (fun x i => ell i x) γ :=
  (IsGaussian.hasGaussianLaw_id (μ := γ)).map (ContinuousLinearMap.pi ell)

/-- The actual ambient dual coordinates of a CM orthonormal family are
independent real Gaussians. -/
theorem iIndepFun_coordinates
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    iIndepFun (fun i x => ell i x) γ := by
  apply (coordinates_hasGaussianLaw γ ell).iIndepFun_of_covariance_eq_zero
  intro i j hij
  rw [covariance_dual γ hcenter, hell i, dual_inclusion γ hcenter hell]
  exact he.inner_eq_zero hij.symm

omit [Fintype ι] in
/-- Every finite dual coordinate has mean zero and variance exactly one. -/
theorem map_coordinate_eq_gaussianReal
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) (i : ι) :
    γ.map (ell i) = gaussianReal 0 1 := by
  classical
  have hv : Var[ell i; γ] = 1 := by
    rw [← covariance_self (ell i).measurable.aemeasurable, covariance_dual γ hcenter, hell i, dual_inclusion γ hcenter hell]
    simpa only [ite_true] using orthonormal_iff_ite.mp he i i
  rw [IsGaussian.map_eq_gaussianReal, hcenter, hv]
  norm_num

/-- The whole finite coordinate law is the standard variance-one product,
including the empty coordinate family. -/
theorem map_coordinates_eq_pi
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    γ.map (fun x i => ell i x) = Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  rw [(iIndepFun_coordinates γ hcenter he hell).map_fun_eq_pi_map
    (fun i => (ell i).measurable.aemeasurable)]
  simp only [map_coordinate_eq_gaussianReal γ hcenter he hell]

/-- Finite Gaussian slicing as an iterated nonnegative integral. No
integrability assumption or totalized real integral is used here. -/
theorem lintegral_add_slices
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂γ = ∫⁻ y, ∫⁻ z, f (y + z)
      ∂(γ.map (finiteAmbientRemainder γ e ell)) ∂(γ.map (finiteAmbientProjection γ e ell)) := by
  conv_lhs => rw [← map_add_product γ hcenter he hell]
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop)]


/-- The ambient finite projection preserves all its chosen dual coordinates. -/
theorem coordinate_projection
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (x : E) (i : ι) : ell i (finiteAmbientProjection γ e ell x) = ell i x := by
  classical
  simp only [finiteAmbientProjection_apply, map_sum, map_smul, smul_eq_mul,
    dual_inclusion γ hcenter hell, orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Standard finite coordinates are independent of the complementary
Banach-valued Gaussian variable. -/
theorem indepFun_coordinates_remainder
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    IndepFun (fun x i => ell i x) (finiteAmbientRemainder γ e ell) γ := by
  have h := (indepFun_projection_remainder γ hcenter he hell).comp
    (φ := fun x i => ell i x) (ψ := id) (by fun_prop) measurable_id
  simpa only [Function.comp_def, coordinate_projection γ hcenter he hell, id_eq] using h

/-- The joint finite-coordinate/remainder law is an explicit Gaussian product. -/
theorem map_pair_coordinates_remainder
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    γ.map (fun x => ((fun i => ell i x), finiteAmbientRemainder γ e ell x)) =
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).prod
        (γ.map (finiteAmbientRemainder γ e ell)) := by
  rw [(indepFun_coordinates_remainder γ hcenter he hell).map_prod_eq_prod_map_map
    (by fun_prop) (finiteAmbientRemainder γ e ell).measurable.aemeasurable,
    map_coordinates_eq_pi γ hcenter he hell]

/-- Reconstruction from independent standard real coordinates and the actual
complementary Gaussian marginal. This is the finite AWS product decomposition. -/
theorem map_reconstruct_coordinates
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i) :
    Measure.map (fun p : (ι → ℝ) × E =>
      (∑ i, p.1 i • cameronMartinInclusion γ (e i)) + p.2)
      ((Measure.pi (fun _ : ι => gaussianReal 0 1)).prod
        (γ.map (finiteAmbientRemainder γ e ell))) = γ := by
  rw [← map_pair_coordinates_remainder γ hcenter he hell,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hsum : (fun p : (ι → ℝ) × E =>
      (∑ i, p.1 i • cameronMartinInclusion γ (e i)) + p.2) ∘
      (fun x => ((fun i => ell i x), finiteAmbientRemainder γ e ell x)) = id := by
    ext x
    simp only [Function.comp_apply, ← finiteAmbientProjection_apply, finiteAmbientRemainder,
      sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel, id_eq]
  rw [hsum, Measure.map_id]

/-- Gaussian Fubini in standard finite coordinates, at exactly variance one.
The integrand remains at the original reconstructed point y+i(h). -/
theorem lintegral_coordinate_slices
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂γ = ∫⁻ u, ∫⁻ y,
      f ((∑ i, u i • cameronMartinInclusion γ (e i)) + y)
      ∂(γ.map (finiteAmbientRemainder γ e ell))
      ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  conv_lhs => rw [← map_reconstruct_coordinates γ hcenter he hell]
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop)]

end NlsGge.Probability.RamerJacobiSlicing
