import NlsGge.Probability.RamerJacobiDivergence
import NlsGge.Probability.RamerJacobiFiniteC1
import NlsGge.Probability.RamerJacobiGaussianLaw
import NlsGge.Probability.RamerJacobiSlicing

/-!
# Finite CM sections of an H-C¹ field

The coordinate field is evaluated at the reconstructed ambient point. Its
Fréchet derivative is the compression of the actual H derivative. The coordinate
trace and pairing have the literal real normalization of Ramer §4.2.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiProjection

open NlsGge.Analysis.RegularizedDeterminant NlsGge.Ramer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} [Fintype ι]

/-- Synthesis from the finite standard real coordinate space. -/
def synthesis (e : ι → H) : EuclideanSpace ℝ ι →L[ℝ] H :=
  ∑ i, (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)).smulRight (e i)

/-- The finite CM coordinate map. -/
def analysis (e : ι → H) : H →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ i, (innerSL ℝ (e i)).smulRight (EuclideanSpace.basisFun ι ℝ i)

theorem synthesis_apply (e : ι → H) (u : EuclideanSpace ℝ ι) :
    synthesis e u = ∑ i, u i • e i := by
  simp only [synthesis, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, EuclideanSpace.basisFun_inner]

@[simp] theorem analysis_apply (e : ι → H) (h : H) (i : ι) :
    analysis e h i = inner ℝ (e i) h := by
  classical
  simp [analysis, sum_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.basisFun_apply, Pi.single_apply, mul_ite]

@[simp] theorem synthesis_basisFun (e : ι → H) (i : ι) :
    synthesis e (EuclideanSpace.basisFun ι ℝ i) = e i := by
  classical
  simp [synthesis_apply, EuclideanSpace.basisFun_apply]

/-- Bessel's inequality gives the dimension-free coordinate contraction. -/
theorem norm_analysis_sq_le {e : ι → H} (he : Orthonormal ℝ e) (h : H) :
    ‖analysis e h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [analysis_apply, Real.norm_eq_abs, sq_abs] using
    (he.sum_inner_products_le (s := Finset.univ) h)

/-- Compression into any finite orthonormal family has exactly its matrix
Hilbert--Schmidt square; no ambient operator norm replaces the HS norm. -/
theorem hsNormSq_compression (e : ι → H) (A : H →L[ℝ] H) :
    hsNormSq ((analysis e).comp (A.comp (synthesis e))) =
      ∑ i, ∑ j, (inner ℝ (e i) (A (e j))) ^ 2 := by
  rw [← hsNormSq_eq (EuclideanSpace.basisFun ι ℝ)]
  simp only [ContinuousLinearMap.comp_apply, synthesis_basisFun,
    EuclideanSpace.basisFun_inner, analysis_apply]

/-- The finite compression is bounded by the energy of its input columns.
This retains the tail energy needed for L² convergence of projected sums. -/
theorem hsNormSq_compression_le_columns {e : ι → H}
    (he : Orthonormal ℝ e) (A : H →L[ℝ] H) :
    hsNormSq ((analysis e).comp (A.comp (synthesis e))) ≤
      ∑ j, ‖A (e j)‖ ^ 2 := by
  rw [hsNormSq_compression, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Real.norm_eq_abs, sq_abs] using
    (he.sum_inner_products_le (s := Finset.univ) (A (e j)))

/-- A finite compression sees at most the genuine ambient HS energy. -/
theorem hsNormSq_compression_le [CompleteSpace H] {e : ι → H}
    (he : Orthonormal ℝ e) (A : HilbertSchmidt H H) :
    hsNormSq ((analysis e).comp ((HilbertSchmidt.toCLM A).comp (synthesis e))) ≤
      ‖A‖ ^ 2 :=
  (hsNormSq_compression_le_columns he _).trans (sum_norm_sq_orthonormal_le A e he)

section FiniteIntegral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Nonnegative form of the finite C¹ estimate. Infinite right-hand energy
is retained as infinity; no divergent real integral is used. -/
theorem lintegral_sq_divergence_le_c1 {F : V → V} (hF : ContDiff ℝ 1 F) :
    (∫⁻ x, ENNReal.ofReal (finiteGaussianDivergence F x ^ 2) ∂(finiteStdGaussian V)) ≤
      (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂(finiteStdGaussian V)) +
      ∫⁻ x, ENNReal.ofReal (hsNormSq (fderiv ℝ F x)) ∂(finiteStdGaussian V) := by
  have hFm : AEStronglyMeasurable (fun x => ‖F x‖ ^ 2) (finiteStdGaussian V) :=
    (hF.continuous.norm.pow 2).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (fun x => hsNormSq (fderiv ℝ F x))
      (finiteStdGaussian V) :=
    (RamerJacobiFiniteC1.continuous_hsNormSq.comp
      (hF.continuous_fderiv one_ne_zero)).aestronglyMeasurable
  by_cases hIF : Integrable (fun x => ‖F x‖ ^ 2) (finiteStdGaussian V)
  · by_cases hID : Integrable (fun x => hsNormSq (fderiv ℝ F x)) (finiteStdGaussian V)
    · obtain ⟨hIδ, hle⟩ := RamerJacobiFiniteC1.integral_sq_divergence_le_c1 hF hIF hID
      rw [← ofReal_integral_eq_lintegral_ofReal hIδ
        (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hIF
        (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hID
        (Filter.Eventually.of_forall fun _ => hsNormSq_nonneg _),
        ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => hsNormSq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle
    · have htop : (∫⁻ x, ENNReal.ofReal (hsNormSq (fderiv ℝ F x))
          ∂(finiteStdGaussian V)) = ⊤ := by
        by_contra hne
        exact hID ((lintegral_ofReal_ne_top_iff_integrable hDm
          (Filter.Eventually.of_forall fun _ => hsNormSq_nonneg _)).mp hne)
      rw [htop, add_top]
      exact le_top
  · have htop : (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂(finiteStdGaussian V)) = ⊤ := by
      by_contra hne
      exact hIF ((lintegral_ofReal_ne_top_iff_integrable hFm
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp hne)
    rw [htop, top_add]
    exact le_top

end FiniteIntegral

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

local instance cmComplete : CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

/-- The section field at complementary base point y. -/
def sectionField (e : ι → CameronMartinSpace γ)
    (K : E → CameronMartinSpace γ) (y : E) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun u => analysis e (K (y + cameronMartinInclusion γ (synthesis e u)))

/-- The derivative is obtained by two genuine continuous linear compositions. -/
theorem hasFDerivAt_sectionField
    (e : ι → CameronMartinSpace γ) {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (y : E) (u : EuclideanSpace ℝ ι) :
    HasFDerivAt (sectionField γ e K y)
      ((analysis e).comp ((HilbertSchmidt.toCLM
        (D (y + cameronMartinInclusion γ (synthesis e u)))).comp (synthesis e))) u := by
  exact (analysis e).hasFDerivAt.comp u
    ((RamerJacobiProbe.hasFDerivAt_cm_fiber γ hD y (synthesis e u)).comp u
      (synthesis e).hasFDerivAt)

/-- Every finite section has exactly C¹ regularity under the approved H-C¹
hypotheses. No ambient differentiability is assumed. -/
theorem contDiff_sectionField
    (e : ι → CameronMartinSpace γ) {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D) (y : E) :
    ContDiff ℝ 1 (sectionField γ e K y) :=
  (analysis e).contDiff.comp
    ((RamerJacobiProbe.contDiff_one_cm_fiber γ hD hDc y).comp (synthesis e).contDiff)

/-- Coordinate divergence is pairing minus the real compressed trace. -/
theorem divergence_sectionField
    (e : ι → CameronMartinSpace γ) {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (y : E) (u : EuclideanSpace ℝ ι) :
    finiteGaussianDivergence (sectionField γ e K y) u =
      ∑ j, (inner ℝ (K (y + cameronMartinInclusion γ (synthesis e u))) (e j) * u j -
        inner ℝ (HilbertSchmidt.toCLM
          (D (y + cameronMartinInclusion γ (synthesis e u))) (e j)) (e j)) := by
  rw [finiteGaussianDivergence, (hasFDerivAt_sectionField γ e hD y u).fderiv,
    ← traceCLM_apply, traceCLM_eq_sum (EuclideanSpace.basisFun ι ℝ)]
  simp only [ContinuousLinearMap.comp_apply, synthesis_basisFun,
    EuclideanSpace.basisFun_inner, analysis_apply]
  rw [PiLp.inner_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sectionField, analysis_apply, RCLike.inner_apply, conj_trivial]
  rw [real_inner_comm (e j), real_inner_comm (e j)]

/-- Gaussian slicing in the SAME Euclidean inner-product space as the finite
C¹ estimate, with the complementary marginal outside. -/
theorem lintegral_reconstruct_euclidean
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂γ = ∫⁻ y, ∫⁻ u : EuclideanSpace ℝ ι,
      f (y + cameronMartinInclusion γ (synthesis e u)) ∂(finiteStdGaussian _)
      ∂(γ.map (RamerJacobiSlicing.finiteAmbientRemainder γ e ell)) := by
  rw [RamerJacobiSlicing.lintegral_coordinate_slices γ hcenter he hell f hf]
  have hm : Measurable (fun p : EuclideanSpace ℝ ι × E =>
      f (p.2 + cameronMartinInclusion γ (synthesis e p.1))) :=
    hf.comp (by fun_prop)
  calc
    _ = ∫⁻ u : EuclideanSpace ℝ ι, ∫⁻ y,
        f (y + cameronMartinInclusion γ (synthesis e u))
        ∂(γ.map (RamerJacobiSlicing.finiteAmbientRemainder γ e ell))
        ∂(finiteStdGaussian _) := by
      rw [RamerJacobiGaussianLaw.finiteStdGaussian_eq_stdGaussian,
        ← map_pi_eq_stdGaussian,
        lintegral_map hm.lintegral_prod_right' (by fun_prop)]
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro y
      congr 1
      simp only [synthesis_apply, map_sum, map_smul, add_comm]
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- The finite coordinate duals vanish on the actual complementary projection,
pointwise, before passing to its law. -/
theorem dual_remainder
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (x : E) (i : ι) :
    ell i (RamerJacobiSlicing.finiteAmbientRemainder γ e ell x) = 0 := by
  classical
  rw [RamerJacobiSlicing.finiteAmbientRemainder, sub_apply,
    ContinuousLinearMap.id_apply, map_sub,
    RamerJacobiSlicing.finiteAmbientProjection_apply, map_sum]
  simp only [map_smul, RamerJacobiSlicing.dual_inclusion γ hcenter hell,
    orthonormal_iff_ite.mp he, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

/-- Coordinates of a reconstructed point are the genuine variance-one
coordinates when the complementary point is in their joint kernel. -/
theorem dual_reconstruction
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {y : E} (hy : ∀ i, ell i y = 0) (u : EuclideanSpace ℝ ι) (i : ι) :
    ell i (y + cameronMartinInclusion γ (synthesis e u)) = u i := by
  classical
  simp only [map_add, hy, zero_add, synthesis_apply, map_sum, map_smul,
    RamerJacobiSlicing.dual_inclusion γ hcenter hell, orthonormal_iff_ite.mp he,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

/-- The fiber's Gaussian divergence equals the actual ambient finite sum.
The K and D entries are evaluated at the reconstructed x, never at P x. -/
theorem divergence_sectionField_eq_ambient
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    {y : E} (hy : ∀ i, ell i y = 0) (u : EuclideanSpace ℝ ι) :
    finiteGaussianDivergence (sectionField γ e K y) u =
      ∑ j, (inner ℝ (K (y + cameronMartinInclusion γ (synthesis e u))) (e j) *
        ell j (y + cameronMartinInclusion γ (synthesis e u)) -
        inner ℝ (HilbertSchmidt.toCLM
          (D (y + cameronMartinInclusion γ (synthesis e u))) (e j)) (e j)) := by
  simp only [divergence_sectionField γ e hD,
    dual_reconstruction γ hcenter he hell hy]

/-- Finite-section estimate on the original Banach Gaussian space. This is
the dimension-free nonnegative estimate used in Ramer §4.2, valid before
assuming that either global energy is finite. -/
theorem lintegral_finite_divergence_sq_le_columns
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, (inner ℝ (K x) (e j) * ell j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))) ^ 2) ∂γ) ≤
      (∫⁻ x, ENNReal.ofReal (‖analysis e (K x)‖ ^ 2) ∂γ) +
      ∫⁻ x, ENNReal.ofReal ((∑ j, ‖HilbertSchmidt.toCLM (D x) (e j)‖ ^ 2)) ∂γ := by
  let R := RamerJacobiSlicing.finiteAmbientRemainder γ e ell
  let δ : E → ℝ := fun x => ∑ j, (inner ℝ (K x) (e j) * ell j x -
    inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))
  have hδ : Continuous δ := by
    apply continuous_finsetSum
    intro j _
    exact ((hK.inner continuous_const).mul (ell j).continuous).sub
      (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply
        continuous_const).inner continuous_const)
  have hKm : Measurable (fun x => ENNReal.ofReal (‖analysis e (K x)‖ ^ 2)) :=
    ((analysis e).continuous.comp hK).norm.pow 2 |>.measurable.ennreal_ofReal
  have hDm : Measurable (fun x => ENNReal.ofReal ((∑ j, ‖HilbertSchmidt.toCLM (D x) (e j)‖ ^ 2))) :=
    (continuous_finsetSum _ fun j _ =>
      (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply
        continuous_const).norm.pow 2)).measurable.ennreal_ofReal
  have hKmProd : Measurable (fun p : E × EuclideanSpace ℝ ι =>
      ENNReal.ofReal (‖analysis e (K (p.1 + cameronMartinInclusion γ (synthesis e p.2)))‖ ^ 2)) :=
    hKm.comp ((continuous_fst.add ((cameronMartinInclusion γ).continuous.comp
      ((synthesis e).continuous.comp continuous_snd))).measurable)
  have hker : ∀ᵐ y ∂γ.map R, ∀ j, ell j y = 0 := by
    apply ae_all_iff.mpr
    intro j
    apply (ae_map_iff R.measurable.aemeasurable
      (isClosed_eq (ell j).continuous (continuous_const (y := (0 : ℝ)))).measurableSet).mpr
    exact Filter.Eventually.of_forall fun x => dual_remainder γ hcenter he hell x j
  change (∫⁻ x, ENNReal.ofReal (δ x ^ 2) ∂γ) ≤ _
  rw [lintegral_reconstruct_euclidean γ hcenter he hell
    (fun x => ENNReal.ofReal (δ x ^ 2)) (hδ.pow 2).measurable.ennreal_ofReal]
  calc
    _ ≤ ∫⁻ y, ((∫⁻ u : EuclideanSpace ℝ ι,
          ENNReal.ofReal (‖analysis e (K (y + cameronMartinInclusion γ (synthesis e u)))‖ ^ 2)
          ∂(finiteStdGaussian _)) +
        ∫⁻ u : EuclideanSpace ℝ ι,
          ENNReal.ofReal ((∑ j, ‖HilbertSchmidt.toCLM (D (y + cameronMartinInclusion γ (synthesis e u))) (e j)‖ ^ 2))
          ∂(finiteStdGaussian _)) ∂γ.map R := by
      apply lintegral_mono_ae
      filter_upwards [hker] with y hy
      have hid (u : EuclideanSpace ℝ ι) :
          δ (y + cameronMartinInclusion γ (synthesis e u)) =
            finiteGaussianDivergence (sectionField γ e K y) u :=
        (divergence_sectionField_eq_ambient γ hcenter he hell hD hy u).symm
      simp_rw [hid]
      apply (lintegral_sq_divergence_le_c1 (contDiff_sectionField γ e hD hDc y)).trans
      apply add_le_add
      · exact le_rfl
      · apply lintegral_mono
        intro u
        apply ENNReal.ofReal_le_ofReal
        rw [(hasFDerivAt_sectionField γ e hD y u).fderiv]
        exact hsNormSq_compression_le_columns he _
    _ = _ := by
      rw [lintegral_add_left hKmProd.lintegral_prod_right']
      exact congrArg₂ (· + ·)
        (lintegral_reconstruct_euclidean γ hcenter he hell _ hKm).symm
        (lintegral_reconstruct_euclidean γ hcenter he hell _ hDm).symm

/-- Finite-section estimate on the original Banach Gaussian space. This is
the dimension-free nonnegative estimate used in Ramer §4.2, valid before
assuming that either global energy is finite. -/
theorem lintegral_finite_divergence_sq_le
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, (inner ℝ (K x) (e j) * ell j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))) ^ 2) ∂γ) ≤
      (∫⁻ x, ENNReal.ofReal (‖K x‖ ^ 2) ∂γ) +
      ∫⁻ x, ENNReal.ofReal (‖D x‖ ^ 2) ∂γ := by
  apply (lintegral_finite_divergence_sq_le_columns γ hcenter he hell hK hD hDc).trans
  exact add_le_add
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (norm_analysis_sq_le he (K x)))
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (sum_norm_sq_orthonormal_le (D x) e he))

/-- Under the source's global L² hypotheses the finite divergence square
is integrable, and the sharp column estimate becomes an ordinary real integral
inequality. This is an intermediate §4.2 theorem, not the local root theorem. -/
theorem integral_finite_divergence_sq_le_columns
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    let δ : E → ℝ := fun x => ∑ j, (inner ℝ (K x) (e j) * ell j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))
    Integrable (fun x => δ x ^ 2) γ ∧
      (∫ x, δ x ^ 2 ∂γ) ≤ (∫ x, ‖analysis e (K x)‖ ^ 2 ∂γ) +
        ∫ x, ∑ j, ‖HilbertSchmidt.toCLM (D x) (e j)‖ ^ 2 ∂γ := by
  dsimp only
  let δ : E → ℝ := fun x => ∑ j, (inner ℝ (K x) (e j) * ell j x -
    inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))
  have hδ : Continuous δ := by
    apply continuous_finsetSum
    intro j _
    exact ((hK.inner continuous_const).mul (ell j).continuous).sub
      (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply
        continuous_const).inner continuous_const)
  have hC : Continuous (fun x => ‖analysis e (K x)‖ ^ 2) :=
    ((analysis e).continuous.comp hK).norm.pow 2
  have hB : Continuous (fun x => ∑ j, ‖HilbertSchmidt.toCLM (D x) (e j)‖ ^ 2) :=
    continuous_finsetSum _ fun j _ =>
      (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply
        continuous_const).norm.pow 2)
  have hIC : Integrable (fun x => ‖analysis e (K x)‖ ^ 2) γ :=
    hIK.mono' hC.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_analysis_sq_le he (K x))
  have hIB : Integrable (fun x => ∑ j, ‖HilbertSchmidt.toCLM (D x) (e j)‖ ^ 2) γ :=
    hID.mono' hB.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sum_norm_sq_orthonormal_le (D x) e he)
  have hle := lintegral_finite_divergence_sq_le_columns γ hcenter he hell hK hD hDc
  rw [← ofReal_integral_eq_lintegral_ofReal hIC
      (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hIB
      (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hle
  have hIδ : Integrable (fun x => δ x ^ 2) γ :=
    (lintegral_ofReal_ne_top_iff_integrable (hδ.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
      ((hle.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hIδ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hIδ
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))).mp hle

/-- The sharp L² estimate for an arbitrary finite subset of an approved dual
CM basis. Its right side retains precisely the summable basis tail energy. -/
theorem integral_basis_divergence_sq_le
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) (s : Finset b.indices) :
    Integrable (fun x => (∑ j ∈ s, (inner ℝ (K x) (b.basis j) * b.dual j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j))) ^ 2) γ ∧
    (∫ x, (∑ j ∈ s, (inner ℝ (K x) (b.basis j) * b.dual j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j))) ^ 2 ∂γ) ≤
      ∫ x, ∑ j ∈ s, (inner ℝ (K x) (b.basis j) ^ 2 +
        ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2) ∂γ := by
  classical
  let e : s → CameronMartinSpace γ := fun j => b.basis j.val
  let ell : s → E →L[ℝ] ℝ := fun j => b.dual j.val
  have he : Orthonormal ℝ e := b.basis.orthonormal.comp _ Subtype.val_injective
  have hell : ∀ j, gaussianDualInFirstChaos γ (ell j) = e j := fun j => b.dual_eq j.val
  obtain ⟨hIδ, hle⟩ := integral_finite_divergence_sq_le_columns γ hcenter he hell hK hD hDc hIK hID
  have hcoord (x : E) : ‖analysis e (K x)‖ ^ 2 =
      ∑ j ∈ s, inner ℝ (K x) (b.basis j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [analysis_apply, e, real_inner_comm (K x)]
    exact Finset.sum_coe_sort s (fun j => inner ℝ (K x) (b.basis j) ^ 2)
  have hcol (x : E) : ∑ j : s, ‖HilbertSchmidt.toCLM (D x) (e j)‖ ^ 2 =
      ∑ j ∈ s, ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2 := by
    exact Finset.sum_coe_sort s
      (fun j => ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2)
  have hCI : Integrable (fun x => ∑ j ∈ s, inner ℝ (K x) (b.basis j) ^ 2) γ := by
    apply hIK.mono'
    · exact (continuous_finsetSum _ fun j _ => (hK.inner continuous_const).pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simpa only [real_inner_comm (K x), Real.norm_eq_abs, sq_abs] using
        b.basis.orthonormal.sum_inner_products_le (s := s) (K x)
  have hDI : Integrable (fun x => ∑ j ∈ s,
      ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2) γ := by
    apply hID.mono'
    · exact (continuous_finsetSum _ fun j _ =>
        (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply
          continuous_const).norm.pow 2)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sum_le_hasSum s (fun _ _ => sq_nonneg _) ((D x).hasSum_basis_sq b.basis)
  have hδeq (x : E) : (∑ j : s, (inner ℝ (K x) (e j) * ell j x -
        inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))) =
      ∑ j ∈ s, (inner ℝ (K x) (b.basis j) * b.dual j x -
        inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j)) := by
    exact Finset.sum_coe_sort s (fun j => inner ℝ (K x) (b.basis j) * b.dual j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j))
  simp_rw [hδeq] at hIδ hle
  refine ⟨hIδ, ?_⟩
  calc
    _ ≤ _ := hle
    _ = _ := by
      simp_rw [hcoord, hcol, Finset.sum_add_distrib]
      exact (integral_add hCI hDI).symm

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- A finite basis energy is bounded by the two genuine squared norms. -/
theorem basis_energy_sum_le (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (s : Finset b.indices) (x : E) :
    (∑ j ∈ s, (inner ℝ (K x) (b.basis j) ^ 2 +
      ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2)) ≤ ‖K x‖ ^ 2 + ‖D x‖ ^ 2 := by
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · simpa only [real_inner_comm (K x), Real.norm_eq_abs, sq_abs] using
      b.basis.orthonormal.sum_inner_products_le (s := s) (K x)
  · exact sum_le_hasSum s (fun _ _ => sq_nonneg _) ((D x).hasSum_basis_sq b.basis)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Every finite energy sum is integrable before interchanging sum and
integral. The derivative relation is not needed for this energy fact. -/
theorem integrable_basis_energy_sum
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) (s : Finset b.indices) :
    Integrable (fun x => ∑ j ∈ s, (inner ℝ (K x) (b.basis j) ^ 2 +
      ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2)) γ := by
  apply (hIK.add hID).mono'
  · exact (continuous_finsetSum _ fun j _ =>
      ((hK.inner continuous_const).pow 2).add
        (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply
          continuous_const).norm.pow 2)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact basis_energy_sum_le γ b K D s x

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The integrals of the basis energies form a summable nonnegative series.
Thus omitted basis sections have vanishing integrated tail energy. -/
theorem summable_integral_basis_energy
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    Summable (fun j => ∫ x, (inner ℝ (K x) (b.basis j) ^ 2 +
      ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2) ∂γ) := by
  classical
  have hIj (j : b.indices) : Integrable (fun x => inner ℝ (K x) (b.basis j) ^ 2 +
      ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2) γ := by
    simpa only [Finset.sum_singleton] using
      integrable_basis_energy_sum γ b hK hDc hIK hID {j}
  apply summable_of_sum_le
    (c := (∫ x, ‖K x‖ ^ 2 ∂γ) + ∫ x, ‖D x‖ ^ 2 ∂γ)
    (fun j => integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro s
  rw [← integral_finsetSum s (fun j _ => hIj j), ← integral_add hIK hID]
  exact integral_mono (integrable_basis_energy_sum γ b hK hDc hIK hID s)
    (hIK.add hID) (basis_energy_sum_le γ b K D s)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Membership in the finite numbered section is exactly the original
number bound. Empty, finite and infinite bases share this formula. -/
theorem mem_basis_section (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (n : ℕ) (j : b.indices) : j ∈ b.section γ n ↔ j.val < n := by
  classical
  simp only [RamerJacobiProbe.RamerProjectionBasis.section, Finset.mem_preimage,
    Finset.mem_range]

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem basis_section_mono (b : RamerJacobiProbe.RamerProjectionBasis γ) :
    Monotone (b.section γ) := by
  intro m n hmn j hj
  exact (mem_basis_section γ b n j).mpr (lt_of_lt_of_le ((mem_basis_section γ b m j).mp hj) hmn)

/-- Nested projection differences are exactly the sum on the finite set
difference. This identity keeps K and D at the same ambient point x. -/
theorem projectionDivergence_sub (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    {m n : ℕ} (hmn : m ≤ n) (x : E) :
    RamerJacobiProbe.projectionDivergence γ b K D n x -
      RamerJacobiProbe.projectionDivergence γ b K D m x =
    ∑ j ∈ b.section γ n \ b.section γ m,
      (inner ℝ (K x) (b.basis j) * b.dual j x -
        inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j)) := by
  classical
  exact (Finset.sum_sdiff_eq_sub (basis_section_mono γ b hmn)).symm

/-- Ramer §4.2: for each actual dual CM basis, globally square-integrable
H-C¹ fields have an L² limit of the literal projected pairing-minus-trace
sums. This theorem does not yet assert independence of the basis or remove
the global L² hypotheses by localization. -/
theorem exists_projection_l2_limit
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    ∃ d : E → ℝ, MemLp d 2 γ ∧
      Tendsto (fun n => eLpNorm
        (RamerJacobiProbe.projectionDivergence γ b K D n - d) 2 γ) atTop (𝓝 0) := by
  classical
  let a := RamerJacobiProbe.projectionDivergence γ b K D
  let g : b.indices → ℝ := fun j => ∫ x, (inner ℝ (K x) (b.basis j) ^ 2 +
    ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2) ∂γ
  let B : ℕ → ℝ := fun n => ∑ j ∈ b.section γ n, g j
  have hgs : Summable g := summable_integral_basis_energy γ b hK hDc hIK hID
  have hB : CauchySeq B := (hgs.hasSum.comp (b.section_tendsto γ)).cauchySeq
  have hIj (j : b.indices) : Integrable (fun x => inner ℝ (K x) (b.basis j) ^ 2 +
      ‖HilbertSchmidt.toCLM (D x) (b.basis j)‖ ^ 2) γ := by
    simpa only [Finset.sum_singleton] using
      integrable_basis_energy_sum γ b hK hDc hIK hID {j}
  have hmem (n : ℕ) : MemLp (a n) 2 γ :=
    (memLp_two_iff_integrable_sq
      (RamerJacobiProbe.continuous_projectionDivergence γ b hK hDc n).aestronglyMeasurable).mpr
      (integral_basis_divergence_sq_le γ hcenter b hK hD hDc hIK hID (b.section γ n)).1
  let v : ℕ → Lp ℝ 2 γ := fun n => (hmem n).toLp (a n)
  have hnorm (n m : ℕ) : dist (v n) (v m) ^ 2 = ∫ x, (a n x - a m x) ^ 2 ∂γ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v n) (v m), (hmem n).coeFn_toLp,
      (hmem m).coeFn_toLp] with x hsub hn hm
    simp only [hsub, Pi.sub_apply, v, hn, hm, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
  have hbound {m n : ℕ} (hmn : m ≤ n) : dist (v n) (v m) ^ 2 ≤ B n - B m := by
    rw [hnorm]
    have heq (x : E) : a n x - a m x =
        ∑ j ∈ b.section γ n \ b.section γ m, (inner ℝ (K x) (b.basis j) * b.dual j x -
          inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j)) :=
      projectionDivergence_sub γ b K D hmn x
    simp_rw [heq]
    apply (integral_basis_divergence_sq_le γ hcenter b hK hD hDc hIK hID
      (b.section γ n \ b.section γ m)).2.trans_eq
    rw [integral_finsetSum _ (fun j _ => hIj j)]
    exact Finset.sum_sdiff_eq_sub (basis_section_mono γ b hmn)
  have hc : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hB (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hdist : dist (v n) (v m) ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · exact (hbound hmn).trans_lt
          ((le_abs_self (B n - B m)).trans_lt (hN n hn m hm))
      · rw [dist_comm (v n) (v m)]
        exact (hbound hnm).trans_lt
          ((le_abs_self (B m - B n)).trans_lt (hN m hm n hn))
    nlinarith only [hdist, dist_nonneg (x := v n) (y := v m), hε]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w, Lp.memLp w, ?_⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v w).mp hw
  apply ht.congr'
  exact Filter.Eventually.of_forall fun n =>
    eLpNorm_congr_ae ((hmem n).coeFn_toLp.sub Filter.EventuallyEq.rfl)

/-- The fixed-basis L² limit satisfies both approved subsequence clauses on
every restricted domain, with a single representative. Basis independence and
H-C¹ cutoff localization remain separate obligations. -/
theorem exists_projectionLimit_of_integrable
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    ∃ d : E → ℝ, MemLp d 2 γ ∧ ∀ U : Set E,
      RamerJacobiProbe.ProjectionLimit γ
        (RamerJacobiProbe.projectionDivergence γ b K D) U d := by
  obtain ⟨d, hd, ht⟩ := exists_projection_l2_limit γ hcenter b hK hD hDc hIK hID
  refine ⟨d, hd, fun U => ?_⟩
  apply RamerJacobiProbe.ProjectionLimit.of_tendstoInMeasure γ
    (fun n => (RamerJacobiProbe.continuous_projectionDivergence γ b hK hDc n).aestronglyMeasurable)
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun n => eLpNorm_mono_measure
      (RamerJacobiProbe.projectionDivergence γ b K D n - d) Measure.restrict_le_self)

end Ambient

end NlsGge.Probability.RamerJacobiProjection
