import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import NlsGge.Sobolev.PhysicalProjection
import NlsGge.Measure.FourierGaussian
import NlsGge.Measure.ScalarGaussianMoments
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
G04 first packet: genuine geometric weighted Hilbert carrier and finite laws.
The carrier and norm are those of WeightedRealHilbert; no regularity conclusion
is a hypothesis. The cutoff is real-linear on GeomE, and its underlying map is
also complex-linear on WeightedHilbert with the same weight. Support-only.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Measure

variable {lo up : ℝ}

/-- Literal geometric E_s weight, retaining the full rate. -/
def geomModeWeight (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) : ℝ :=
  rate b d.val n * jn n ^ (-2 * s)

theorem geomRate_pos (b : ℝ) (d : BoundedCoefficients lo up) (n : ℤ) :
    0 < rate b d.val n :=
  V_pos lo up b d.property.1 d.property.2.1 d _

theorem geomModeWeight_pos (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) :
    0 < geomModeWeight b d s n := by
  apply mul_pos (geomRate_pos b d n)
  apply Real.rpow_pos_of_pos
  unfold jn
  positivity

instance geomModeWeightPositive (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    Fact (∀ n : ℤ, 0 < geomModeWeight b d s n) := ⟨geomModeWeight_pos b d s⟩

/-- The actual complete real Hilbert carrier of weighted complex sequences. -/
abbrev GeomE (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :=
  WeightedRealHilbert (geomModeWeight b d s)

/-- Completeness is inherited from the identical weighted complex Hilbert norm. -/
instance geomECompleteSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    CompleteSpace (GeomE b d s) :=
  inferInstanceAs (CompleteSpace (WeightedHilbert (geomModeWeight b d s)))

/-- The coordinate sequence of the real restriction of scalars. -/
def geomCoordinates (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) : ℤ → ℂ :=
  (show WeightedHilbert (geomModeWeight b d s) from x)

theorem geomE_hasSum (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) :
    HasSum (fun n : ℤ => geomModeWeight b d s n * ‖geomCoordinates b d s x n‖ ^ 2)
      (‖x‖ ^ 2) :=
  weightedHilbert_hasSum (geomModeWeight b d s) x

theorem geomCoordinate_norm_le (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) (n : ℤ) :
    ‖geomCoordinates b d s x n‖ ≤ ‖x‖ / Real.sqrt (geomModeWeight b d s n) := by
  have hp := geomModeWeight_pos b d s n
  have hs := geomE_hasSum b d s x
  have hn : geomModeWeight b d s n * ‖geomCoordinates b d s x n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum n (fun k _ =>
      mul_nonneg (geomModeWeight_pos b d s k).le (sq_nonneg _))
  apply (le_div_iff₀ (Real.sqrt_pos.2 hp)).2
  have hsq : (‖geomCoordinates b d s x n‖ * Real.sqrt (geomModeWeight b d s n)) ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hp.le, mul_comm] using hn
  have hnon := norm_nonneg (geomCoordinates b d s x n)
  have hprod := mul_nonneg hnon (Real.sqrt_nonneg (geomModeWeight b d s n))
  nlinarith [sq_nonneg (‖geomCoordinates b d s x n‖ *
    Real.sqrt (geomModeWeight b d s n) - ‖x‖), norm_nonneg x]

/-- Each coordinate is a continuous real-linear functional with complex values. -/
def geomCoordinate (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) :
    GeomE b d s →L[ℝ] ℂ :=
  ({ toFun := fun x => geomCoordinates b d s x n
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : GeomE b d s →ₗ[ℝ] ℂ).mkContinuous
    (1 / Real.sqrt (geomModeWeight b d s n)) (fun x => by
      change ‖geomCoordinates b d s x n‖ ≤ (1 / Real.sqrt (geomModeWeight b d s n)) * ‖x‖
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using geomCoordinate_norm_le b d s x n)

/-- Symmetric cutoff, as a continuous real-linear endomorphism. -/
def geomProjection (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) :
    GeomE b d s →L[ℝ] GeomE b d s :=
  weightedRealProjectionContinuous (geomModeWeight b d s) (symmetricModes N)

theorem geomProjection_apply (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) (n : ℤ) :
    geomCoordinates b d s (geomProjection b d s N x) n =
      if n ∈ symmetricModes N then geomCoordinates b d s x n else 0 :=
  weightedRealProjection_apply _ _ _ _

theorem geomProjection_complexLinear (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) :
    (show WeightedHilbert (geomModeWeight b d s) from geomProjection b d s N x) =
      weightedProjectionContinuous (geomModeWeight b d s) (symmetricModes N)
        (show WeightedHilbert (geomModeWeight b d s) from x) := rfl

theorem geomProjection_idempotent (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) :
    geomProjection b d s N (geomProjection b d s N x) = geomProjection b d s N x :=
  weightedProjection_idempotent _ _ _

theorem geomProjection_orthogonal (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x y : GeomE b d s) :
    inner ℝ (geomProjection b d s N y) (x - geomProjection b d s N x) = 0 :=
  weightedRealProjection_range_residual _ _ _ _

theorem geomProjection_selfAdjoint (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x y : GeomE b d s) :
    inner ℝ (geomProjection b d s N x) y = inner ℝ x (geomProjection b d s N y) := by
  have h₁ := geomProjection_orthogonal b d s N y x
  have h₂ := geomProjection_orthogonal b d s N x y
  rw [inner_sub_right] at h₁ h₂
  rw [real_inner_comm x (geomProjection b d s N y),
    real_inner_comm (geomProjection b d s N x) (geomProjection b d s N y)] at h₂
  linarith

theorem geomProjection_range (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) :
    x ∈ Set.range (geomProjection b d s N) ↔
      ∀ n : ℤ, n ∉ symmetricModes N → geomCoordinates b d s x n = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ n hn
    simp only [geomProjection_apply, ite_eq_right hn]
  · intro hx
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext n
    change geomCoordinates b d s (geomProjection b d s N x) n = geomCoordinates b d s x n
    rw [geomProjection_apply]
    split_ifs with hn
    · rfl
    · exact (hx n hn).symm

theorem geomProjection_kernel (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) :
    geomProjection b d s N x = 0 ↔
      ∀ n ∈ symmetricModes N, geomCoordinates b d s x n = 0 := by
  constructor
  · intro hx n hn
    have h := congrArg (fun y => geomCoordinates b d s y n) hx
    rw [geomProjection_apply, ite_eq_left hn] at h
    exact h
  · intro hx
    apply Subtype.ext
    funext n
    change geomCoordinates b d s (geomProjection b d s N x) n = 0
    rw [geomProjection_apply]
    split_ifs with hn
    · exact hx n hn
    · rfl

theorem geomProjection_norm_sq (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) :
    ‖geomProjection b d s N x‖ ^ 2 =
      ∑ n ∈ symmetricModes N, geomModeWeight b d s n * ‖geomCoordinates b d s x n‖ ^ 2 := by
  rw [← (geomE_hasSum b d s (geomProjection b d s N x)).tsum_eq]
  rw [tsum_eq_sum (s := symmetricModes N) (fun n hn => by
    simp only [geomProjection_apply, ite_eq_right hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero])]
  apply Finset.sum_congr rfl
  intro n hn
  rw [geomProjection_apply, ite_eq_left hn]

theorem geomProjection_norm_le (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) (x : GeomE b d s) : ‖geomProjection b d s N x‖ ≤ ‖x‖ :=
  weightedRealProjection_norm_le _ _ _

theorem geomProjection_tendsto (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) :
    Tendsto (fun N : ℕ => geomProjection b d s N x) atTop (𝓝 x) :=
  weightedProjection_tendsto _ x

theorem geomProjection_tail_norm_sq_tendsto (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) :
    Tendsto (fun N : ℕ => ‖x - geomProjection b d s N x‖ ^ 2) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
    (((tendsto_const_nhds (x := x)).sub (geomProjection_tendsto b d s x)).norm.pow 2)

theorem geomCoordinate_apply (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (n : ℤ) (x : GeomE b d s) : geomCoordinate b d s n x = geomCoordinates b d s x n := rfl

theorem geomCoordinate_continuous (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (n : ℤ) : Continuous (fun x : GeomE b d s => geomCoordinates b d s x n) :=
  (geomCoordinate b d s n).continuous

theorem geom_mem_symmetricModes (N : ℕ) (n : ℤ) :
    n ∈ symmetricModes N ↔ |n| ≤ (N : ℤ) := by
  simp only [symmetricModes, Finset.mem_Icc, abs_le]

/-- Cache the canonical Hilbert adjoint instance at the literal carrier. -/
instance geomEEndStar (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    Star (GeomE b d s →L[ℝ] GeomE b d s) := by
  exact @ContinuousLinearMap.instStarId ℝ (GeomE b d s) inferInstance
    (inferInstance : NormedAddCommGroup (GeomE b d s))
    (weightedRealHilbertInnerProductSpace (geomModeWeight b d s)) (geomECompleteSpace b d s)

theorem geomProjection_isSelfAdjoint (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (N : ℕ) : IsSelfAdjoint (geomProjection b d s N) := by
  exact (@ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric ℝ (GeomE b d s) inferInstance
    (inferInstance : NormedAddCommGroup (GeomE b d s))
    (weightedRealHilbertInnerProductSpace (geomModeWeight b d s)) (geomECompleteSpace b d s)
    (geomProjection b d s N)).mpr (geomProjection_selfAdjoint b d s N)

/-- Literal finite product law, with all modes including zero. -/
def gammaN (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ) : Measure (FourierPlane N) :=
  Measure.pi (fun i => complexGaussian (rate b d.val (modeIndex N i)))

instance gammaN_probability (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ) :
    IsProbabilityMeasure (gammaN b d N) := by unfold gammaN; infer_instance

theorem finiteGaussian_coordinate_marginal {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    (finiteComplexGaussian a).map (fun z => z i) = complexGaussian (a i) :=
  (measurePreserving_eval (fun j => complexGaussian (a j)) i).map_eq

theorem finiteGaussian_independent {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    iIndepFun (fun i (z : ι → ℂ) => z i) (finiteComplexGaussian a) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

theorem gammaN_coordinate_marginal (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i : Fin (2 * N + 1)) :
    (gammaN b d N).map (fun z => z i) = complexGaussian (rate b d.val (modeIndex N i)) :=
  finiteGaussian_coordinate_marginal _ _

theorem gammaN_independent (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ) :
    iIndepFun (fun i (z : FourierPlane N) => z i) (gammaN b d N) :=
  finiteGaussian_independent _

theorem gammaN_integrable_sqNorm (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i : Fin (2 * N + 1)) :
    Integrable (fun z => ‖z i‖ ^ 2) (gammaN b d N) :=
  integrable_finiteComplexGaussian_sqNorm _ _

theorem gammaN_integral_sqNorm (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i : Fin (2 * N + 1)) :
    (∫ z, ‖z i‖ ^ 2 ∂gammaN b d N) = 1 / rate b d.val (modeIndex N i) :=
  integral_finiteComplexGaussian_sqNorm _ (fun i => geomRate_pos b d (modeIndex N i)) i

theorem finiteGaussian_density {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    finiteComplexGaussian a = (finiteComplexVolume ι).withDensity
      (fun z => ENNReal.ofReal ((∏ i, a i / Real.pi) *
        Real.exp (-(∑ i, a i * ‖z i‖ ^ 2)))) := by
  rw [finiteComplexGaussian_density a ha]
  congr 1
  funext z
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem finiteGaussian_integrable_kernel {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (fun z : ι → ℂ => Real.exp (-(∑ i, a i * ‖z i‖ ^ 2)))
      (finiteComplexVolume ι) := by
  simpa only [← Real.exp_sum, neg_mul, Finset.sum_neg_distrib] using
    integrable_finiteComplexGaussianKernel a ha

theorem finiteGaussian_normalizer {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    (∫ z : ι → ℂ, Real.exp (-(∑ i, a i * ‖z i‖ ^ 2)) ∂finiteComplexVolume ι) =
      ∏ i, Real.pi / a i := by
  have _hi := finiteGaussian_integrable_kernel a ha
  simpa only [← Real.exp_sum, neg_mul, Finset.sum_neg_distrib] using
    integral_finiteComplexGaussianKernel a ha

theorem gammaN_density (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ) :
    gammaN b d N = (planeVolume N).withDensity
      (fun z => ENNReal.ofReal ((∏ i, rate b d.val (modeIndex N i) / Real.pi) *
        Real.exp (-(∑ i, rate b d.val (modeIndex N i) * ‖z i‖ ^ 2)))) :=
  finiteGaussian_density _ (fun i => geomRate_pos b d (modeIndex N i))

theorem gammaN_integrable_kernel (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ) :
    Integrable (fun z : FourierPlane N =>
      Real.exp (-(∑ i, rate b d.val (modeIndex N i) * ‖z i‖ ^ 2))) (planeVolume N) :=
  finiteGaussian_integrable_kernel _ (fun i => geomRate_pos b d (modeIndex N i))

theorem gammaN_normalizer (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ) :
    (∫ z : FourierPlane N, Real.exp (-(∑ i, rate b d.val (modeIndex N i) * ‖z i‖ ^ 2))
      ∂planeVolume N) = ∏ i, Real.pi / rate b d.val (modeIndex N i) :=
  finiteGaussian_normalizer _ (fun i => geomRate_pos b d (modeIndex N i))

/-- The real component is the centered Gaussian used in the literal construction. -/
theorem complexGaussian_real_marginal (a : ℝ) :
    (complexGaussian a).map Complex.re = gaussianReal 0 (componentVariance a) := by
  rw [complexGaussian, Measure.map_map (by fun_prop) complexGaussian_measurable_transport]
  change ((gaussianReal 0 (componentVariance a)).prod
    (gaussianReal 0 (componentVariance a))).map Prod.fst = _
  simp only [Measure.map_fst_prod, measure_univ, one_smul]

/-- The imaginary component has the same centered Gaussian law. -/
theorem complexGaussian_imag_marginal (a : ℝ) :
    (complexGaussian a).map Complex.im = gaussianReal 0 (componentVariance a) := by
  rw [complexGaussian, Measure.map_map (by fun_prop) complexGaussian_measurable_transport]
  change ((gaussianReal 0 (componentVariance a)).prod
    (gaussianReal 0 (componentVariance a))).map Prod.snd = _
  simp only [Measure.map_snd_prod, measure_univ, one_smul]

theorem finiteGaussian_real_marginal {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    (finiteComplexGaussian a).map (fun z => (z i).re) =
      gaussianReal 0 (componentVariance (a i)) := by
  rw [show (fun z : ι → ℂ => (z i).re) = Complex.re ∘ (fun z => z i) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), finiteGaussian_coordinate_marginal,
    complexGaussian_real_marginal]

theorem finiteGaussian_imag_marginal {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    (finiteComplexGaussian a).map (fun z => (z i).im) =
      gaussianReal 0 (componentVariance (a i)) := by
  rw [show (fun z : ι → ℂ => (z i).im) = Complex.im ∘ (fun z => z i) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), finiteGaussian_coordinate_marginal,
    complexGaussian_imag_marginal]

theorem finiteGaussian_component_variance {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (i : ι) :
    (componentVariance (a i) : ℝ) = 1 / (2 * a i) :=
  componentVariance_coe _ (ha i)

theorem gammaN_real_marginal (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i : Fin (2 * N + 1)) :
    (gammaN b d N).map (fun z => (z i).re) =
      gaussianReal 0 (componentVariance (rate b d.val (modeIndex N i))) :=
  finiteGaussian_real_marginal _ _

theorem gammaN_imag_marginal (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i : Fin (2 * N + 1)) :
    (gammaN b d N).map (fun z => (z i).im) =
      gaussianReal 0 (componentVariance (rate b d.val (modeIndex N i))) :=
  finiteGaussian_imag_marginal _ _

theorem gammaN_component_variance (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i : Fin (2 * N + 1)) :
    (componentVariance (rate b d.val (modeIndex N i)) : ℝ) =
      1 / (2 * rate b d.val (modeIndex N i)) :=
  componentVariance_coe _ (geomRate_pos b d _)

private theorem complexGaussian_integrable_id (a : ℝ) :
    Integrable (fun z : ℂ => z) (complexGaussian a) := by
  apply Integrable.re_im_iff.mp
  exact ⟨integrable_complexGaussian_realLinear a Complex.reCLM,
    integrable_complexGaussian_realLinear a Complex.imCLM⟩

private theorem complexGaussian_integral_id (a : ℝ) :
    (∫ z : ℂ, z ∂complexGaussian a) = 0 := by
  have hi := complexGaussian_integrable_id a
  apply Complex.ext
  · calc
      (∫ z : ℂ, z ∂complexGaussian a).re = ∫ z : ℂ, z.re ∂complexGaussian a :=
        (Complex.reCLM.integral_comp_comm hi).symm
      _ = 0 := integral_complexGaussian_realLinear a Complex.reCLM
  · calc
      (∫ z : ℂ, z ∂complexGaussian a).im = ∫ z : ℂ, z.im ∂complexGaussian a :=
        (Complex.imCLM.integral_comp_comm hi).symm
      _ = 0 := integral_complexGaussian_realLinear a Complex.imCLM

private theorem complexGaussian_integrable_square (a : ℝ) :
    Integrable (fun z : ℂ => z * z) (complexGaussian a) := by
  refine (integrable_complexGaussian_sqNorm a).mono' (by fun_prop) ?_
  filter_upwards with z
  simp only [norm_mul, pow_two, le_refl]

private theorem complexGaussian_integral_re_im (a : ℝ) :
    (∫ z : ℂ, z.re * z.im ∂complexGaussian a) = 0 := by
  have hr : Integrable (fun z : ℂ => z.re ^ 2) (complexGaussian a) :=
    integrable_complexGaussian_realLinear_sq a Complex.reCLM
  have hi : Integrable (fun z : ℂ => z.im ^ 2) (complexGaussian a) :=
    integrable_complexGaussian_realLinear_sq a Complex.imCLM
  have hri : Integrable (fun z : ℂ => z.re * z.im) (complexGaussian a) :=
    (memLp_complexGaussian_realLinear a Complex.reCLM).integrable_mul
      (memLp_complexGaussian_realLinear a Complex.imCLM)
  have hrval : (∫ z : ℂ, z.re ^ 2 ∂complexGaussian a) = (componentVariance a : ℝ) := by
    simpa using integral_complexGaussian_realLinear_sq a Complex.reCLM
  have hival : (∫ z : ℂ, z.im ^ 2 ∂complexGaussian a) = (componentVariance a : ℝ) := by
    simpa using integral_complexGaussian_realLinear_sq a Complex.imCLM
  have hplus : (∫ z : ℂ, (z.re + z.im) ^ 2 ∂complexGaussian a) =
      (componentVariance a : ℝ) * 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      integral_complexGaussian_realLinear_sq a (Complex.reCLM + Complex.imCLM)
  have heq : (fun z : ℂ => (z.re + z.im) ^ 2) =
      (fun z : ℂ => (z.re ^ 2 + z.im ^ 2) + 2 * (z.re * z.im)) := by
    funext z
    ring
  have hrhi : Integrable (fun z : ℂ => z.re ^ 2 + z.im ^ 2) (complexGaussian a) := hr.add hi
  rw [heq, integral_add hrhi (hri.const_mul 2), integral_add hr hi,
    integral_const_mul, hrval, hival] at hplus
  linarith

private theorem complexGaussian_integral_square (a : ℝ) :
    (∫ z : ℂ, z * z ∂complexGaussian a) = 0 := by
  have hsq := complexGaussian_integrable_square a
  have hr : Integrable (fun z : ℂ => z.re ^ 2) (complexGaussian a) :=
    integrable_complexGaussian_realLinear_sq a Complex.reCLM
  have hi : Integrable (fun z : ℂ => z.im ^ 2) (complexGaussian a) :=
    integrable_complexGaussian_realLinear_sq a Complex.imCLM
  have hri : Integrable (fun z : ℂ => z.re * z.im) (complexGaussian a) :=
    (memLp_complexGaussian_realLinear a Complex.reCLM).integrable_mul
      (memLp_complexGaussian_realLinear a Complex.imCLM)
  apply Complex.ext
  · rw [show (∫ z : ℂ, z * z ∂complexGaussian a).re =
        ∫ z : ℂ, (z * z).re ∂complexGaussian a from
      (Complex.reCLM.integral_comp_comm hsq).symm]
    change (∫ z : ℂ, z.re * z.re - z.im * z.im ∂complexGaussian a) = 0
    simp only [← pow_two]
    rw [integral_sub hr hi]
    simp only [show (fun z : ℂ => z.re ^ 2) = (fun z => (Complex.reCLM z) ^ 2) from rfl,
      show (fun z : ℂ => z.im ^ 2) = (fun z => (Complex.imCLM z) ^ 2) from rfl,
      integral_complexGaussian_realLinear_sq]
    simp
  · rw [show (∫ z : ℂ, z * z ∂complexGaussian a).im =
        ∫ z : ℂ, (z * z).im ∂complexGaussian a from
      (Complex.imCLM.integral_comp_comm hsq).symm]
    change (∫ z : ℂ, z.re * z.im + z.im * z.re ∂complexGaussian a) = 0
    simp_rw [show ∀ z : ℂ, z.im * z.re = z.re * z.im from fun z => mul_comm _ _]
    rw [integral_add hri hri, complexGaussian_integral_re_im]
    norm_num

/-- Integrability precedes the mean/covariance identities. -/
theorem finiteGaussian_integrable_coordinate {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (i : ι) : Integrable (fun z : ι → ℂ => z i) (finiteComplexGaussian a) :=
  integrable_comp_eval (X := fun _ : ι => ℂ) (μ := fun j => complexGaussian (a j))
    (i := i) (complexGaussian_integrable_id (a i))

theorem finiteGaussian_mean {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    (∫ z : ι → ℂ, z i ∂finiteComplexGaussian a) = 0 := by
  have _hi := finiteGaussian_integrable_coordinate a i
  change (∫ z : ι → ℂ, z i ∂Measure.pi (fun j => complexGaussian (a j))) = 0
  rw [integral_comp_eval (X := fun _ : ι => ℂ) (μ := fun j => complexGaussian (a j))
    (i := i) (complexGaussian_integrable_id (a i)).aestronglyMeasurable]
  exact complexGaussian_integral_id _

theorem finiteGaussian_integrable_mul {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (i j : ι) :
    Integrable (fun z : ι → ℂ => z i * z j) (finiteComplexGaussian a) := by
  refine ((integrable_finiteComplexGaussian_sqNorm a i).add
    (integrable_finiteComplexGaussian_sqNorm a j)).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [norm_mul]
  change ‖z i‖ * ‖z j‖ ≤ ‖z i‖ ^ 2 + ‖z j‖ ^ 2
  nlinarith [sq_nonneg (‖z i‖ - ‖z j‖), sq_nonneg ‖z i‖, sq_nonneg ‖z j‖]

theorem finiteGaussian_integrable_mul_conj {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (i j : ι) :
    Integrable (fun z : ι → ℂ => z i * starRingEnd ℂ (z j)) (finiteComplexGaussian a) := by
  refine ((integrable_finiteComplexGaussian_sqNorm a i).add
    (integrable_finiteComplexGaussian_sqNorm a j)).mono' (by fun_prop) ?_
  filter_upwards with z
  simp only [norm_mul, Complex.norm_conj]
  change ‖z i‖ * ‖z j‖ ≤ ‖z i‖ ^ 2 + ‖z j‖ ^ 2
  nlinarith [sq_nonneg (‖z i‖ - ‖z j‖), sq_nonneg ‖z i‖, sq_nonneg ‖z j‖]

theorem finiteGaussian_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (i j : ι) :
    (∫ z : ι → ℂ, z i * starRingEnd ℂ (z j) ∂finiteComplexGaussian a) =
      if i = j then (1 / a i : ℂ) else 0 := by
  have _hi := finiteGaussian_integrable_mul_conj a i j
  by_cases hij : i = j
  · subst j
    simp only
    have heq : (fun z : ι → ℂ => z i * starRingEnd ℂ (z i)) =
        (fun z : ι → ℂ => ((‖z i‖ ^ 2 : ℝ) : ℂ)) := by
      funext z
      rw [Complex.mul_conj, Complex.sq_norm]
    rw [heq, integral_complex_ofReal, integral_finiteComplexGaussian_sqNorm a ha i]
    simp
  · rw [ite_eq_right hij]
    have hind := (finiteGaussian_independent a).indepFun hij
    have hind' : IndepFun (fun z : ι → ℂ => z i)
        (fun z : ι → ℂ => starRingEnd ℂ (z j)) (finiteComplexGaussian a) :=
      hind.comp measurable_id (by fun_prop)
    rw [hind'.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable
      (show Measurable (fun z : ι → ℂ => starRingEnd ℂ (z j)) by fun_prop).aestronglyMeasurable,
      finiteGaussian_mean, zero_mul]

theorem finiteGaussian_pseudocovariance {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (i j : ι) :
    (∫ z : ι → ℂ, z i * z j ∂finiteComplexGaussian a) = 0 := by
  have _hi := finiteGaussian_integrable_mul a i j
  by_cases hij : i = j
  · subst j
    change (∫ z : ι → ℂ, z i * z i ∂Measure.pi (fun j => complexGaussian (a j))) = 0
    rw [integral_comp_eval (X := fun _ : ι => ℂ) (μ := fun j => complexGaussian (a j))
      (i := i) (complexGaussian_integrable_square (a i)).aestronglyMeasurable]
    exact complexGaussian_integral_square _
  · have hind := (finiteGaussian_independent a).indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      finiteGaussian_mean, zero_mul]

theorem gammaN_covariance (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i j : Fin (2 * N + 1)) :
    (∫ z, z i * starRingEnd ℂ (z j) ∂gammaN b d N) =
      if i = j then (1 / rate b d.val (modeIndex N i) : ℂ) else 0 :=
  finiteGaussian_covariance _ (fun i => geomRate_pos b d (modeIndex N i)) i j

theorem gammaN_pseudocovariance (b : ℝ) (d : BoundedCoefficients lo up) (N : ℕ)
    (i j : Fin (2 * N + 1)) : (∫ z, z i * z j ∂gammaN b d N) = 0 :=
  finiteGaussian_pseudocovariance _ i j

/-- A smaller symmetric cutoff retains exactly the same integer mode labels. -/
def geomCutoffIndex {N M : ℕ} (hNM : N ≤ M) (i : Fin (2 * N + 1)) : Fin (2 * M + 1) :=
  ⟨i.val + (M - N), by have hi := i.isLt; omega⟩

theorem geomCutoffIndex_mode {N M : ℕ} (hNM : N ≤ M) (i : Fin (2 * N + 1)) :
    modeIndex M (geomCutoffIndex hNM i) = modeIndex N i := by
  dsimp [geomCutoffIndex, modeIndex]
  omega

theorem geomCutoffIndex_injective {N M : ℕ} (hNM : N ≤ M) :
    Function.Injective (geomCutoffIndex hNM) := by
  intro i j hij
  apply modeIndex_injective N
  simpa only [geomCutoffIndex_mode] using congrArg (modeIndex M) hij

/-- Ordinary coordinate restriction, with no rescaling or change of Fourier sign. -/
def geomCutoffRestrict {N M : ℕ} (hNM : N ≤ M) (z : FourierPlane M) : FourierPlane N :=
  fun i => z (geomCutoffIndex hNM i)

theorem finiteGaussian_restrict {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ℝ) (e : ι → κ) (he : Function.Injective e) :
    (finiteComplexGaussian a).map (fun z : κ → ℂ => fun i => z (e i)) =
      finiteComplexGaussian (fun i => a (e i)) := by
  have hind := (finiteGaussian_independent a).precomp he
  rw [hind.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)]
  simp_rw [finiteGaussian_coordinate_marginal]
  rfl

theorem gammaN_consistent (b : ℝ) (d : BoundedCoefficients lo up)
    {N M : ℕ} (hNM : N ≤ M) :
    (gammaN b d M).map (geomCutoffRestrict hNM) = gammaN b d N := by
  change (finiteComplexGaussian (fun i => rate b d.val (modeIndex M i))).map
    (fun z => fun i => z (geomCutoffIndex hNM i)) = _
  rw [finiteGaussian_restrict _ _ (geomCutoffIndex_injective hNM)]
  simp only [geomCutoffIndex_mode]
  rfl

end LiebLiniger.FixedPeriod.Conditional.Nls004
