import NlsGge.Measure.ScalarGaussian
import NlsGge.Measure.ScalarGaussianMoments
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPlanarLaplace
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Analysis.RCLike.Extend
/-!
# Proper complex Gaussian law identification

Generic MO-17 supporting lemmas, independent of its unapproved source-facing
commands. The scalar law is identified from its actual mean, pseudo-covariance
and second moment, with zero variance retained. A centered proper Gaussian on
any separable complex Banach space is determined by all directional complex
second moments. No diagonalization or independence is assumed by these lemmas.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Vanishing scalar pseudo-covariance forces isotropic real second moments. -/
theorem proper_scalar_second_moments
    (μ : Measure ℂ) [IsGaussian μ]
    (hpseudo : (∫ z : ℂ, z * z ∂μ) = 0) :
    (∫ z : ℂ, z.re ^ 2 ∂μ) = (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) / 2 ∧
    (∫ z : ℂ, z.im ^ 2 ∂μ) = (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) / 2 ∧
    (∫ z : ℂ, z.re * z.im ∂μ) = 0 := by
  have hm : MemLp (fun z : ℂ => z) 2 μ := IsGaussian.memLp_two_id
  have hr : Integrable (fun z : ℂ => z.re ^ 2) μ := hm.re.integrable_sq
  have hi : Integrable (fun z : ℂ => z.im ^ 2) μ := hm.im.integrable_sq
  have hri : Integrable (fun z : ℂ => z.re * z.im) μ := hm.re.integrable_mul hm.im
  have hzz : Integrable (fun z : ℂ => z * z) μ := hm.integrable_mul hm
  have hreal := congrArg Complex.re hpseudo
  have himag := congrArg Complex.im hpseudo
  change RCLike.re (∫ z : ℂ, z * z ∂μ) = 0 at hreal
  rw [← integral_re hzz] at hreal
  change RCLike.im (∫ z : ℂ, z * z ∂μ) = 0 at himag
  rw [← integral_im hzz] at himag
  change (∫ z : ℂ, z.re * z.re - z.im * z.im ∂μ) = 0 at hreal
  change (∫ z : ℂ, z.re * z.im + z.im * z.re ∂μ) = 0 at himag
  have hdiff : (∫ z : ℂ, z.re ^ 2 ∂μ) - (∫ z : ℂ, z.im ^ 2 ∂μ) = 0 := by
    simpa only [← pow_two, integral_sub hr hi] using hreal
  have hcross : (∫ z : ℂ, z.re * z.im ∂μ) = 0 := by
    have heq : (fun z : ℂ => z.re * z.im + z.im * z.re) =
        (fun z : ℂ => (2 : ℝ) * (z.re * z.im)) := by funext z; ring
    rw [heq, integral_const_mul] at himag
    linarith only [himag]
  have hsum : (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) =
      (∫ z : ℂ, z.re ^ 2 ∂μ) + (∫ z : ℂ, z.im ^ 2 ∂μ) := by
    simp_rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
    exact integral_add hr hi
  exact ⟨by linarith, by linarith, hcross⟩

/-- Every real linear functional is expressed by the ordinary real coordinates. -/
theorem real_dual_complex_coordinates (ℓ : ℂ →L[ℝ] ℝ) (z : ℂ) :
    ℓ z = z.re * ℓ 1 + z.im * ℓ Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The actual covariance of a proper scalar Gaussian has half the complex trace
in each real direction, including the zero-variance case. -/
theorem proper_scalar_variance
    (μ : Measure ℂ) [IsGaussian μ]
    (hcenter : (∫ z : ℂ, z ∂μ) = 0)
    (hpseudo : (∫ z : ℂ, z * z ∂μ) = 0)
    (ℓ : ℂ →L[ℝ] ℝ) :
    variance ℓ μ = ((∫ z : ℂ, ‖z‖ ^ 2 ∂μ) / 2) *
      ((ℓ 1) ^ 2 + (ℓ Complex.I) ^ 2) := by
  have hm : MemLp (fun z : ℂ => z) 2 μ := IsGaussian.memLp_two_id
  have hr : Integrable (fun z : ℂ => z.re ^ 2) μ := hm.re.integrable_sq
  have hi : Integrable (fun z : ℂ => z.im ^ 2) μ := hm.im.integrable_sq
  have hri : Integrable (fun z : ℂ => z.re * z.im) μ := hm.re.integrable_mul hm.im
  obtain ⟨hrv, hiv, hriv⟩ := proper_scalar_second_moments μ hpseudo
  have hmean : (∫ z, ℓ z ∂μ) = 0 := by
    have he := ℓ.integral_comp_id_comm' (μ := μ) IsGaussian.integrable_id
    simpa only [id_eq, hcenter, map_zero] using he
  rw [variance_of_integral_eq_zero (by fun_prop) hmean]
  have heq : (fun z : ℂ => (ℓ z) ^ 2) = fun z : ℂ =>
      (ℓ 1) ^ 2 * z.re ^ 2 + (ℓ Complex.I) ^ 2 * z.im ^ 2 +
        (2 * ℓ 1 * ℓ Complex.I) * (z.re * z.im) := by
    funext z
    rw [real_dual_complex_coordinates ℓ z]
    ring
  have hsplit := integral_add ((hr.const_mul ((ℓ 1)^2)).add
    (hi.const_mul ((ℓ Complex.I)^2))) (hri.const_mul (2 * ℓ 1 * ℓ Complex.I))
  have hsplit₂ := integral_add (hr.const_mul ((ℓ 1)^2)) (hi.const_mul ((ℓ Complex.I)^2))
  simp only [Pi.add_apply] at hsplit hsplit₂
  rw [heq, hsplit, hsplit₂, integral_const_mul, integral_const_mul,
    integral_const_mul, hrv, hiv, hriv]
  ring

/-- Inverse precision represents the full complex variance, including zero. -/
theorem componentVariance_inv (v : ℝ) (hv : 0 ≤ v) :
    (NlsGge.Measure.componentVariance v⁻¹ : ℝ) = v / 2 := by
  unfold NlsGge.Measure.componentVariance
  rw [Real.coe_toNNReal _ (by positivity)]
  by_cases h0 : v = 0
  · simp [h0]
  · field_simp

/-- A given scalar Gaussian with zero mean and zero pseudo-covariance is the
actual proper-complex law with its actual variance; no independence is assumed. -/
theorem proper_scalar_gaussian_eq_complexGaussian
    (μ : Measure ℂ) [IsGaussian μ]
    (hcenter : (∫ z : ℂ, z ∂μ) = 0)
    (hpseudo : (∫ z : ℂ, z * z ∂μ) = 0) :
    μ = NlsGge.Measure.complexGaussian (∫ z : ℂ, ‖z‖ ^ 2 ∂μ)⁻¹ := by
  let v : ℝ := ∫ z : ℂ, ‖z‖ ^ 2 ∂μ
  have hv : 0 ≤ v := integral_nonneg fun z => sq_nonneg ‖z‖
  have : IsGaussian (NlsGge.Measure.complexGaussian v⁻¹) :=
    NlsGge.Measure.isGaussian_complexGaussian _
  apply Measure.ext_of_charFunDual
  ext ℓ
  have hmean : (∫ z, ℓ z ∂μ) = 0 := by
    have he := ℓ.integral_comp_id_comm' (μ := μ) IsGaussian.integrable_id
    simpa only [id_eq, hcenter, map_zero] using he
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq,
    integral_complex_ofReal, integral_complex_ofReal, hmean,
    NlsGge.Measure.integral_complexGaussian_realLinear,
    proper_scalar_variance μ hcenter hpseudo ℓ,
    NlsGge.Measure.variance_complexGaussian_realLinear, componentVariance_inv _ hv]

/-- The Laplace identity for an arbitrary scalar proper Gaussian, including
correlation between its original two real coordinate presentations. -/
theorem integral_proper_scalar_gaussian_laplace
    (μ : Measure ℂ) [IsGaussian μ]
    (hcenter : (∫ z : ℂ, z ∂μ) = 0)
    (hpseudo : (∫ z : ℂ, z * z ∂μ) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ z : ℂ, Real.exp (-t * ‖z‖ ^ 2) ∂μ) =
      (1 + t * ∫ z : ℂ, ‖z‖ ^ 2 ∂μ)⁻¹ := by
  have hv : 0 ≤ ∫ z : ℂ, ‖z‖ ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg ‖z‖
  conv_lhs => rw [proper_scalar_gaussian_eq_complexGaussian μ hcenter hpseudo]
  exact integral_complexGaussian_laplace_variance _ t hv ht

/-- Directional complex variances determine a centered proper Gaussian on a
complex Banach space. Correlations are retained in those directional variances. -/
theorem proper_complex_gaussian_ext
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ ν : Measure H) [IsGaussian μ] [IsGaussian ν]
    (hcenterμ : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hcenterν : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂ν) = 0)
    (hproperμ : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x * ℓ x ∂μ) = 0)
    (hproperν : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x * ℓ x ∂ν) = 0)
    (hcov : ∀ ℓ : H →L[ℂ] ℂ,
      (∫ x, ‖ℓ x‖ ^ 2 ∂μ) = ∫ x, ‖ℓ x‖ ^ 2 ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  ext L
  let ℓ : H →L[ℂ] ℂ := StrongDual.extendRCLike L
  have hℓ : Measurable ℓ := ℓ.continuous.measurable
  have : IsGaussian (μ.map ℓ) := isGaussian_map (μ := μ) (ℓ.restrictScalars ℝ)
  have : IsGaussian (ν.map ℓ) := isGaussian_map (μ := ν) (ℓ.restrictScalars ℝ)
  have hmeanμ : (∫ z : ℂ, z ∂μ.map ℓ) = 0 := by
    rw [integral_map hℓ.aemeasurable (by fun_prop)]
    exact hcenterμ ℓ
  have hmeanν : (∫ z : ℂ, z ∂ν.map ℓ) = 0 := by
    rw [integral_map hℓ.aemeasurable (by fun_prop)]
    exact hcenterν ℓ
  have hpμ : (∫ z : ℂ, z * z ∂μ.map ℓ) = 0 := by
    rw [integral_map hℓ.aemeasurable (by fun_prop)]
    exact hproperμ ℓ
  have hpν : (∫ z : ℂ, z * z ∂ν.map ℓ) = 0 := by
    rw [integral_map hℓ.aemeasurable (by fun_prop)]
    exact hproperν ℓ
  have hmaps : μ.map ℓ = ν.map ℓ := by
    rw [proper_scalar_gaussian_eq_complexGaussian (μ.map ℓ) hmeanμ hpμ,
      proper_scalar_gaussian_eq_complexGaussian (ν.map ℓ) hmeanν hpν,
      integral_map hℓ.aemeasurable (by fun_prop),
      integral_map hℓ.aemeasurable (by fun_prop), hcov ℓ]
  have hcomp : Complex.re ∘ ℓ = L := by
    funext x
    exact StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L x
  have hrealmaps : μ.map L = ν.map L := by
    rw [← hcomp, ← Measure.map_map Complex.continuous_re.measurable hℓ,
      ← Measure.map_map Complex.continuous_re.measurable hℓ, hmaps]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hrealmaps]

end NlsGge.InfiniteVolume.PositiveEnergy
