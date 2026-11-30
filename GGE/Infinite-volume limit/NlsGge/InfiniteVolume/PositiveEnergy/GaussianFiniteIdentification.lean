import NlsGge.InfiniteVolume.PositiveEnergy.GaussianProperLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
/-! Generic MO-17 identification helpers. A jointly real-Gaussian complex vector
with diagonal complex covariance and vanishing pseudo-covariance is proved to
have independent proper-complex coordinates, including zero variance. These
lemmas do not assume independence and do not identify an arbitrary correlated
covariance with its spectral basis until that covariance comparison is supplied. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Vanishing covariance AND pseudo-covariance imply every real component
cross moment vanishes; neither condition alone is substituted for the pair. -/
theorem complex_cross_second_moments_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℂ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcov : (∫ x, X x * star (Y x) ∂μ) = 0)
    (hpseudo : (∫ x, X x * Y x ∂μ) = 0) :
    (∫ x, (X x).re * (Y x).re ∂μ) = 0 ∧
    (∫ x, (X x).re * (Y x).im ∂μ) = 0 ∧
    (∫ x, (X x).im * (Y x).re ∂μ) = 0 ∧
    (∫ x, (X x).im * (Y x).im ∂μ) = 0 := by
  have hrr : Integrable (fun x => (X x).re * (Y x).re) μ := hX.re.integrable_mul hY.re
  have hri : Integrable (fun x => (X x).re * (Y x).im) μ := hX.re.integrable_mul hY.im
  have hir : Integrable (fun x => (X x).im * (Y x).re) μ := hX.im.integrable_mul hY.re
  have hii : Integrable (fun x => (X x).im * (Y x).im) μ := hX.im.integrable_mul hY.im
  have hxy : Integrable (fun x => X x * Y x) μ := hX.integrable_mul hY
  have hxyc : Integrable (fun x => X x * star (Y x)) μ := hX.integrable_mul hY.star
  have hrp : (∫ x, (X x).re * (Y x).re - (X x).im * (Y x).im ∂μ) = 0 := by
    have h := congrArg RCLike.re hpseudo
    rw [← integral_re hxy] at h
    exact h
  have hip : (∫ x, (X x).re * (Y x).im + (X x).im * (Y x).re ∂μ) = 0 := by
    have h := congrArg RCLike.im hpseudo
    rw [← integral_im hxy] at h
    exact h
  have hrc : (∫ x, (X x).re * (Y x).re + (X x).im * (Y x).im ∂μ) = 0 := by
    have h := congrArg RCLike.re hcov
    rw [← integral_re hxyc] at h
    change (∫ x, (X x * star (Y x)).re ∂μ) = 0 at h
    simpa only [Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add] using h
  have hic : (∫ x, -(X x).re * (Y x).im + (X x).im * (Y x).re ∂μ) = 0 := by
    have h := congrArg RCLike.im hcov
    rw [← integral_im hxyc] at h
    change (∫ x, (X x * star (Y x)).im ∂μ) = 0 at h
    simpa only [Complex.star_def, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, mul_neg, neg_mul] using h
  rw [integral_sub hrr hii] at hrp
  rw [integral_add hri hir] at hip
  rw [integral_add hrr hii] at hrc
  have hneg : Integrable (fun x => -(X x).re * (Y x).im) μ := by
    exact hri.neg.congr (Filter.Eventually.of_forall fun x => (neg_mul (X x).re (Y x).im).symm)
  rw [integral_add hneg hir] at hic
  simp only [neg_mul, integral_neg] at hic
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The same vanishing pair controls arbitrary real linear functionals. -/
theorem real_duals_complex_cross_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℂ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcov : (∫ x, X x * star (Y x) ∂μ) = 0)
    (hpseudo : (∫ x, X x * Y x ∂μ) = 0)
    (L M : ℂ →L[ℝ] ℝ) : (∫ x, L (X x) * M (Y x) ∂μ) = 0 := by
  obtain ⟨hrr, hri, hir, hii⟩ := complex_cross_second_moments_zero μ X Y hX hY hcov hpseudo
  have irr : Integrable (fun x => (X x).re * (Y x).re) μ := hX.re.integrable_mul hY.re
  have iri : Integrable (fun x => (X x).re * (Y x).im) μ := hX.re.integrable_mul hY.im
  have iir : Integrable (fun x => (X x).im * (Y x).re) μ := hX.im.integrable_mul hY.re
  have iii : Integrable (fun x => (X x).im * (Y x).im) μ := hX.im.integrable_mul hY.im
  have he : (fun x => L (X x) * M (Y x)) = fun x =>
      (L 1 * M 1) * ((X x).re * (Y x).re) +
      (L 1 * M Complex.I) * ((X x).re * (Y x).im) +
      (L Complex.I * M 1) * ((X x).im * (Y x).re) +
      (L Complex.I * M Complex.I) * ((X x).im * (Y x).im) := by
    funext x
    rw [real_dual_complex_coordinates L, real_dual_complex_coordinates M]
    ring
  have h₁ := integral_add (irr.const_mul (L 1 * M 1)) (iri.const_mul (L 1 * M Complex.I))
  have h₂ := integral_add ((irr.const_mul (L 1 * M 1)).add
    (iri.const_mul (L 1 * M Complex.I))) (iir.const_mul (L Complex.I * M 1))
  have h₃ := integral_add (((irr.const_mul (L 1 * M 1)).add
    (iri.const_mul (L 1 * M Complex.I))).add
    (iir.const_mul (L Complex.I * M 1))) (iii.const_mul (L Complex.I * M Complex.I))
  simp only [Pi.add_apply] at h₁ h₂ h₃
  rw [he, h₃, h₂, h₁, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hrr, hri, hir, hii]
  ring

/-- A jointly Gaussian complex vector with zero cross covariance and vanishing
pseudo-covariance has independent coordinates. This proves the diagonal-basis
identification instead of adding independence as a premise. -/
theorem proper_gaussian_coordinates_independent {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℂ)) [IsGaussian μ]
    (hcenter : ∀ i, (∫ z, z i ∂μ) = 0)
    (hproper : ∀ i j, (∫ z, z i * z j ∂μ) = 0)
    (hcov : ∀ i j, i ≠ j → (∫ z, z i * star (z j) ∂μ) = 0) :
    iIndepFun (fun i => fun z : ι → ℂ => z i) μ := by
  have hjoint : HasGaussianLaw (fun z : ι → ℂ => fun i => z i) μ := IsGaussian.hasGaussianLaw_id
  apply hjoint.iIndepFun_of_covariance_strongDual
  intro i j hij L M
  have hmL : (∫ z, L (z i) ∂μ) = 0 := by
    rw [L.integral_comp_comm (hjoint.eval i).integrable, hcenter i, map_zero]
  have hmM : (∫ z, M (z j) ∂μ) = 0 := by
    rw [M.integral_comp_comm (hjoint.eval j).integrable, hcenter j, map_zero]
  rw [covariance_eq_sub ((hjoint.eval i).map L).memLp_two ((hjoint.eval j).map M).memLp_two]
  simp only [Function.comp_def] at *
  rw [hmL, hmM, zero_mul, sub_zero]
  exact real_duals_complex_cross_integral_zero μ (fun z => z i) (fun z => z j)
    (hjoint.eval i).memLp_two (hjoint.eval j).memLp_two (hcov i j hij) (hproper i j) L M

/-- The actual diagonal-basis law, including all zero eigenvalues. -/
theorem proper_gaussian_diagonal_law {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℂ)) [IsGaussian μ]
    (hcenter : ∀ i, (∫ z, z i ∂μ) = 0)
    (hproper : ∀ i j, (∫ z, z i * z j ∂μ) = 0)
    (hcov : ∀ i j, i ≠ j → (∫ z, z i * star (z j) ∂μ) = 0) :
    μ = NlsGge.Measure.finiteComplexGaussian
      (fun i => (∫ z, ‖z i‖ ^ 2 ∂μ)⁻¹) := by
  have hjoint : HasGaussianLaw (fun z : ι → ℂ => fun i => z i) μ := IsGaussian.hasGaussianLaw_id
  have hmarg (i : ι) : μ.map (fun z => z i) =
      NlsGge.Measure.complexGaussian (∫ z, ‖z i‖ ^ 2 ∂μ)⁻¹ := by
    have : IsGaussian (μ.map (fun z => z i)) := (hjoint.eval i).isGaussian_map
    have hc : (∫ z : ℂ, z ∂μ.map (fun z => z i)) = 0 := by
      rw [integral_map (hjoint.eval i).aemeasurable (by fun_prop)]
      exact hcenter i
    have hp : (∫ z : ℂ, z * z ∂μ.map (fun z => z i)) = 0 := by
      rw [integral_map (hjoint.eval i).aemeasurable (by fun_prop)]
      exact hproper i i
    rw [proper_scalar_gaussian_eq_complexGaussian _ hc hp,
      integral_map (hjoint.eval i).aemeasurable (by fun_prop)]
  have hind := proper_gaussian_coordinates_independent μ hcenter hproper hcov
  have hmap := iIndepFun.map_fun_eq_pi_map (fun i => (hjoint.eval i).aemeasurable) hind
  change μ = Measure.pi (fun i => NlsGge.Measure.complexGaussian (∫ z, ‖z i‖ ^ 2 ∂μ)⁻¹)
  change μ.map id = _ at hmap
  simpa only [Measure.map_id, hmarg] using hmap

/-- The Laplace product identity now applies to a given Gaussian vector whose
actual covariance has been diagonalized, rather than an assumed product law. -/
theorem integral_proper_gaussian_diagonal_laplace {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℂ)) [IsGaussian μ]
    (hcenter : ∀ i, (∫ z, z i ∂μ) = 0)
    (hproper : ∀ i j, (∫ z, z i * z j ∂μ) = 0)
    (hcov : ∀ i j, i ≠ j → (∫ z, z i * star (z j) ∂μ) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ z, Real.exp (-t * ∑ i, ‖z i‖ ^ 2) ∂μ) =
      (∏ i, (1 + t * ∫ z, ‖z i‖ ^ 2 ∂μ))⁻¹ := by
  have hv (i : ι) : 0 ≤ ∫ z : ι → ℂ, ‖z i‖ ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
  conv_lhs => rw [proper_gaussian_diagonal_law μ hcenter hproper hcov]
  exact integral_finiteComplexGaussian_laplace_variance _ hv t ht

end NlsGge.InfiniteVolume.PositiveEnergy
