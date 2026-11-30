import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonicPeriodization
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftConditioning

/-! Concrete precision-test representers and their orthogonality to observed
point evaluations. The complex scalar permits both real components of the test. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume.Analysis NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Signed

/-- The covariance vector of a precision test has the original test's Fourier
coefficients, with the full precision symbol cancelled at every integer mode. -/
theorem precision_covariance_coeff {p b σ : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [Fact (∀ r, 0 < evenSeries sc r)]
    (hσ : 0 ≤ σ) (hgap : 2 * σ < p)
    (L s : ℝ) (hL : 0 < L) (hs : (1 : ℝ) / 2 < s)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))
    (Γ : Measure (GaussianHilbert (evenSeries sc) L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L s) = fourierCoordinateLaw (evenSeries sc) L)
    (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : GaussianHilbert (evenSeries sc) L s →L[ℝ] ℝ, (∫ z, ℓ z ∂Γ) = 0)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (c : ℂ) (n : ℤ) :
    cmPhysicalCoefficients (evenSeries sc) L s
      (@gaussianCovarianceVector (GaussianHilbert (evenSeries sc) L s) _ _ _ _ _ _ Γ hG
        (Lift.testPairingRe (evenSeries sc) L s hL hsum
          (fun x => c * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x : ℝ) : ℂ)))) n =
      c * cellFourierCoeff L (fun x => (χ x : ℂ)) n := by
  rw [Lift.covVec_testPairingRe_coeff (evenSeries sc) L s Γ hΓ hL hs hsum hG hcenter]
  have hmul (g : ℝ → ℂ) : cellFourierCoeff L (fun x => c * g x) n =
      c * cellFourierCoeff L g n := by
    unfold cellFourierCoeff
    simp_rw [mul_assoc c]
    rw [integral_const_mul]
    ring
  rw [hmul, cellFourierCoeff_precision_series hp hσ hgap hb hsc hχ hc]
  have hne : (evenSeries sc (freq L n) : ℂ) ≠ 0 := by
    exact_mod_cast (IsConvexReference.evenSeries_pos hp hsc (freq L n)).ne'
  change c * ((evenSeries sc (freq L n) : ℂ) * _) / (evenSeries sc (freq L n) : ℂ) = _
  field_simp

/-- The concrete precision-test representer evaluates to zero at every observed
point. Periodic observations, rather than a containing-cell restriction on χ,
justify the cancellation. -/
theorem precision_covariance_eval_zero {p b σ : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [Fact (∀ r, 0 < evenSeries sc r)]
    (hσ : 0 ≤ σ) (hgap : 2 * σ < p)
    (L s : ℝ) (hL : 0 < L) (hs : (1 : ℝ) / 2 < s)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))
    (Γ : Measure (GaussianHilbert (evenSeries sc) L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L s) = fourierCoordinateLaw (evenSeries sc) L)
    (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : GaussianHilbert (evenSeries sc) L s →L[ℝ] ℝ, (∫ z, ℓ z ∂Γ) = 0)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (c : ℂ)
    {I O : Set ℝ} (hχI : tsupport χ ⊆ I) (hIO : Disjoint I O)
    (hO : ∀ x : ℝ, x + L ∈ O ↔ x ∈ O) {x : ℝ} (hx : x ∈ O) :
    Lift.pointEvalC (evenSeries sc) L s hL hsum x
      (@gaussianCovarianceVector (GaussianHilbert (evenSeries sc) L s) _ _ _ _ _ _ Γ hG
        (Lift.testPairingRe (evenSeries sc) L s hL hsum
          (fun y => c * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ y : ℝ) : ℂ)))) = 0 := by
  rw [← (Lift.pointEvalC_hasSum (evenSeries sc) L s hL hsum x _).tsum_eq]
  simp_rw [precision_covariance_coeff hp hb hsc hσ hgap L s hL hs hsum Γ hΓ hG hcenter hχ hc c]
  have he : (fun n : ℤ => Lift.evalCoeff L x n *
      (c * cellFourierCoeff L (fun y => (χ y : ℂ)) n)) =
      fun n : ℤ => c * (Lift.evalCoeff L x n * cellFourierCoeff L (fun y => (χ y : ℂ)) n) := by
    funext n; ring
  rw [he, tsum_mul_left, ← harmonic_periodization hχ.1 hc hL,
    periodization_eq_zero_on_observed hO hIO hχI hx, mul_zero]

end NlsGge.Thermodynamic.GaussianLocalization
