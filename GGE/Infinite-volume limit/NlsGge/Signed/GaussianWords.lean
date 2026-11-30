import NlsGge.Signed.GaussianWordsPairing
import NlsGge.Signed.GaussianWordsWick
import NlsGge.Signed.GaussianWordsLabelledWick
import NlsGge.Signed.GaussianWordsPolynomial
import NlsGge.Signed.GaussianWordsStationarity
import NlsGge.Signed.GaussianWordsIntegrated
import NlsGge.Signed.GaussianWordsMomentTransport
import NlsGge.Signed.GaussianWordsEndpointSelection

import NlsGge.Signed.GaussianWordsContributions

/-!
# FP-17: absolute proper-complex Gaussian word estimate

Both the physical charge-sector coefficient and the sum of absolute individual
Jacobi-word / labelled proper-complex Wick contributions obey the source bound.
The final theorem realizes its uniform covariance input using FP-16 and exposes
the SAME positive constant and its full covariance properties in the conclusion.

Exact statements approved independently in FP-17 review.md, revision 2
(statement SHA256 d83452b7), 2026-11-16. No draft or assumed theorem is imported.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic

/-- FP-17 for any fixed uniform positive FP-16 covariance constant. -/
theorem gaussian_word_bound_of_covariance
    (p b B_S η C₀ : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B_S)
    (hη : 0 < η) (hC₀ : 0 < C₀)
    (hFP16 :
      ∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ (L : ℝ), 1 ≤ L → ∀ N : ℕ,
          -- all moments of b_L are finite
          (∀ d : ℕ, covarianceMoment (evenSeries sc) L d ≠ ∞) ∧
          -- b_L ∗ b_L ≤ C₀ b_L
          (halfLineCovarianceMeasure (evenSeries sc) L ∗ halfLineCovarianceMeasure (evenSeries sc) L ≤
              ENNReal.ofReal C₀ • halfLineCovarianceMeasure (evenSeries sc) L) ∧
          ∀ r : ℕ, 1 ≤ r →
            -- b_{L,N}^{*r} ≤ C₀^{r-1} b_L   (b^{*r} := image of the product measure under the sum)
            ((Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)).map
                (fun x : Fin r → ℝ => ∑ i, x i) ≤
              ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries sc) L) ∧
            -- ∫ (x₁+…+x_r)^d ∏ db_{L,N}(x_ℓ) ≤ C₀^{r-1} M_{d,L}, a finite real integral
            (∀ d : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L d < ⊤,
              Integrable (fun x : Fin r → ℝ => (∑ i, x i) ^ d)
                  (Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)) ∧
                ∫ x, (∑ i, x i) ^ d ∂(Measure.pi (fun _ : Fin r =>
                    absoluteCovarianceMeasure (evenSeries sc) L N)) ≤
                  C₀ ^ (r - 1) * covarianceMomentRealOf hfin)) :
    ∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
      ∀ (L : ℝ), 1 ≤ L → ∀ (N n k : ℕ), 1 ≤ k → k ≤ n →
        ∃ hfin : covarianceMoment (evenSeries sc) L (2 * n - 2 * k) < ⊤,
          |wordSectorCoefficient (evenSeries sc) L N n k| ≤
              (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                covarianceMomentRealOf hfin ∧
          GaussianWordDraft.absoluteContributions (evenSeries sc) L N n k ≤
              (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                covarianceMomentRealOf hfin := by
  intro sc hsc hlower L hL N n k hk hkn
  obtain ⟨hfin, habs⟩ := GaussianWordDraft.candidate_absoluteContributions_bound
    p b B_S η C₀ hp hb hB hη hC₀ hFP16 sc hsc hlower L hL N n k hk hkn
  refine ⟨hfin, ?_, habs⟩
  exact (GaussianWordDraft.abs_wordSectorCoefficient_le (evenSeries sc) L (by linarith) N
    (fun j _ => sourceSymbol_pos hp hb hη hlower (physicalFrequency L j)) n k).trans habs

/-- FP-17 with its concrete uniform covariance input realized by FP-16, retaining
that input and both word estimates for the SAME positive constant. -/
theorem gaussian_word_bound
    (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ (L : ℝ), 1 ≤ L → ∀ N : ℕ,
          -- all moments of b_L are finite
          (∀ d : ℕ, covarianceMoment (evenSeries sc) L d ≠ ∞) ∧
          -- b_L ∗ b_L ≤ C₀ b_L
          (halfLineCovarianceMeasure (evenSeries sc) L ∗ halfLineCovarianceMeasure (evenSeries sc) L ≤
              ENNReal.ofReal C₀ • halfLineCovarianceMeasure (evenSeries sc) L) ∧
          ∀ r : ℕ, 1 ≤ r →
            -- b_{L,N}^{*r} ≤ C₀^{r-1} b_L   (b^{*r} := image of the product measure under the sum)
            ((Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)).map
                (fun x : Fin r → ℝ => ∑ i, x i) ≤
              ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries sc) L) ∧
            -- ∫ (x₁+…+x_r)^d ∏ db_{L,N}(x_ℓ) ≤ C₀^{r-1} M_{d,L}, a finite real integral
            (∀ d : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L d < ⊤,
              Integrable (fun x : Fin r → ℝ => (∑ i, x i) ^ d)
                  (Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)) ∧
                ∫ x, (∑ i, x i) ^ d ∂(Measure.pi (fun _ : Fin r =>
                    absoluteCovarianceMeasure (evenSeries sc) L N)) ≤
                  C₀ ^ (r - 1) * covarianceMomentRealOf hfin)) ∧
    ∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
      ∀ (L : ℝ), 1 ≤ L → ∀ (N n k : ℕ), 1 ≤ k → k ≤ n →
        ∃ hfin : covarianceMoment (evenSeries sc) L (2 * n - 2 * k) < ⊤,
          |wordSectorCoefficient (evenSeries sc) L N n k| ≤
              (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                covarianceMomentRealOf hfin ∧
          GaussianWordDraft.absoluteContributions (evenSeries sc) L N n k ≤
              (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                covarianceMomentRealOf hfin := by
  obtain ⟨C₀, hC₀, hFP16⟩ := covariance_convolution_bound p b B_S η hp hb hB hη
  exact ⟨C₀, hC₀, hFP16,
    gaussian_word_bound_of_covariance p b B_S η C₀ hp hb hB hη hC₀ hFP16⟩

end NlsGge.Signed.Periodic
