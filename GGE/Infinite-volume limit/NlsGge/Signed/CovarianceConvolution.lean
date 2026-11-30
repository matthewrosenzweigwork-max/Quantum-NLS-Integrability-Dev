import NlsGge.Probability.FourierCameronMartin
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.Signed.CovarianceConvolutionFinal

/-!
# FP-16: covariance convolution bound (production file)


round 16. Proof assembled from the helper modules `CovarianceConvolution{Aux,Min,Decay,Lattice,
Weights,Atoms,Coeff,Power,Bridge,Final}` and the admitted DEF-GAUSSIAN-WORD-SECTORS files.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

open MeasureTheory NlsGge.Signed
open scoped ENNReal
open NlsGge.Signed.CovarianceAux
namespace NlsGge.Signed.Periodic

/-- thm:FP-16.  `r`-fold convolution power of `b_{L,N}` is read as the image of the product measure
`Measure.pi (fun _ : Fin r => b_{L,N})` under `x ↦ ∑ᵢ xᵢ`.  The conclusions are the source's
measure inequalities, the finiteness of all moments `M_{d,L}`, and the real product-measure
integral bound with integrability. -/
theorem covariance_convolution_bound
    (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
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
                  C₀ ^ (r - 1) * covarianceMomentRealOf hfin) := by
  obtain ⟨c, C, hc, hC, hF⟩ := factorialSymbol_bounds hp hb
  have hMnn : 0 ≤ stretchM p b := stretchM_nonneg hb
  have hA : 0 < 2 * (η * c)⁻¹ := mul_pos two_pos (inv_pos.2 (mul_pos hη hc))
  have ha : 0 < (B_S * C)⁻¹ := inv_pos.2 (mul_pos hB hC)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 2 * (2 * (η * c)⁻¹) ^ 2 * stretchM p b / (B_S * C)⁻¹ + 1 :=
    ⟨_, rfl⟩
  have hCpos : 0 < C₀ := by
    rw [hC₀]
    have : 0 ≤ 2 * (2 * (η * c)⁻¹) ^ 2 * stretchM p b / (B_S * C)⁻¹ :=
      div_nonneg (mul_nonneg (by positivity) hMnn) ha.le
    linarith
  refine ⟨C₀, hCpos, fun sc hsc hlow L hL1 N => ?_⟩
  have hL : 0 < L := by linarith
  have hpos : ∀ r : ℝ, 0 < evenSeries sc r := fun r => sourceSymbol_pos hp hb hη hlow r
  have hEven : ∀ x : ℝ, evenSeries sc (-x) = evenSeries sc x := by
    intro x
    unfold evenSeries
    congr 1
    funext j
    rw [Even.neg_pow (even_two_mul j)]
  have hμ := absoluteCovarianceMeasure_le_halfLine (S := evenSeries sc) L N hL hpos hEven
  have := halfLineCovarianceMeasure_finite hp hb hη hL hlow
  have hLC : halfLineCovarianceMeasure (evenSeries sc) L ∗
      halfLineCovarianceMeasure (evenSeries sc) L ≤
      ENNReal.ofReal C₀ • halfLineCovarianceMeasure (evenSeries sc) L := by
    rw [hC₀, halfLineCovarianceMeasure_eq_lattice]
    exact lattice_conv_le hp hb hL1 ha hA
      (ω := fun k => latticeWeight (evenSeries sc) L k)
      (fun k => (latticeWeight_bounds hp hb hB hη hc hC hF hsc hlow hL k).1)
      (fun k => (latticeWeight_bounds hp hb hB hη hc hC hF hsc hlow hL k).2)
  have hβ0 : ∀ᵐ x ∂(halfLineCovarianceMeasure (evenSeries sc) L), 0 ≤ x :=
    (halfLine_compl_Ici_null hL).mono fun x hx => Set.mem_Ici.1 hx
  refine ⟨fun d => (covarianceMoment_lt_top hp hb hη hL hlow d).ne, hLC, fun r hr => ?_⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨?_, fun d => ?_⟩
  · rw [ENNReal.ofReal_pow hCpos.le]
    exact pi_map_sum_bound hμ hLC r'
  · have hm : ∫⁻ x, ENNReal.ofReal (x ^ d) ∂(halfLineCovarianceMeasure (evenSeries sc) L) < ⊤ := by
      rw [← covarianceMoment_eq_lintegral hL]
      exact covarianceMoment_lt_top hp hb hη hL hlow d
    obtain ⟨hI, hint⟩ := pi_integral_pow_le hμ hLC ENNReal.ofReal_lt_top hβ0 r' d hm
    refine ⟨covarianceMoment_lt_top hp hb hη hL hlow d, hI, hint.trans (le_of_eq ?_)⟩
    simp only [covarianceMomentRealOf]
    rw [covarianceMoment_eq_lintegral hL, ← ENNReal.ofReal_pow hCpos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hCpos.le _)]

end NlsGge.Signed.Periodic
