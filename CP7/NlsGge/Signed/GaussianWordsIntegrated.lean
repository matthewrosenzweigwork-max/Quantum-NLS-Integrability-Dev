import NlsGge.Signed.GaussianWordsAtomicIntegrals

/-!
# Integrated absolute raw-word estimate

Integrability precedes finite-sum interchange and the triangle inequality.
The derivative-placement theorem retains the positive-grade divisors. This
helper gives the exact finite paired-frequency moment bound, before FP-16 or
any identification with a Gaussian charge sector.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace NlsGge.Signed.Periodic
open NlsGge.Hierarchy.Positive
open DerivativePlacement

/-- Integrate the absolute-placement estimate, taking absolute values before
the finite sum. All real integrals have explicit integrability proofs. -/
theorem sum_abs_word_integrals_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (grade : ℕ → ℕ) (hstart : grade 0 = 0) (hend : grade (2 * k) = 0)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (xi : X → ℕ → ℝ) (R : X → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hq : ∀ x (r : Fin (2 * k + 1)), |suffixFrequency (xi x) r.val| ≤ R x)
    (hi : ∀ v ∈ words n k, Integrable (fun x => multiplier grade (xi x) v) μ)
    (hRi : Integrable (fun x => R x ^ (2 * n - 2 * k)) μ) :
    (∑ v ∈ words n k, |∫ x, multiplier grade (xi x) v ∂μ|) ≤
      (8 : ℝ) ^ k * (n.choose k : ℝ) * ∫ x, R x ^ (2 * n - 2 * k) ∂μ := by
  have hsum := integrable_finsetSum (words n k) (fun v hv => (hi v hv).abs)
  have hpoint (x : X) :
      (∑ v ∈ words n k, |multiplier grade (xi x) v|) ≤
        (8 : ℝ) ^ k * (n.choose k : ℝ) * R x ^ (2 * n - 2 * k) := by
    have hb := (derivative_placement_identity n k hk hkn grade hstart hend hstep
      (xi x)).2.2.2 (R x) (hR x) (hq x)
    exact hb.1.trans hb.2
  calc
    _ ≤ ∑ v ∈ words n k, ∫ x, |multiplier grade (xi x) v| ∂μ := by
      refine Finset.sum_le_sum fun v _ => ?_
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => multiplier grade (xi x) v)
    _ = ∫ x, ∑ v ∈ words n k, |multiplier grade (xi x) v| ∂μ :=
      (integral_finsetSum _ (fun v hv => (hi v hv).abs)).symm
    _ ≤ ∫ x, ((8 : ℝ) ^ k * (n.choose k : ℝ)) * R x ^ (2 * n - 2 * k) ∂μ :=
      integral_mono hsum (hRi.const_mul _) hpoint
    _ = _ := integral_const_mul _ _

/-- The finite atomic covariance version. Its moment and every raw-word
integrand are proved integrable here, without invoking an infinite moment. -/
theorem sum_abs_word_integrals_finite_atomic_le {ι α : Type*} [Fintype ι]
    (U : Finset α) (a : α → ℝ) (w : ι → α → ℝ≥0∞) (hw : ∀ i j, w i j ≠ ⊤)
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (grade : ℕ → ℕ) (hstart : grade 0 = 0) (hend : grade (2 * k) = 0)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (xi : (ι → ℝ) → ℕ → ℝ) (hxi : ∀ t, Continuous (fun x => xi x t))
    (hq : ∀ (x : ι → ℝ) (r : Fin (2 * k + 1)),
      |suffixFrequency (xi x) r.val| ≤ ∑ i, |x i|) :
    (∑ v ∈ words n k, |∫ x, multiplier grade (xi x) v
      ∂(Measure.pi (fun i => ∑ j ∈ U, w i j • Measure.dirac (a j)))|) ≤
      (8 : ℝ) ^ k * (n.choose k : ℝ) *
        ∫ x : ι → ℝ, (∑ i, |x i|) ^ (2 * n - 2 * k)
          ∂(Measure.pi (fun i => ∑ j ∈ U, w i j • Measure.dirac (a j))) := by
  exact sum_abs_word_integrals_le _ n k hk hkn grade hstart hend hstep xi
    (fun x => ∑ i, |x i|) (fun x => Finset.sum_nonneg (fun i _ => abs_nonneg (x i))) hq
    (fun v _ => integrable_word_multiplier_finite_atomic U a w hw grade xi hxi v)
    (integrable_continuous_finite_atomic_pi U a w hw (by fun_prop))

end NlsGge.Signed.Periodic
