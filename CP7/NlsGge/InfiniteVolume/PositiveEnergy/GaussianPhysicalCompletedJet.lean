import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalDerivativeMoments

open MeasureTheory ProbabilityTheory Filter
open NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The actual finite completed derivative jet, with its Gaussian Hilbert law. -/
theorem physicalGaussian_completed_jet_gaussian_proof
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (x : ℝ) (J : ℕ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let X : SmoothPeriodic L → EuclideanSpace ℂ (Fin (J + 1)) := fun u =>
      WithLp.toLp 2 (fun j : Fin (J + 1) =>
        (Real.sqrt (factorialWeight p b j) : ℂ) * iteratedDeriv j u.val.toFun x)
    Measurable X ∧ StronglyMeasurable X ∧ HasGaussianLaw X γ ∧
    (∀ ℓ : EuclideanSpace ℂ (Fin (J + 1)) →L[ℂ] ℂ, (∫ u, ℓ (X u) ∂γ) = 0) ∧
    (∀ ℓ k : EuclideanSpace ℂ (Fin (J + 1)) →L[ℂ] ℂ,
      (∫ u, ℓ (X u) * k (X u) ∂γ) = 0) ∧
    (∀ u : SmoothPeriodic L, ‖X u‖ ^ 2 =
      ∑ j ∈ Finset.range (J + 1), factorialWeight p b j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) ∧
    Summable (fun n : ℤ =>
      (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n)) ∧
    Integrable (fun u => ‖X u‖ ^ 2) γ ∧
    (∫ u, ‖X u‖ ^ 2 ∂γ) = L⁻¹ * ∑' n : ℤ,
      (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n) := by
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  let X : SmoothPeriodic L → EuclideanSpace ℂ (Fin (J + 1)) := fun u =>
    WithLp.toLp 2 (fun j : Fin (J + 1) =>
      (Real.sqrt (factorialWeight p b j) : ℂ) * iteratedDeriv j u.val.toFun x)
  obtain ⟨hm, hs, hG, hc, hi⟩ := physicalGaussian_weighted_jet_gaussian_centered
    p b hp hb sc hsc L hL (factorialWeight p b) x J
  have hd := physicalGaussian_derivative_second_moments p b hp hb sc hsc L hL x
  have hnorm (u : SmoothPeriodic L) : ‖X u‖ ^ 2 =
      ∑ j ∈ Finset.range (J + 1), factorialWeight p b j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2 :=
    smoothPeriodic_weighted_jet_norm_sq L (factorialWeight p b)
      (factorialWeight_nonneg p b) x J u
  refine ⟨hm, hs, hG, hc, ?_, hnorm,
    physical_covariance_row_summable p b hp hb sc hsc L hL (factorialWeight p b) _, hi, ?_⟩
  · apply euclidean_proper_of_coordinate_pseudo_zero γ X hG
    intro i j
    have he (u : SmoothPeriodic L) : X u i * X u j =
        ((Real.sqrt (factorialWeight p b i) : ℂ) * (Real.sqrt (factorialWeight p b j) : ℂ)) *
        (iteratedDeriv i u.val.toFun x * iteratedDeriv j u.val.toFun x) := by
      change ((Real.sqrt (factorialWeight p b i) : ℂ) * iteratedDeriv i u.val.toFun x) *
        ((Real.sqrt (factorialWeight p b j) : ℂ) * iteratedDeriv j u.val.toFun x) = _
      ring
    simp_rw [he]
    rw [integral_const_mul, hd.1 i j, mul_zero]
  · change (∫ u, ‖X u‖ ^ 2 ∂γ) = _
    simp_rw [hnorm]
    rw [integral_finsetSum]
    · rw [physical_covariance_finite_sum_tsum p b hp hb sc hsc L hL, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul, (hd.2 j).2]
      simp_rw [mul_div_assoc, tsum_mul_left]
      ring
    · intro j hj
      exact (hd.2 j).1.const_mul _


end NlsGge.InfiniteVolume.PositiveEnergy
