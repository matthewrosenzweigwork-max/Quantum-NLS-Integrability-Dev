import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalJetLaw
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalTraceScalars
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianWeightedMoments

/-! Same-law derivative pseudo-covariances and exact physical second moments. -/
open MeasureTheory ProbabilityTheory NlsGge.Probability
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

set_option backward.isDefEq.respectTransparency false in
theorem physicalGaussian_derivative_second_moments
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (x : ℝ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    (∀ j k : ℕ, (∫ u, iteratedDeriv j u.val.toFun x * iteratedDeriv k u.val.toFun x ∂γ) = 0) ∧
    (∀ j : ℕ, Integrable (fun u => ‖iteratedDeriv j u.val.toFun x‖ ^ 2) γ ∧
      (∫ u, ‖iteratedDeriv j u.val.toFun x‖ ^ 2 ∂γ) =
        L⁻¹ * ∑' n : ℤ, physicalFrequency L n ^ (2 * j) / evenSeries sc (physicalFrequency L n)) := by
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨hS, hdata⟩ := physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  let : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  obtain ⟨Γ, K, hprob, hK, hmap, hcoeff, hΓ, hG, hrest⟩ := hdata
  let : IsGaussian Γ := hG
  let D (j : ℕ) := physicalDerivativeFunctional hp0 hb hsc 1 hL j x
  have hKlaw : HasGaussianLaw K γ := by
    refine ⟨hK.aemeasurable, ?_⟩
    rw [hmap]
    exact hG
  have heq (j : ℕ) : (fun u => D j (K u)) =ᵐ[γ]
      (fun u => iteratedDeriv j u.val.toFun x) := by
    filter_upwards [hcoeff] with u hu
    have hr : smoothFromCoefficients hp0 hb hsc 1 hL (K u) = u :=
      smoothFromCoefficients_eq_of_fourier hp0 hb hsc 1 hL (K u) u hu
    change physicalDerivativeFunctional hp0 hb hsc 1 hL j x (K u) = _
    rw [physicalDerivativeFunctional_reconstruction, hr]
  constructor
  · intro j k
    calc
      _ = ∫ u, D j (K u) * D k (K u) ∂γ :=
        integral_congr_ae ((heq j).mul (heq k)).symm
      _ = ∫ c, D j c * D k c ∂Γ := by
        rw [← hmap, integral_map hK.aemeasurable
          (by fun_prop : Continuous (fun c : GaussianHilbert (evenSeries sc) L 1 => D j c * D k c)).aestronglyMeasurable]
      _ = 0 := weightedSeriesFunctional_pseudo_zero (evenSeries sc) L 1 Γ hΓ hrest.1
        (physicalDerivativeKernel L j x) (physicalDerivativeKernel L k x)
        (physicalDerivativeKernel_weighted_summable hp0 hb hsc 1 hL j x)
        (physicalDerivativeKernel_weighted_summable hp0 hb hsc 1 hL k x)
  · intro j
    have hDlaw : HasGaussianLaw (fun u => D j (K u)) γ :=
      hKlaw.map_fun ((D j).restrictScalars ℝ)
    have hid : Integrable (fun u => ‖D j (K u)‖ ^ 2) γ :=
      hDlaw.memLp_two.integrable_norm_pow (by norm_num)
    refine ⟨hid.congr ((heq j).fun_comp (fun z : ℂ => ‖z‖ ^ 2)), ?_⟩
    have hrow : Summable (fun n : ℤ => physicalFrequency L n ^ (2 * j) /
        evenSeries sc (physicalFrequency L n)) := by
      simpa only [one_mul] using
        physical_derivative_covariance_summable p b hp hb sc hsc L hL (fun _ => 1) j
    have htr : Summable (fun n : ℤ => ‖physicalDerivativeKernel L j x n‖ ^ 2 /
        evenSeries sc (cmPhysicalFrequency L n)) := by
      convert hrow.mul_left L⁻¹ using 1
      funext n
      rw [physicalDerivativeKernel_norm_sq L hL]
      change L⁻¹ * physicalFrequency L n ^ (2 * j) / evenSeries sc (physicalFrequency L n) = _
      ring
    calc
      _ = ∫ u, ‖D j (K u)‖ ^ 2 ∂γ :=
        integral_congr_ae ((heq j).fun_comp (fun z : ℂ => ‖z‖ ^ 2)).symm
      _ = ∫ c, ‖D j c‖ ^ 2 ∂Γ := by
        rw [← hmap, integral_map hK.aemeasurable
          (by fun_prop : Continuous (fun c : GaussianHilbert (evenSeries sc) L 1 => ‖D j c‖ ^ 2)).aestronglyMeasurable]
      _ = ∑' n : ℤ, ‖physicalDerivativeKernel L j x n‖ ^ 2 /
          evenSeries sc (cmPhysicalFrequency L n) :=
        weightedSeriesFunctional_expected_norm_sq (evenSeries sc) L 1 Γ hΓ hrest.1
          (physicalDerivativeKernel L j x)
          (physicalDerivativeKernel_weighted_summable hp0 hb hsc 1 hL j x) htr
      _ = _ := by
        simp_rw [physicalDerivativeKernel_norm_sq L hL, mul_div_assoc]
        rw [tsum_mul_left]
        rfl

end NlsGge.InfiniteVolume.PositiveEnergy
