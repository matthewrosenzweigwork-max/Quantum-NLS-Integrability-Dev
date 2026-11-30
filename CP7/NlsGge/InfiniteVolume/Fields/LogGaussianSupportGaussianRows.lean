import NlsGge.InfiniteVolume.Fields.LogGaussianSupportTraceEntries
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianWeightedMoments

/-! The exact Gaussian second moment of a physical localization row.
All row functionals are defined only after their dual square sums are proved
finite. Transport uses the SAME smooth physical Gaussian and Fourier samples. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
  NlsGge.Signed.Periodic NlsGge.Probability

/-- Literal orthonormal cross-circle localization matrix. -/
def physicalLocalizationKernel (χ : ℝ → ℝ) (T L h : ℝ) (m n : ℤ) : ℂ :=
  (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
    cutoffFourier χ (freq T m - freq L n) *
      Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ))

/-- Compact-cutoff Fourier rows have a frequency-independent absolute bound. -/
theorem physicalLocalizationKernel_norm_le (χ : ℝ → ℝ) (T L h : ℝ) (m n : ℤ) :
    ‖physicalLocalizationKernel χ T L h m n‖ ≤
      (Real.sqrt (L * T))⁻¹ * ∫ x : ℝ, |χ x| := by
  dsimp only [physicalLocalizationKernel]
  rw [norm_mul, norm_physical_phase, mul_one, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (cutoffFourier_norm_le χ _) (by positivity)

/-- The actual Fourier row defines a dual vector in every auxiliary Sobolev
carrier used for the physical Gaussian; no formal divergent sum is used. -/
theorem physicalLocalizationKernel_weighted_summable {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (χ : ℝ → ℝ) (T h : ℝ) (m : ℤ) :
    Summable (fun n : ℤ => ‖physicalLocalizationKernel χ T L h m n‖ ^ 2 /
      (convexSobolevWeight hp hsc s).toFun (freq L n)) := by
  let C : ℝ := (Real.sqrt (L * T))⁻¹ * ∫ x : ℝ, |χ x|
  have hs := (summable_pow_div_convexWeight hp hb hsc s hL 0).mul_left (C ^ 2)
  simp only [Nat.mul_zero, pow_zero] at hs
  apply hs.of_nonneg_of_le (fun n =>
    div_nonneg (sq_nonneg _) ((convexSobolevWeight hp hsc s).nonneg _))
  intro n
  have hn := pow_le_pow_left₀ (norm_nonneg _) (physicalLocalizationKernel_norm_le χ T L h m n) 2
  simpa only [C, convexSobolevWeight, sobolevWeight, div_eq_mul_inv, one_mul] using
    div_le_div_of_nonneg_right hn ((convexSobolevWeight hp hsc s).nonneg _)

/-- The precision trace of each row is genuinely summable. -/
theorem physicalLocalizationKernel_trace_summable {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {L : ℝ} (hL : 0 < L) (χ : ℝ → ℝ) (T h : ℝ) (m : ℤ) :
    Summable (fun n : ℤ => ‖physicalLocalizationKernel χ T L h m n‖ ^ 2 /
      evenSeries sc (freq L n)) := by
  simpa only [convexSobolevWeight, sobolevWeight, neg_zero, Real.rpow_zero, mul_one] using
    physicalLocalizationKernel_weighted_summable hp hb hsc 0 hL χ T h m

set_option backward.isDefEq.respectTransparency false in
/-- The localized physical Fourier coefficient is a genuine Gaussian scalar;
its squared norm is integrable and has the exact full-row second moment. -/
theorem physicalGaussian_localized_row_second_moment
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (T h : ℝ) (m : ℤ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let X := fun u : SmoothPeriodic L => cellFourierCoeff T (localizedField χ h u.val.toFun) m
    HasGaussianLaw X γ ∧ Integrable (fun u => ‖X u‖ ^ 2) γ ∧
      (∫ u, ‖X u‖ ^ 2 ∂γ) =
        ∑' n : ℤ, ‖physicalLocalizationKernel χ T L h m n‖ ^ 2 / evenSeries sc (freq L n) := by
  dsimp only
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨hS, hdata⟩ := physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  let : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  obtain ⟨Γ, K, hprob, hK, hmap, hcoeff, hΓ, hG, hrest⟩ := hdata
  let : IsGaussian Γ := hG
  let a := physicalLocalizationKernel χ T L h m
  have ha := physicalLocalizationKernel_weighted_summable hp0 hb hsc 1 hL χ T h m
  let D := weightedSeriesFunctional (cmPhysicalAmbientWeight (evenSeries sc) L 1) a ha
  have hKlaw : HasGaussianLaw K γ := by
    refine ⟨hK.aemeasurable, ?_⟩
    rw [hmap]
    exact hG
  have heq : (fun u => D (K u)) =ᵐ[γ]
      (fun u => cellFourierCoeff T (localizedField χ h u.val.toFun) m) := by
    filter_upwards [hcoeff] with u hu
    let z : WeightedCircle (convexSobolevWeight hp0 hsc 1) L := K u
    have hs := summable_norm_mul_pow_freq hp0 hb hsc 1 hL z 0
    simp only [pow_zero, mul_one] at hs
    have hr : fourierSeriesTsum L (z : ℤ → ℂ) = u.val.toFun :=
      LogReconstruction.fourierSeriesTsum_realizes hL u.val.toFun
        (smoothPeriodic_contDiff L u).continuous u.property (z : ℤ → ℂ)
        (hu.trans (smoothFourierCoefficients_eq_periodicFourierCoeff L u)) hs
    have hrow := hasSum_localized_matrix_physical χ hχ hc T L h hL.le _ hs m
    rw [hr] at hrow
    exact (weightedSeriesFunctional_hasSum _ a ha (K u)).unique hrow
  have hDlaw : HasGaussianLaw (fun u => D (K u)) γ := hKlaw.map_fun (D.restrictScalars ℝ)
  have hXlaw := hDlaw.congr heq
  refine ⟨hXlaw, hXlaw.memLp_two.integrable_norm_pow (by norm_num), ?_⟩
  calc
    _ = ∫ u, ‖D (K u)‖ ^ 2 ∂γ :=
      integral_congr_ae (heq.fun_comp (fun z : ℂ => ‖z‖ ^ 2)).symm
    _ = ∫ c, ‖D c‖ ^ 2 ∂Γ := by
      rw [← hmap, integral_map hK.aemeasurable
        (by fun_prop : Continuous (fun c : GaussianHilbert (evenSeries sc) L 1 => ‖D c‖ ^ 2)).aestronglyMeasurable]
    _ = _ := weightedSeriesFunctional_expected_norm_sq (evenSeries sc) L 1 Γ hΓ hrest.1
      a ha (physicalLocalizationKernel_trace_summable hp0 hb hsc hL χ T h m)

end NlsGge.Thermodynamic.LogGaussianLocalization
