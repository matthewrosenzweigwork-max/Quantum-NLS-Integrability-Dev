import NlsGge.Signed.PeriodicGaussian

/-! Continuous linear Fourier-series functionals on the actual weighted Hilbert
carrier. Square summability is proved before defining their l² representing vectors. -/
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

variable (w : ℤ → ℝ) [hw : Fact (∀ n, 0 < w n)]

theorem weightedSeries_dual_norm_sq (a : ℤ → ℂ) (n : ℤ) :
    ‖star (a n / (Real.sqrt (w n) : ℂ))‖ ^ 2 = ‖a n‖ ^ 2 / w n := by
  rw [norm_star, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hw.out n).le]

/-- The Riesz vector for a Fourier series against physical coefficients. -/
def weightedSeriesDualVector (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖ ^ 2 / w n)) :
    lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => star (a n / (Real.sqrt (w n) : ℂ)), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, weightedSeries_dual_norm_sq] using ha⟩

/-- The series is a bounded complex linear functional on the genuine carrier. -/
def weightedSeriesFunctional (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / w n)) :
    NlsGge.Pilot.WeightedHilbert w →L[ℂ] ℂ :=
  (innerSL ℂ (weightedSeriesDualVector w a ha)).comp
    (NlsGge.Pilot.weightedIsometry w).toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation agrees with the convergent scalar Fourier series. -/
theorem weightedSeriesFunctional_hasSum (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / w n)) (c : NlsGge.Pilot.WeightedHilbert w) :
    HasSum (fun n => a n * (c : ℤ → ℂ) n) (weightedSeriesFunctional w a ha c) := by
  have he (n : ℤ) : inner ℂ (weightedSeriesDualVector w a ha n)
      (NlsGge.Pilot.weightedIsometry w c n) = a n * (c : ℤ → ℂ) n := by
    rw [RCLike.inner_apply]
    change ((Real.sqrt (w n) : ℂ) * (c : ℤ → ℂ) n) *
      star (star (a n / (Real.sqrt (w n) : ℂ))) = _
    rw [star_star]
    field_simp [NlsGge.Pilot.weightSqrt_ne_zero w n]
  change HasSum (fun n => a n * (c : ℤ → ℂ) n)
    (inner ℂ (weightedSeriesDualVector w a ha) (NlsGge.Pilot.weightedIsometry w c))
  simpa only [he] using
    lp.hasSum_inner (𝕜 := ℂ) (weightedSeriesDualVector w a ha) (NlsGge.Pilot.weightedIsometry w c)

theorem weightedSeriesFunctional_apply (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / w n)) (c : NlsGge.Pilot.WeightedHilbert w) :
    weightedSeriesFunctional w a ha c = ∑' n, a n * (c : ℤ → ℂ) n :=
  (weightedSeriesFunctional_hasSum w a ha c).tsum_eq.symm

theorem weightedSeriesFunctional_projection (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / w n)) (A : Finset ℤ)
    (c : NlsGge.Pilot.WeightedHilbert w) :
    weightedSeriesFunctional w a ha (NlsGge.Pilot.weightedProjection w A c) =
      ∑ n ∈ A, a n * (c : ℤ → ℂ) n := by
  classical
  rw [weightedSeriesFunctional_apply]
  calc
    _ = ∑ n ∈ A, a n * (NlsGge.Pilot.weightedProjection w A c : ℤ → ℂ) n := by
      apply tsum_eq_sum
      intro n hn
      simp only [NlsGge.Pilot.weightedProjection_apply, if_neg hn, mul_zero]
    _ = _ := Finset.sum_congr rfl fun n hn => by
      rw [NlsGge.Pilot.weightedProjection_apply, if_pos hn]

end NlsGge.InfiniteVolume.PositiveEnergy
