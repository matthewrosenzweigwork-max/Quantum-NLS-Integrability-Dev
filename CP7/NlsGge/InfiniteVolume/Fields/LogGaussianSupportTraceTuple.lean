import NlsGge.InfiniteVolume.Fields.LogGaussianSupportTrace

/-! Finite translated tuples with one uniform logarithmic trace/tail constant.
This is the unconditional trace block of ST-08; the conditional residual block
belongs to the separately assigned covariance interface. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed
  NlsGge.Signed.Periodic

/-- The tail is a completed-measurable nonnegative energy on the physical law. -/
theorem aemeasurable_localizedTail
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (T R h : ℝ) (w : PositiveWeight) :
    AEMeasurable (fun u : SmoothPeriodic L => localizedTail w T R χ h u.val.toFun)
      (physicalGaussianLaw p b hp hb sc hsc L hL) := by
  unfold localizedTail
  apply AEMeasurable.tsum
  intro m
  by_cases hm : R < |freq T m|
  · simp only [ite_eq_left hm]
    have he (z : ℂ) : ENNReal.ofReal (w.toFun (freq T m)) * (‖z‖₊ : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (w.toFun (freq T m) * ‖z‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (w.nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
      congr 2
      exact (ENNReal.ofReal_coe_nnreal (p := ‖z‖₊)).symm
    simp_rw [he]
    exact ((physicalGaussian_localized_row_second_moment p b hp hb sc hsc L hL χ hχ hc T h m).2.1.const_mul
      (w.toFun (freq T m))).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  · simp only [ite_eq_right hm]
    exact aemeasurable_const

/-- Finite cutoff tuples have the exact uniform trace and vanishing-tail
modulus. The same C is chosen before every L>=1, translation tuple, and R>=0. -/
theorem physicalGaussian_uniform_logTrace_tuple {p b σ : ℝ}
    (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) (k : ℕ)
    (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ)
    (hχ : ∀ i, IsGevrey σ (χ i) ∧ HasCompactSupport (χ i))
    (hT : ∀ i, 0 < T i) {q₀ q : ℝ} (hq₀ : 1 < q₀) (hq : q₀ ≤ q) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : Fin k → ℝ,
      let γ := physicalGaussianLaw p b hp hb sc hsc L hL
      (∫⁻ u : SmoothPeriodic L,
        ∑ i : Fin k, localizedEnergy (logSobolevWeight (evenSeries sc) hS q) (T i) (χ i) (h i) u.val.toFun ∂γ) ≤
          ENNReal.ofReal C ∧
      (∀ R : ℝ, 0 ≤ R →
        (∫⁻ u : SmoothPeriodic L,
          ∑ i : Fin k, localizedTail (logSobolevWeight (evenSeries sc) hS q) (T i) R (χ i) (h i) u.val.toFun ∂γ) ≤
            ENNReal.ofReal (C * logWeightL R ^ (-(q - q₀)))) := by
  dsimp only
  have hi (i : Fin k) := physicalGaussian_uniform_localized_logEnergy_tail
    hp hb hsc hσ hσp (hχ i).1 (hχ i).2 (hT i) hq₀ hq
  choose C hC hbound using hi
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun L hL hL1 h => ⟨?_, fun R hR => ?_⟩⟩
  · rw [lintegral_finsetSum' Finset.univ (fun i _ => aemeasurable_localizedEnergy
      p b hp hb sc hsc L hL (χ i) (hχ i).1.1.continuous (hχ i).2 (T i) (h i) _)]
    calc
      _ ≤ ∑ i : Fin k, ENNReal.ofReal (C i) :=
        Finset.sum_le_sum fun i _ => (hbound i L hL hL1 (h i)).1
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun i _ => hC i).symm
  · rw [lintegral_finsetSum' Finset.univ (fun i _ => aemeasurable_localizedTail
      p b hp hb sc hsc L hL (χ i) (hχ i).1.1.continuous (hχ i).2 (T i) R (h i) _)]
    calc
      _ ≤ ∑ i : Fin k, ENNReal.ofReal (C i * logWeightL R ^ (-(q - q₀))) :=
        Finset.sum_le_sum fun i _ => (hbound i L hL hL1 (h i)).2 R hR
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          mul_nonneg (hC i) (Real.rpow_nonneg (logWeightL_pos R).le _)), Finset.sum_mul]

end NlsGge.Thermodynamic.LogGaussianLocalization
