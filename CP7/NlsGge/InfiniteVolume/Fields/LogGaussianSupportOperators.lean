import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGevreyFourier
import NlsGge.InfiniteVolume.Fields.LocalizationOperators

/-! Concrete logarithmic Gevrey localization for ST-08.
The ST-07 helper imports are coordinator-authorized read-only snapshots;
no unproved ST-07 conclusion is used by these supporting results. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed
  NlsGge.Signed.Periodic LogWeightComparison

/-- The actual precision-conjugated logarithmic Fourier kernel has a
stretched exponential envelope, for every real q and the SAME precision. -/
theorem log_multiplication_fourier_envelope {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (q : ℝ) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x y : ℝ,
      (Real.sqrt ((logSobolevWeight (evenSeries sc) hS q).toFun x) /
        Real.sqrt ((logSobolevWeight (evenSeries sc) hS q).toFun y)) *
        ‖cutoffFourier χ (x - y)‖ ≤ K * Real.exp (-c * |x - y| ^ (1 / σ)) := by
  dsimp only
  obtain ⟨K, c, hK, hc0, henv⟩ := GaussianLocalization.convex_multiplication_fourier_envelope
    hp hb hsc hσ hσp hχ hc (1 / 2)
  obtain ⟨K', hK', henv'⟩ := log_conjugated_envelope (evenSeries sc)
    (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q (cutoffFourier χ)
    hK hc0 (by positivity : 0 < 1 / σ) henv
  exact ⟨K', c / 2, hK', by positivity, henv'⟩

/-- The exact physical matrix defines a bounded operator between both genuine
logarithmic coefficient spaces. Every row is a convergent series. -/
theorem exists_log_multiplication {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {T L : ℝ} (hT : 0 < T) (hL : 0 < L) (q h : ℝ) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ A : LogWeightedCircle (evenSeries sc) hS q L →L[ℂ]
        LogWeightedCircle (evenSeries sc) hS q T,
      (∀ (z : LogWeightedCircle (evenSeries sc) hS q L) (m : ℤ),
        HasSum (fun n : ℤ =>
          (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
            cutoffFourier χ (freq T m - freq L n) *
              Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * (z : ℤ → ℂ) n)
          ((A z : ℤ → ℂ) m)) ∧
      (∀ (f : SmoothPeriodic L) (z : LogWeightedCircle (evenSeries sc) hS q L),
        (z : ℤ → ℂ) = smoothFourierCoefficients L f →
        ∀ m : ℤ, (A z : ℤ → ℂ) m =
          cellFourierCoeff T (localizedField χ h f.val.toFun) m) := by
  dsimp only
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨K, c, hK, hc0, henv⟩ := log_multiplication_fourier_envelope hp hb hsc hσ hσp hχ hc q
  let w := logSobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp0) q
  let A : ℤ → ℤ → ℂ := fun m n =>
    (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
      cutoffFourier χ (freq T m - freq L n) *
        Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ))
  have hA (m n : ℤ) : ‖(Real.sqrt (w.toFun (freq T m)) : ℂ) * A m n /
      (Real.sqrt (w.toFun (freq L n)) : ℂ)‖ ≤
      ((Real.sqrt (L * T))⁻¹ * K) * Real.exp (-c * |freq T m - freq L n| ^ (1 / σ)) := by
    have heq : ‖(Real.sqrt (w.toFun (freq T m)) : ℂ) * A m n /
        (Real.sqrt (w.toFun (freq L n)) : ℂ)‖ =
        (Real.sqrt (L * T))⁻¹ *
          ((Real.sqrt (w.toFun (freq T m)) / Real.sqrt (w.toFun (freq L n))) *
            ‖cutoffFourier χ (freq T m - freq L n)‖) := by
      dsimp only [A]
      simp only [norm_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), norm_physical_phase, mul_one]
      ring
    rw [heq]
    calc
      _ ≤ (Real.sqrt (L * T))⁻¹ *
          (K * Real.exp (-c * |freq T m - freq L n| ^ (1 / σ))) :=
        mul_le_mul_of_nonneg_left (henv (freq T m) (freq L n)) (by positivity)
      _ = _ := by ring
  obtain ⟨B, hsum⟩ := GaussianLocalization.exists_decaying_weighted_operator w w hT hL A
    (by positivity) hc0 (by positivity : 0 < 1 / σ) hA
  refine ⟨B, hsum, fun f z hz m => ?_⟩
  exact (hsum z m).unique
    (log_hasSum_localized_matrix_field hp0 hb hsc q χ hχ.1.continuous hc T L h hL f z hz m)

end NlsGge.Thermodynamic.LogGaussianLocalization
