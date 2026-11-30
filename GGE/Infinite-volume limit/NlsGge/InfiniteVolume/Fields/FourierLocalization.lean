import NlsGge.InfiniteVolume.Fields.LocalizationOperators

/-! The physical integral-to-matrix identity and cross-circle multiplication in `proof:ST-07`.
The input is the actual smooth realization of the weighted Fourier coefficients. -/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- The translated physical Fourier mode has the expected phase and displacement. -/
theorem localized_fourier_mode_integral (χ : ℝ → ℝ) (L h η : ℝ) (a : ℂ) (n : ℤ) :
    (∫ x : ℝ, (χ x : ℂ) * fourierTerm L a n (x + h) *
      Complex.exp (-(Complex.I * (η : ℂ) * (x : ℂ)))) =
      (a * ((Real.sqrt L : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (freq L n : ℂ) * (h : ℂ))) *
          multiplierFT χ (η - freq L n) := by
  rw [multiplierFT, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hexp : Complex.exp (Complex.I * (freq L n : ℂ) * ((x + h : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (η : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * (freq L n : ℂ) * (h : ℂ)) *
        Complex.exp (-(((η - freq L n) * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only [fourierTerm]
  calc
    _ = ((χ x : ℂ) * a * ((Real.sqrt L : ℝ) : ℂ)⁻¹) *
        (Complex.exp (Complex.I * (freq L n : ℂ) * ((x + h : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (η : ℂ) * (x : ℂ)))) := by ring
    _ = _ := by rw [hexp]; ring

/-- Actual absolute coefficient summability justifies exchanging the Fourier series
with the compactly supported physical integral. -/
theorem localized_fourier_hasSum {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (t : ℝ) {L : ℝ} (hL : 0 < L)
    (z : WeightedCircle (convexSobolevWeight hp hsc t) L)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (T h : ℝ) (m : ℤ) :
    HasSum (fun n : ℤ =>
      (((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt L : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (freq L n : ℂ) * (h : ℂ)) *
        multiplierFT χ (freq T m - freq L n)) * (z : ℤ → ℂ) n)
      (cellFourierCoeff T (fun x => (χ x : ℂ) *
        convexFieldOfCoeffs hp hb hsc t hL z (x + h)) m) := by
  have hs := summable_norm_mul_pow_freq hp hb hsc t hL z 0
  simp only [pow_zero, mul_one] at hs
  let F : ℤ → ℝ → ℂ := fun n x => (χ x : ℂ) *
    fourierTerm L ((z : ℤ → ℂ) n) n (x + h) *
      Complex.exp (-(Complex.I * (freq T m : ℂ) * (x : ℂ)))
  have hnorm (n : ℤ) (x : ℝ) : ‖F n x‖ = ‖(z : ℤ → ℂ) n‖ * (Real.sqrt L)⁻¹ * |χ x| := by
    have hterm : ‖fourierTerm L ((z : ℤ → ℂ) n) n (x + h)‖ =
        ‖(z : ℤ → ℂ) n‖ * (Real.sqrt L)⁻¹ := by
      simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
        iteratedDeriv_fourierTerm L ((z : ℤ → ℂ) n) n 0 (x + h)
    have hexp : ‖Complex.exp (-(Complex.I * (freq T m : ℂ) * (x : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    dsimp only [F]
    rw [norm_mul, norm_mul, hterm, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hcont (n : ℤ) : Continuous (F n) := by
    have ht := (fourierTerm_contDiff L ((z : ℤ → ℂ) n) n).continuous.comp
      (continuous_id.add_const h)
    exact ((Complex.continuous_ofReal.comp hχ).mul ht).mul (by fun_prop)
  have hpoint (x : ℝ) : HasSum (fun n => F n x)
      ((χ x : ℂ) * convexFieldOfCoeffs hp hb hsc t hL z (x + h) *
        Complex.exp (-(Complex.I * (freq T m : ℂ) * (x : ℂ)))) := by
    have hsn : Summable (fun n : ℤ => fourierTerm L ((z : ℤ → ℂ) n) n (x + h)) := by
      apply Summable.of_norm_bounded (hs.mul_right (Real.sqrt L)⁻¹)
      intro n
      have hn : ‖fourierTerm L ((z : ℤ → ℂ) n) n (x + h)‖ =
          ‖(z : ℤ → ℂ) n‖ * (Real.sqrt L)⁻¹ := by
        simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
          iteratedDeriv_fourierTerm L ((z : ℤ → ℂ) n) n 0 (x + h)
      exact hn.le
    exact (hsn.hasSum.mul_left (χ x : ℂ)).mul_right
      (Complex.exp (-(Complex.I * (freq T m : ℂ) * (x : ℂ))))
  have hint : Integrable (fun x : ℝ => ∑' n : ℤ,
      ‖(z : ℤ → ℂ) n‖ * (Real.sqrt L)⁻¹ * |χ x|) := by
    simp_rw [tsum_mul_right]
    simpa only [Real.norm_eq_abs] using (hχ.integrable_of_hasCompactSupport hc).norm.const_mul
      ((∑' n : ℤ, ‖(z : ℤ → ℂ) n‖) * (Real.sqrt L)⁻¹)
  have hdom := hasSum_integral_of_dominated_convergence
    (fun n x => ‖(z : ℤ → ℂ) n‖ * (Real.sqrt L)⁻¹ * |χ x|)
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun x => (hnorm n x).le))
    (ae_of_all _ (fun x => (hs.mul_right (Real.sqrt L)⁻¹).mul_right |χ x|))
    hint (ae_of_all _ hpoint)
  convert hdom.mul_left (((Real.sqrt T : ℝ) : ℂ)⁻¹) using 1
  · funext n
    dsimp only [F]
    rw [localized_fourier_mode_integral]
    ring
  · rfl

/-- Cross-circle multiplication is a bounded operator on the actual weighted
carriers, with coefficients equal to the physical localized field integral. -/
theorem exists_convex_multiplication {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {T L : ℝ} (hT : 0 < T) (hL : 0 < L) (t h : ℝ) :
    ∃ A : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) L →L[ℂ]
        WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T,
      ∀ (z : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) L) (m : ℤ),
        (A z : ℤ → ℂ) m = cellFourierCoeff T (fun x => (χ x : ℂ) *
          convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hsc t hL z (x + h)) m := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, c, hK, hc0, henv⟩ := convex_multiplication_fourier_envelope hp hb hsc hσ hσp hχ hc t
  let w := convexSobolevWeight hp0 hsc t
  let A : ℤ → ℤ → ℂ := fun m n =>
    ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt L : ℝ) : ℂ)⁻¹ *
      Complex.exp (Complex.I * (freq L n : ℂ) * (h : ℂ)) * multiplierFT χ (freq T m - freq L n)
  have hA (m n : ℤ) : ‖(Real.sqrt (w.toFun (freq T m)) : ℂ) * A m n /
        (Real.sqrt (w.toFun (freq L n)) : ℂ)‖ ≤
      ((Real.sqrt T)⁻¹ * (Real.sqrt L)⁻¹ * K) *
        Real.exp (-c * |freq T m - freq L n| ^ (1 / σ)) := by
    have hexp : ‖Complex.exp (Complex.I * (freq L n : ℂ) * (h : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have heq : ‖(Real.sqrt (w.toFun (freq T m)) : ℂ) * A m n /
        (Real.sqrt (w.toFun (freq L n)) : ℂ)‖ =
      ((Real.sqrt T)⁻¹ * (Real.sqrt L)⁻¹) *
        ((Real.sqrt (w.toFun (freq T m)) / Real.sqrt (w.toFun (freq L n))) *
          ‖multiplierFT χ (freq T m - freq L n)‖) := by
      dsimp only [A]
      simp only [norm_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), hexp, mul_one]
      ring
    rw [heq]
    calc
      _ ≤ ((Real.sqrt T)⁻¹ * (Real.sqrt L)⁻¹) *
          (K * Real.exp (-c * |freq T m - freq L n| ^ (1 / σ))) :=
        mul_le_mul_of_nonneg_left (henv (freq T m) (freq L n)) (by positivity)
      _ = _ := by ring
  obtain ⟨B, hsum⟩ := exists_decaying_weighted_operator w w hT hL A
    (by positivity) hc0 (by positivity : 0 < 1 / σ) hA
  refine ⟨B, fun z m => ?_⟩
  exact (hsum z m).unique (localized_fourier_hasSum hp0 hb hsc t hL z hχ.1.continuous hc T h m)

end NlsGge.Thermodynamic.GaussianLocalization
