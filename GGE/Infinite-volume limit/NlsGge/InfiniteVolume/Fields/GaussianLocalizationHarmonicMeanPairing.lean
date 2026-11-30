import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftTestPairing
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.InfiniteVolume.Fields.PrecisionFourier

/-! The test pairing agrees with the physical integral at EVERY synthesized
Hilbert vector, and thus also at the same Hilbert conditional mean. -/
set_option autoImplicit false
open MeasureTheory Filter
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy
  NlsGge.Signed.Periodic NlsGge.Probability

/-- The reflected Fourier sign of a real test, with orthonormal normalization. -/
theorem conj_cellFourierCoeff_real (g : ℝ → ℝ) (L : ℝ) (n : ℤ) :
    starRingEnd ℂ (cellFourierCoeff L (fun x => (g x : ℂ)) n) =
      (Real.sqrt L : ℂ)⁻¹ * multiplierFT g (-freq L n) := by
  rw [Lift.conj_cellFourierCoeff]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Complex.conj_ofReal]
  congr 1
  unfold physicalFrequency freq
  push_cast
  ring

/-- Exact physical test pairing for every weighted vector, with no exceptional
set. Compact support supplies genuine integrability. -/
theorem testPairing_hilbertSmooth_real {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / NlsGge.Signed.evenSeries sc (physicalFrequency L n)))
    {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (z : GaussianHilbert (NlsGge.Signed.evenSeries sc) L s) :
    Lift.testPairing (NlsGge.Signed.evenSeries sc) L s hL hsum (fun x => (g x : ℂ)) z =
      ∫ x : ℝ, (hilbertSmooth hp hb hsc s hL z).val.toFun x * (g x : ℂ) := by
  have h := localized_fourier_hasSum hp hb hsc s hL
    (show WeightedCircle (convexSobolevWeight hp hsc s) L from z) hg hc 1 0 0
  have hf0 : freq (1 : ℝ) (0 : ℤ) = 0 := by simp only [freq, Int.cast_zero, mul_zero, zero_div]
  have hcell : cellFourierCoeff 1
      (fun x => (g x : ℂ) * convexFieldOfCoeffs hp hb hsc s hL z (x + 0)) 0 =
        ∫ x : ℝ, convexFieldOfCoeffs hp hb hsc s hL z x * (g x : ℂ) := by
    simp only [cellFourierCoeff, hf0, Real.sqrt_one, Complex.ofReal_one,
      inv_one, one_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      add_zero, mul_comm]
  rw [hcell] at h
  simp only [hf0, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at h
  have h' := Lift.weightedPairing_hasSum (cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries sc) L s)
    (fun n => starRingEnd ℂ (cellFourierCoeff L (fun x => (g x : ℂ)) n))
    (Lift.summable_testPairing (NlsGge.Signed.evenSeries sc) L s hL hsum (fun x => (g x : ℂ))) z
  have h'' : HasSum (fun n : ℤ =>
      (Real.sqrt L : ℂ)⁻¹ * multiplierFT g (-freq L n) *
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries sc) L s z n)
      (Lift.testPairing (NlsGge.Signed.evenSeries sc) L s hL hsum (fun x => (g x : ℂ)) z) := by
    convert h' using 1
    · funext n
      rw [conj_cellFourierCoeff_real]
      rfl
    · rfl
  simpa only [hilbertSmooth, smoothFromCoefficients, SmoothField.ofContDiff] using h''.unique h

/-- Scalar multiplication in the test is conjugate linear. -/
theorem testPairing_const_mul (S : ℝ → ℝ) [Fact (∀ r, 0 < S r)]
    (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    (g : ℝ → ℂ) (c : ℂ) (z : GaussianHilbert S L s) :
    Lift.testPairing S L s hL hsum (fun x => c * g x) z =
      starRingEnd ℂ c * Lift.testPairing S L s hL hsum g z := by
  have h := (Lift.weightedPairing_hasSum (cmPhysicalAmbientWeight S L s)
    (fun n => starRingEnd ℂ (cellFourierCoeff L g n))
    (Lift.summable_testPairing S L s hL hsum g) z).mul_left (starRingEnd ℂ c)
  have h' := Lift.weightedPairing_hasSum (cmPhysicalAmbientWeight S L s)
    (fun n => starRingEnd ℂ (cellFourierCoeff L (fun x => c * g x) n))
    (Lift.summable_testPairing S L s hL hsum (fun x => c * g x)) z
  apply h'.unique
  refine h.congr_fun (fun n => ?_)
  have he : cellFourierCoeff L (fun x => c * g x) n = c * cellFourierCoeff L g n := by
    unfold cellFourierCoeff
    simp_rw [mul_assoc c]
    rw [integral_const_mul]
    ring
  rw [he, map_mul]
  ring

end NlsGge.Thermodynamic.GaussianLocalization
