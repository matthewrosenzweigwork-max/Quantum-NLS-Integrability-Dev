import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseSineFourier

/-!
The complete complex exponential Fourier coefficient of the physically
normalized periodic Bethe contact profile. The complex coefficient is
defined by its actual Lebesgue interval integral, not by a hypothetical
spectral coefficient. Its imaginary part vanishes by the Wronskian
sine-integral theorem and its fourth-frequency quadratic sum diverges.
The two-coordinate free Hamiltonian form-domain identification is separate.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

/-- Genuine complex Fourier coefficient with the physical period,
unnormalized Lebesgue integral, and coefficient convention 1/L. -/
def betheFourierComplexMoment (C k L : ℝ) (n : ℕ) : ℂ :=
  ((1 / L : ℝ) : ℂ) *
    (∫ r in (0 : ℝ)..L,
      ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ) *
        Complex.exp ((-(betheFourierFrequency L n * r) : ℝ) * Complex.I))

/-- The exact complex Fourier integral is real and coincides with the
previously evaluated cosine Fourier integral, at every nonzero physical
Fourier frequency. No evenness assumption or formal Fourier expansion. -/
theorem betheFourierComplexMoment_eq_cos (C k L : ℝ) (n : ℕ)
    (hL : 0 < L) (hk : 0 < k) (hkupper : k < Real.pi / L) :
    betheFourierComplexMoment C k L n =
      (betheFourierCosMoment C k L n : ℂ) := by
  let omega := betheFourierFrequency L n
  have hpoint (r : ℝ) :
      ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ) *
          Complex.exp ((-(omega * r) : ℝ) * Complex.I) =
        (((C * Real.cos (k * (r - L / 2))) *
            Real.cos (omega * r) : ℝ) : ℂ) -
          (((C * Real.cos (k * (r - L / 2))) *
            Real.sin (omega * r) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    simp only [
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hcos : IntervalIntegrable (fun r : ℝ =>
        (((C * Real.cos (k * (r - L / 2))) *
            Real.cos (omega * r) : ℝ) : ℂ))
        MeasureTheory.volume 0 L := by
    have hc : Continuous (fun r : ℝ =>
        (((C * Real.cos (k * (r - L / 2))) *
            Real.cos (omega * r) : ℝ) : ℂ)) := by fun_prop
    exact hc.intervalIntegrable _ _
  have hsin : IntervalIntegrable (fun r : ℝ =>
        (((C * Real.cos (k * (r - L / 2))) *
            Real.sin (omega * r) : ℝ) : ℂ) * Complex.I)
        MeasureTheory.volume 0 L := by
    have hc : Continuous (fun r : ℝ =>
        (((C * Real.cos (k * (r - L / 2))) *
            Real.sin (omega * r) : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact hc.intervalIntegrable _ _
  have hsin0 : (∫ r in (0 : ℝ)..L,
        C * (Real.cos (k * (r - L / 2)) *
          Real.sin (omega * r))) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    change C * (∫ r in (0 : ℝ)..L,
        Real.cos (k * (r - L / 2)) *
          Real.sin (betheFourierFrequency L n * r)) = 0
    rw [bethe_sine_moment_nat k L n hL hk hkupper]
    ring
  unfold betheFourierComplexMoment
  change ((1 / L : ℝ) : ℂ) * (∫ r in (0 : ℝ)..L,
      ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ) *
        Complex.exp ((-(omega * r) : ℝ) * Complex.I)) =
        (betheFourierCosMoment C k L n : ℂ)
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub hcos hsin]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  simp only [mul_assoc]
  change ((1 / L : ℝ) : ℂ) *
      (((∫ r in (0 : ℝ)..L,
          C * (Real.cos (k * (r - L / 2)) *
            Real.cos (omega * r))) : ℝ) -
        ((∫ r in (0 : ℝ)..L,
          C * (Real.cos (k * (r - L / 2)) *
            Real.sin (omega * r))) : ℝ) * Complex.I) =
        (betheFourierCosMoment C k L n : ℂ)
  rw [hsin0]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  unfold betheFourierCosMoment
  norm_cast

/-- Fourth-frequency quadratic energy from actual complex Fourier
coefficients. This is the spectral quantity for a full complex Fourier
basis, not just the cosine moments. -/
def betheFourierComplexFourthTerm (C k L : ℝ) (n : ℕ) : ℝ :=
  betheFourierFrequency L n ^ 4 *
    ‖betheFourierComplexMoment C k L n‖ ^ 2

theorem betheFourierComplexFourthTerm_eq (C k L : ℝ) (n : ℕ)
    (hL : 0 < L) (hk : 0 < k) (hkupper : k < Real.pi / L) :
    betheFourierComplexFourthTerm C k L n =
      betheFourierCosFourthTerm C k L n := by
  unfold betheFourierComplexFourthTerm betheFourierCosFourthTerm
  rw [betheFourierComplexMoment_eq_cos C k L n hL hk hkupper]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The exact physical complex Fourier coefficients have infinite fourth-
frequency quadratic energy, for every positive coupling and period. -/
theorem betheFourierComplexFourth_not_summable (C k L : ℝ)
    (hC : 0 < C) (hL : 0 < L)
    (hk : 0 < k) (hkupper : k < Real.pi / L) :
    ¬ Summable (betheFourierComplexFourthTerm C k L) := by
  have hfun : betheFourierComplexFourthTerm C k L =
      betheFourierCosFourthTerm C k L := by
    funext n
    exact betheFourierComplexFourthTerm_eq C k L n hL hk hkupper
  rw [hfun]
  exact betheFourierCosFourth_not_summable C k L hC hL hk hkupper

/-- The physical period and coupling determine a unique Bethe momentum
whose positive, explicitly double-Lebesgue-normalized two-particle contact
profile has an infinite genuine complex Fourier fourth-frequency energy.
No hypothetical Fourier coefficient or assumed Bethe root is used. -/
theorem existsUnique_normalized_bethe_complex_fourier_obstruction
    (L eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃! k : ℝ,
      0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      L * (∫ r in (0 : ℝ)..L,
        (bethePhysicalContactAmplitude k L *
          Real.cos (k * (r - L / 2))) ^ 2) = 1 ∧
      ¬ Summable
        (betheFourierComplexFourthTerm (bethePhysicalContactAmplitude k L) k L) := by
  obtain ⟨k, ⟨hk, hu, hroot⟩, huniq⟩ :=
    bethe_positive_root_existsUnique L eps hL heps
  have hC := bethePhysicalContactAmplitude_pos k L hL hk hu
  refine ⟨k, ⟨hk, hu, hroot, ?_, ?_⟩, ?_⟩
  · exact bethePhysicalContactAmplitude_normalization k L hL hk hu
  · exact betheFourierComplexFourth_not_summable
      (bethePhysicalContactAmplitude k L) k L hC hL hk hu
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩

end LLFP.A009Reuse
