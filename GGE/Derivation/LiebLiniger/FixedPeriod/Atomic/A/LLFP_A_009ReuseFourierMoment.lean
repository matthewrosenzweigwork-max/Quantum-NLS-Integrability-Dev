import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseFourierDivergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Exact Fourier cosine integral for the physical contact profile, proved
by a Wronskian antiderivative (without a spectral identity assumption).
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

private def betheWronskian (k omega L : ℝ) (x : ℝ) : ℝ :=
  k * Real.sin (k * (x - L / 2)) * Real.cos (omega * x) -
    omega * Real.cos (k * (x - L / 2)) * Real.sin (omega * x)

private theorem betheWronskian_hasDerivAt (k omega L x : ℝ) :
    HasDerivAt (betheWronskian k omega L)
      ((k ^ 2 - omega ^ 2) *
        (Real.cos (k * (x - L / 2)) * Real.cos (omega * x))) x := by
  have hk : HasDerivAt (fun y : ℝ => k * (y - L / 2)) k x := by
    convert (((hasDerivAt_id x).sub_const (L / 2)).const_mul k) using 1
    · funext y; simp only [id_eq]
    · ring
  have ho : HasDerivAt (fun y : ℝ => omega * y) omega x := by
    convert (hasDerivAt_id x).const_mul omega using 1
    · funext y; simp only [id_eq]
    · ring
  have hsk := (Real.hasDerivAt_sin (k * (x - L / 2))).comp x hk
  have hck := (Real.hasDerivAt_cos (k * (x - L / 2))).comp x hk
  have hso := (Real.hasDerivAt_sin (omega * x)).comp x ho
  have hco := (Real.hasDerivAt_cos (omega * x)).comp x ho
  have h := ((hsk.const_mul k).mul hco).sub ((hck.const_mul omega).mul hso)
  convert h using 1
  · funext y
    simp [betheWronskian, Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
  · simp only [Function.comp_apply] at *
    ring

/-- For a frequency whose sine and cosine match across the physical
period, the exact cosine integral is given by the Bethe contact jump
and the difference of squared momenta. -/
theorem bethe_cosine_moment
    (k omega L : ℝ) (hden : k ^ 2 ≠ omega ^ 2)
    (hcos : Real.cos (omega * L) = 1)
    (hsin : Real.sin (omega * L) = 0) :
    (∫ r in (0 : ℝ)..L,
        Real.cos (k * (r - L / 2)) * Real.cos (omega * r)) =
      (2 * k * Real.sin (k * L / 2)) / (k ^ 2 - omega ^ 2) := by
  have hc : Continuous (fun r : ℝ =>
      Real.cos (k * (r - L / 2)) * Real.cos (omega * r)) := by fun_prop
  have hi : IntervalIntegrable (fun r : ℝ =>
      Real.cos (k * (r - L / 2)) * Real.cos (omega * r))
      MeasureTheory.volume 0 L := hc.intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun r : ℝ =>
      (k ^ 2 - omega ^ 2) *
        (Real.cos (k * (r - L / 2)) * Real.cos (omega * r)))
      MeasureTheory.volume 0 L := hi.const_mul _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r ∈ Set.uIcc (0 : ℝ) L) =>
      betheWronskian_hasDerivAt k omega L r) hi'
  have h0 : betheWronskian k omega L 0 =
      -(k * Real.sin (k * L / 2)) := by
    simp only [betheWronskian, mul_zero, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, sub_zero, zero_sub]
    have ha : k * (-(L / 2)) = -(k * L / 2) := by ring
    rw [ha, Real.sin_neg]
    ring
  have hL : betheWronskian k omega L L =
      k * Real.sin (k * L / 2) := by
    simp only [betheWronskian, hcos, hsin, mul_one, mul_zero, sub_zero]
    have ha : k * (L - L / 2) = k * L / 2 := by ring
    rw [ha]
  have hI : (k ^ 2 - omega ^ 2) *
      (∫ r in (0 : ℝ)..L,
        Real.cos (k * (r - L / 2)) * Real.cos (omega * r)) =
      2 * k * Real.sin (k * L / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [hFTC, hL, h0]
    ring
  apply (eq_div_iff (sub_ne_zero.mpr hden)).2
  nlinarith [hI]

/-- The integer Fourier frequencies on the original torus have exactly
matching sine and cosine at the endpoints, with no altered period. -/
theorem bethe_cosine_moment_nat
    (k L : ℝ) (n : ℕ) (hL : 0 < L) (hk : 0 < k)
    (hkupper : k < Real.pi / L) :
    (∫ r in (0 : ℝ)..L,
        Real.cos (k * (r - L / 2)) *
          Real.cos (betheFourierFrequency L n * r)) =
      (2 * k * Real.sin (k * L / 2)) /
        (k ^ 2 - (betheFourierFrequency L n) ^ 2) := by
  have hw : betheFourierFrequency L n * L =
      ((n : ℝ) + 1) * (2 * Real.pi) := by
    unfold betheFourierFrequency
    field_simp [ne_of_gt hL]
  have hc : Real.cos (betheFourierFrequency L n * L) = 1 := by
    rw [hw]
    simpa only [Nat.cast_add, Nat.cast_one] using
      Real.cos_nat_mul_two_pi (n + 1)
  have hs : Real.sin (betheFourierFrequency L n * L) = 0 := by
    rw [hw]
    have hs0 := Real.sin_add_nat_mul_two_pi (0 : ℝ) (n + 1)
    simp only [zero_add, Real.sin_zero, Nat.cast_add, Nat.cast_one] at hs0
    simpa [Nat.cast_add, Nat.cast_one] using hs0
  have hfreq := betheFourierFrequency_gt L k n hL hkupper
  have hden : k ^ 2 ≠ (betheFourierFrequency L n) ^ 2 := by
    have hωpos : 0 < betheFourierFrequency L n := lt_trans hk hfreq
    have hprod := mul_pos (sub_pos.mpr hfreq)
      (add_pos_of_pos_of_nonneg hωpos (le_of_lt hk))
    intro heq
    nlinarith
  exact bethe_cosine_moment k (betheFourierFrequency L n) L hden hc hs


/-- The genuine, unnormalized-Lebesgue periodic Fourier cosine coefficient
of the physical relative-coordinate Bethe profile. The factor 1/L
corresponds to the original physical torus convention. -/
def betheFourierCosMoment (C k L : ℝ) (n : ℕ) : ℝ :=
  (1 / L) * (∫ r in (0 : ℝ)..L,
    C * (Real.cos (k * (r - L / 2)) *
      Real.cos (betheFourierFrequency L n * r)))

/-- Exact value of the physical cosine Fourier coefficient, by the
proved Wronskian integral. No Fourier coefficient is assumed. -/
theorem betheFourierCosMoment_eq
    (C k L : ℝ) (n : ℕ) (hL : 0 < L) (hk : 0 < k)
    (hkupper : k < Real.pi / L) :
    betheFourierCosMoment C k L n =
      -((2 * C * k * Real.sin (k * L / 2) / L) /
        ((betheFourierFrequency L n) ^ 2 - k ^ 2)) := by
  unfold betheFourierCosMoment
  rw [intervalIntegral.integral_const_mul,
    bethe_cosine_moment_nat k L n hL hk hkupper]
  have hden : k ^ 2 - betheFourierFrequency L n ^ 2 =
      -(betheFourierFrequency L n ^ 2 - k ^ 2) := by ring
  calc
    (1 / L) * (C * ((2 * k * Real.sin (k * L / 2)) /
        (k ^ 2 - betheFourierFrequency L n ^ 2))) =
        (2 * C * k * Real.sin (k * L / 2) / L) /
          (k ^ 2 - betheFourierFrequency L n ^ 2) := by ring
    _ = -((2 * C * k * Real.sin (k * L / 2) / L) /
          (betheFourierFrequency L n ^ 2 - k ^ 2)) := by
      rw [hden]
      simp only [div_neg]

/-- The actual cosine Fourier integrals, weighted by the fourth power of
their physical frequencies; unlike `betheFourierWeight`, this definition
contains the integral itself. -/
def betheFourierCosFourthTerm (C k L : ℝ) (n : ℕ) : ℝ :=
  (betheFourierFrequency L n) ^ 4 * (betheFourierCosMoment C k L n) ^ 2

/-- Exact equality between the fourth-frequency weights of the actual
cosine Fourier integrals and the explicit positive rational series. -/
theorem betheFourierCosFourthTerm_eq
    (C k L : ℝ) (n : ℕ) (hL : 0 < L) (hk : 0 < k)
    (hkupper : k < Real.pi / L) :
    betheFourierCosFourthTerm C k L n = betheFourierWeight C k L n := by
  rw [betheFourierCosFourthTerm, betheFourierCosMoment_eq C k L n hL hk hkupper]
  unfold betheFourierWeight
  ring

/-- The fourth-frequency weighted squared cosine Fourier coefficients
of the actual physical Bethe profile have divergent sum. No periodic
Sobolev-domain hypothesis or Fourier coefficient identity is assumed. -/
theorem betheFourierCosFourth_not_summable
    (C k L : ℝ) (hC : 0 < C) (hL : 0 < L)
    (hk : 0 < k) (hkupper : k < Real.pi / L) :
    ¬ Summable (betheFourierCosFourthTerm C k L) := by
  have hfun : betheFourierCosFourthTerm C k L =
      betheFourierWeight C k L := by
    funext n
    exact betheFourierCosFourthTerm_eq C k L n hL hk hkupper
  rw [hfun]
  exact betheFourierWeight_not_summable C k L hC hL hk hkupper

/-- For every physical positive coupling and period, the exact Bethe
root admits no finite fourth-frequency cosine Fourier energy. This is a
noncircular, integral-level obstruction; identification of the full
two-particle free Hamiltonian form domain is the remaining step. -/
theorem exists_betheFourierCosFourth_not_summable
    (L eps C : ℝ) (hL : 0 < L) (heps : 0 < eps) (hC : 0 < C) :
    ∃ k : ℝ, 0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      ¬ Summable (betheFourierCosFourthTerm C k L) := by
  obtain ⟨k, hk, hkupper, hroot⟩ := bethe_positive_root_exists L eps hL heps
  exact ⟨k, hk, hkupper, hroot,
    betheFourierCosFourth_not_summable C k L hC hL hk hkupper⟩

end LLFP.A009Reuse
