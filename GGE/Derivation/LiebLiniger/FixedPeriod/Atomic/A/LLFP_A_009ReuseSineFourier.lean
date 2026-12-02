import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReusePhysicalCosineCriterion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The imaginary/sine part of the full Fourier coefficient of the physical
periodic two-particle Bethe relative profile vanishes. This is proved by
direct integration, not stipulated as a property of a periodic Fourier basis.
The earlier cosine integral then gives the entire real Fourier coefficient.
The physical two-coordinate operator-domain identification remains separate.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

private def betheSineWronskian (k omega L : ℝ) (x : ℝ) : ℝ :=
  k * Real.sin (k * (x - L / 2)) * Real.sin (omega * x) +
    omega * Real.cos (k * (x - L / 2)) * Real.cos (omega * x)

private theorem betheSineWronskian_hasDerivAt (k omega L x : ℝ) :
    HasDerivAt (betheSineWronskian k omega L)
      ((k ^ 2 - omega ^ 2) *
        (Real.cos (k * (x - L / 2)) * Real.sin (omega * x))) x := by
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
  have h := ((hsk.const_mul k).mul hso).add ((hck.const_mul omega).mul hco)
  convert h using 1
  · funext y
    simp [betheSineWronskian, Function.comp_apply, Pi.mul_apply, Pi.add_apply]
  · simp only [Function.comp_apply] at *
    ring

/-- The physical Bethe relative-coordinate profile has zero sine moment
at every frequency compatible with the original period, provided the
frequency does not equal the Bethe momentum. -/
theorem bethe_sine_moment (k omega L : ℝ)
    (hden : k ^ 2 ≠ omega ^ 2)
    (hcos : Real.cos (omega * L) = 1)
    (hsin : Real.sin (omega * L) = 0) :
    (∫ r in (0 : ℝ)..L,
      Real.cos (k * (r - L / 2)) * Real.sin (omega * r)) = 0 := by
  have hc : Continuous (fun r : ℝ =>
      Real.cos (k * (r - L / 2)) * Real.sin (omega * r)) := by fun_prop
  have hi : IntervalIntegrable (fun r : ℝ =>
      Real.cos (k * (r - L / 2)) * Real.sin (omega * r))
      MeasureTheory.volume 0 L := hc.intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun r : ℝ =>
      (k ^ 2 - omega ^ 2) *
        (Real.cos (k * (r - L / 2)) * Real.sin (omega * r)))
      MeasureTheory.volume 0 L := hi.const_mul _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r ∈ Set.uIcc (0 : ℝ) L) =>
      betheSineWronskian_hasDerivAt k omega L r) hi'
  have h0 : betheSineWronskian k omega L 0 =
      omega * Real.cos (k * L / 2) := by
    simp only [betheSineWronskian, mul_zero, Real.cos_zero,
      Real.sin_zero, mul_one, zero_add, zero_sub]
    have ha : k * (-(L / 2)) = -(k * L / 2) := by ring
    rw [ha, Real.cos_neg]
  have hL : betheSineWronskian k omega L L =
      omega * Real.cos (k * L / 2) := by
    simp only [betheSineWronskian, hcos, hsin, mul_one, mul_zero, zero_add]
    have ha : k * (L - L / 2) = k * L / 2 := by ring
    rw [ha]
  have hI : (k ^ 2 - omega ^ 2) *
      (∫ r in (0 : ℝ)..L,
        Real.cos (k * (r - L / 2)) * Real.sin (omega * r)) = 0 := by
    rw [← intervalIntegral.integral_const_mul, hFTC, hL, h0]
    ring
  exact (mul_eq_zero.mp hI).resolve_left (sub_ne_zero.mpr hden)

/-- Every strictly positive integer Fourier sine coefficient of the
actual periodic Bethe profile vanishes, for its physical frequencies. -/
theorem bethe_sine_moment_nat (k L : ℝ) (n : ℕ)
    (hL : 0 < L) (hk : 0 < k) (hkupper : k < Real.pi / L) :
    (∫ r in (0 : ℝ)..L,
      Real.cos (k * (r - L / 2)) *
        Real.sin (betheFourierFrequency L n * r)) = 0 := by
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
  exact bethe_sine_moment k (betheFourierFrequency L n) L hden hc hs

/-- Actual unnormalized-Lebesgue sine Fourier coefficient of the physical
relative-coordinate wavefunction (with the convention 1/L). -/
def betheFourierSinMoment (C k L : ℝ) (n : ℕ) : ℝ :=
  (1 / L) * (∫ r in (0 : ℝ)..L,
    C * (Real.cos (k * (r - L / 2)) *
      Real.sin (betheFourierFrequency L n * r)))

theorem betheFourierSinMoment_eq_zero (C k L : ℝ) (n : ℕ)
    (hL : 0 < L) (hk : 0 < k) (hkupper : k < Real.pi / L) :
    betheFourierSinMoment C k L n = 0 := by
  unfold betheFourierSinMoment
  rw [intervalIntegral.integral_const_mul,
    bethe_sine_moment_nat k L n hL hk hkupper]
  ring

/-- Existence and uniqueness of the physical Bethe momentum, now with
both actual real Fourier moments: the sine moments vanish and the fourth-
frequency cosine moments have infinite sum. -/
theorem existsUnique_normalized_bethe_full_real_fourier_obstruction
    (L eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃! k : ℝ,
      0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      L * (∫ r in (0 : ℝ)..L,
        (bethePhysicalContactAmplitude k L *
          Real.cos (k * (r - L / 2))) ^ 2) = 1 ∧
      (∀ n : ℕ,
        betheFourierSinMoment (bethePhysicalContactAmplitude k L) k L n = 0) ∧
      ¬ Summable
        (betheFourierCosFourthTerm (bethePhysicalContactAmplitude k L) k L) := by
  obtain ⟨k, hk, hu⟩ :=
    existsUnique_normalized_bethe_contact_fourier_obstruction L eps hL heps
  refine ⟨k, ?_, ?_⟩
  · rcases hk with ⟨hkpos, hkupper, heq, hnorm, _, hdiv⟩
    exact ⟨hkpos, hkupper, heq, hnorm,
      (fun n => betheFourierSinMoment_eq_zero
        (bethePhysicalContactAmplitude k L) k L n hL hkpos hkupper), hdiv⟩
  · intro y hy
    apply hu y
    rcases hy with ⟨hypos, hyupper, heq, hnorm, _, hdiv⟩
    exact ⟨hypos, hyupper, heq, hnorm,
      (betheContactLift_not_differentiableAt
        (bethePhysicalContactAmplitude y L) y L eps
        (bethePhysicalContactAmplitude_pos y L hL hypos hyupper)
        heps (bethe_positive_root_phase L y hL hypos hyupper) heq), hdiv⟩

end LLFP.A009Reuse
