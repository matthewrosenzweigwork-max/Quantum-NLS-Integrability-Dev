import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseContactNondifferentiability
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Exact divergence of the fourth-frequency Fourier coefficient series for
the physical two-body cosine contact profile. This is a fully proved
arithmetic/summability implication; the independent Fourier integral
identity and the physical free-operator identification are still needed.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

/-- Positive integer Fourier frequencies for a period L. -/
def betheFourierFrequency (L : ℝ) (n : ℕ) : ℝ :=
  2 * Real.pi * ((n : ℝ) + 1) / L

/-- Explicit fourth-frequency weight of the Bethe cosine profile's
candidate Fourier coefficient: the jump divided by L and the
difference of the squared Fourier and Bethe frequencies. -/
def betheFourierWeight (C k L : ℝ) (n : ℕ) : ℝ :=
  let omega := betheFourierFrequency L n
  omega ^ 4 * ((2 * C * k * Real.sin (k * L / 2) / L) /
    (omega ^ 2 - k ^ 2)) ^ 2

/-- The fourth-frequency weight does not decay for a nonzero contact jump
when the Fourier frequency is strictly above the Bethe momentum. -/
theorem fourthFourierWeight_ge (omega k J : ℝ)
    (hk : 0 ≤ k) (hω : k < omega) :
    J ^ 2 ≤ omega ^ 4 * (J / (omega ^ 2 - k ^ 2)) ^ 2 := by
  have hωpos : 0 < omega := lt_of_le_of_lt hk hω
  have hsum : 0 < omega + k := add_pos_of_pos_of_nonneg hωpos hk
  have hden : 0 < omega ^ 2 - k ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hω) hsum]
  have hratio : 1 ≤ omega ^ 2 / (omega ^ 2 - k ^ 2) := by
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg k]
  have hratio2 : 1 ≤ (omega ^ 2 / (omega ^ 2 - k ^ 2)) ^ 2 := by
    have hp : 0 ≤ omega ^ 2 / (omega ^ 2 - k ^ 2) + 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio) hp]
  calc
    J ^ 2 = J ^ 2 * 1 := by ring
    _ ≤ J ^ 2 * (omega ^ 2 / (omega ^ 2 - k ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hratio2 (sq_nonneg J)
    _ = omega ^ 4 * (J / (omega ^ 2 - k ^ 2)) ^ 2 := by ring

theorem betheFourierFrequency_gt (L k : ℝ) (n : ℕ)
    (hL : 0 < L) (hkupper : k < Real.pi / L) :
    k < betheFourierFrequency L n := by
  have hkL : k * L < Real.pi := (lt_div_iff₀ hL).1 hkupper
  have hnat : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpin : 0 ≤ Real.pi * (n : ℝ) := mul_nonneg (le_of_lt Real.pi_pos) hnat
  unfold betheFourierFrequency
  apply (lt_div_iff₀ hL).2
  nlinarith [Real.pi_pos]

/-- A uniform positive lower bound on the full fourth-frequency series.
No assumption of summability is made. -/
theorem betheFourierWeight_lower_bound
    (C k L : ℝ) (hL : 0 < L) (hk : 0 < k)
    (hkupper : k < Real.pi / L) (n : ℕ) :
    (2 * C * k * Real.sin (k * L / 2) / L) ^ 2 ≤
      betheFourierWeight C k L n := by
  exact fourthFourierWeight_ge (betheFourierFrequency L n) k
    (2 * C * k * Real.sin (k * L / 2) / L)
    (le_of_lt hk) (betheFourierFrequency_gt L k n hL hkupper)

/-- For positive amplitude, period and sub-Brillouin Bethe momentum,
the exact rational fourth-frequency series is not summable. -/
theorem betheFourierWeight_not_summable
    (C k L : ℝ) (hC : 0 < C) (hL : 0 < L)
    (hk : 0 < k) (hkupper : k < Real.pi / L) :
    ¬ Summable (betheFourierWeight C k L) := by
  have hphase := bethe_positive_root_phase L k hL hk hkupper
  have hsin : 0 < Real.sin (k * L / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi hphase.1
    linarith [Real.pi_pos, hphase.2]
  have hJ : 0 < 2 * C * k * Real.sin (k * L / 2) / L := by positivity
  intro hsum
  have htail := (Summable.tendsto_atTop_zero hsum).eventually_lt_const
    (sq_pos_of_pos hJ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htail
  have hcontr := hN N (le_refl N)
  have hbound := betheFourierWeight_lower_bound C k L hL hk hkupper N
  linarith

/-- The exact physical Bethe equation has a solution whose associated
rational Fourier fourth-frequency series diverges, for all positive
couplings, periods and amplitudes. -/
theorem exists_betheFourierWeight_not_summable
    (L eps C : ℝ) (hL : 0 < L) (heps : 0 < eps) (hC : 0 < C) :
    ∃ k : ℝ, 0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      ¬ Summable (betheFourierWeight C k L) := by
  obtain ⟨k, hk, hkupper, hroot⟩ := bethe_positive_root_exists L eps hL heps
  exact ⟨k, hk, hkupper, hroot,
    betheFourierWeight_not_summable C k L hC hL hk hkupper⟩

end LLFP.A009Reuse
