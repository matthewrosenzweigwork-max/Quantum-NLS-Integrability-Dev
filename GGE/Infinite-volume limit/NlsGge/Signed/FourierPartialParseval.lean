import NlsGge.Signed.PeriodicGaussian

/-! R41 Parseval bridge: `∫₀ᴸ ‖∂ʲ(fourierPartial L N z)‖² = ∑_{|n|≤N} ξₙ^{2j} ‖zₙ‖²`.
No new hypothesis beyond `0 < L`. -/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic

theorem fourierPartial_parseval_iteratedDeriv (L : ℝ) (hL : 0 < L) (N j : ℕ) (z : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2 =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 := by
  classical
  have hs := smoothFourierCoefficients_parseval L hL (smoothIterated L (smoothPartial L hL N z) j)
  have hfun : (smoothIterated L (smoothPartial L hL N z) j).val.toFun =
      iteratedDeriv j (fourierPartial L N z) := rfl
  rw [hfun] at hs
  have hcoef : ∀ n : ℤ, ‖smoothFourierCoefficients L (smoothIterated L (smoothPartial L hL N z) j) n‖ ^ 2 =
      if n ∈ NlsGge.Pilot.symmetricModes N then physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 else 0 := by
    intro n
    rw [smoothFourierCoefficients_iterated L hL, smoothPartial_fourier, norm_mul, mul_pow, norm_pow,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs
    · rw [← pow_mul, mul_comm j 2, pow_mul, pow_mul, sq_abs]
    · simp
  have h2 : HasSum (fun n : ℤ => ‖smoothFourierCoefficients L
      (smoothIterated L (smoothPartial L hL N z) j) n‖ ^ 2)
      (∑ n ∈ NlsGge.Pilot.symmetricModes N, physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2) := by
    have h0 : HasSum (fun n : ℤ =>
        if n ∈ NlsGge.Pilot.symmetricModes N then physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 else 0)
        (∑ n ∈ NlsGge.Pilot.symmetricModes N,
          if n ∈ NlsGge.Pilot.symmetricModes N then physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    have hsum : (∑ n ∈ NlsGge.Pilot.symmetricModes N,
          if n ∈ NlsGge.Pilot.symmetricModes N then physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 else 0) =
        ∑ n ∈ NlsGge.Pilot.symmetricModes N, physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 :=
      Finset.sum_congr rfl fun n hn => by simp [hn]
    rw [hsum] at h0
    have := h0
    simpa only [hcoef] using this
  exact hs.unique h2
end NlsGge.Signed.Periodic
