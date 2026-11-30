import NlsGge.Signed.FourierPartialParseval

/-! R42: the literal quadratic part of FP-12's `nonlinearRemainderV` in Fourier coordinates:
`∑'_j σ_j ∫₀ᴸ ‖∂ʲ P_N u‖² = ∑_{|n|≤N} S(ξ_n) ‖z_n‖²` with `S = evenSeries σ`. -/
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace NlsGge.Signed.Periodic

/-- Termwise form: each `j` contributes `σ_j ∑_n ξ_n^{2j}‖z_n‖²`. -/
theorem quadraticPart_term (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N j : ℕ) (z : ℤ → ℂ) :
    σ j * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2 =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, (σ j * physicalFrequency L n ^ (2 * j)) * ‖z n‖ ^ 2 := by
  rw [fourierPartial_parseval_iteratedDeriv L hL N j z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- The quadratic part of `V`: `∑'_j σ_j ∫₀ᴸ‖∂ʲP_N u‖² = ∑_{|n|≤N} (∑'_j σ_j ξ_n^{2j}) ‖z_n‖²`,
valid whenever the symbol series `S(ξ_n)=∑_j σ_j ξ_n^{2j}` converges at each retained mode
(the series is then summable in `j`; the hypothesis is the one the source uses to define `S`). -/
theorem quadraticPart_tsum (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℤ → ℂ)
    (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N,
      Summable (fun j : ℕ => σ j * physicalFrequency L n ^ (2 * j))) :
    Summable (fun j : ℕ => σ j * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2) ∧
    ∑' j : ℕ, σ j * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2 =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        (∑' j : ℕ, σ j * physicalFrequency L n ^ (2 * j)) * ‖z n‖ ^ 2 := by
  simp only [quadraticPart_term σ L hL N _ z]
  have hs : ∀ n ∈ NlsGge.Pilot.symmetricModes N, Summable (fun j : ℕ =>
      (σ j * physicalFrequency L n ^ (2 * j)) * ‖z n‖ ^ 2) := fun n hn => (hS n hn).mul_right _
  refine ⟨summable_sum hs, ?_⟩
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun n _ => tsum_mul_right

end NlsGge.Signed.Periodic
