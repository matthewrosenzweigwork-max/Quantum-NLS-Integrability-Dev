import NlsGge.InfiniteVolume.Moments.ReferenceReservesGaussianCharges
import NlsGge.InfiniteVolume.Moments.ReferenceReservesGaussianRemainder

/-!
# FP-12 rev2, clauses (i)-(ii) (genuine absolute-charge integrability BEFORE the signed interchange)

Assembly from `GaussianExpectationSummability` (FP-18, proved) through the actual-Gaussian charge bounds of
`InfiniteVolume.Moments.ReferenceReserves*`:
* `extensive_absolute_energy_integrable`: a.e. summability, Gaussian integrability and the bound
  `E ∑'_j |s_j| Q_{2j,L}(P_N U) ≤ (B_S/η)(2N+1) + C L` of the nonnegative absolute energy;
* `extensive_absolute_quadratic_integrable`: the same for the absolute quadratic part
  (coefficient form `D_j(z) = ∑_{|n|≤N} ξ_n^{2j}|z_n|²`), expectation `≤ (B_S/η)(2N+1)`.
Pointwise (every `z`) summability, which is the FP-02 plane theorem, is NOT used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace NlsGge.Signed.Periodic

open NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.Moments.ReferenceReserves

theorem card_symmetricModes (N : ℕ) : (NlsGge.Pilot.symmetricModes N).card = 2 * N + 1 := by
  unfold NlsGge.Pilot.symmetricModes
  rw [Int.card_Icc]; omega

set_option maxHeartbeats 1000000 in
/-- Clause (i): the nonnegative absolute energy of the finite Fourier Gaussian field. -/
theorem extensive_absolute_energy_integrable (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r) →
      ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
        (∀ᵐ z ∂(fourierCoordinateLaw (evenSeries σ) L),
          Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z))) ∧
        Integrable (fun z => ∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
          (fourierCoordinateLaw (evenSeries σ) L) ∧
        ∫ z, (∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
            ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) + C * L := by
  obtain ⟨C, hC, hbound⟩ := gaussian_partial_absolute_charge_bound p b B_S η hp hb hB hη
  refine ⟨C, hC, fun σ hc hS L hL N => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  set μ := fourierCoordinateLaw (evenSeries σ) L with hμ
  set Bd : ℝ := (B_S / η) * (2 * N + 1) + C * L with hBd
  set F : ℕ → (ℤ → ℂ) → ℝ := fun j z => |σ j| * periodCharge j L (fourierPartial L N z) with hF
  have hi : ∀ j, Integrable (F j) μ := fun j =>
    (integrable_gaussian_fourier_charge _ L hL0 N j).const_mul _
  have hn : ∀ j z, 0 ≤ F j z := fun j z =>
    mul_nonneg (abs_nonneg _) (NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL0.le _)
  have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range M, ∫ z, ‖F j z‖ ∂μ ≤ Bd := by
    intro M
    have h1 := hbound σ hc hS L hL N M
    rw [card_symmetricModes] at h1
    have h2 : (∑ j ∈ Finset.range M, ∫ z, ‖F j z‖ ∂μ) =
        ∫ z, ∑ j ∈ Finset.range M, F j z ∂μ := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact integral_congr_ae (Eventually.of_forall fun z => Real.norm_of_nonneg (hn j z))
    rw [h2]
    simpa only [hF, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h1
  have hsn : Summable (fun j => ∫ z, ‖F j z‖ ∂μ) :=
    summable_of_sum_range_le (fun j => integral_nonneg (fun z => norm_nonneg _)) hpart
  obtain ⟨-, hae, hint, hsum⟩ := integrable_series_of_summable_norm_integrals μ F hi hsn
  refine ⟨?_, hint, ?_⟩
  · filter_upwards [hae] with z hz
    exact hz.congr fun j => Real.norm_of_nonneg (hn j z)
  · rw [← hsum.tsum_eq]
    refine Real.tsum_le_of_sum_range_le (fun j => integral_nonneg (hn j)) fun M => ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hpart M)
    exact integral_congr_ae (Eventually.of_forall fun z => (Real.norm_of_nonneg (hn j z)).symm)

/-- Clause (ii) (coefficient form of the quadratic part). -/
theorem extensive_absolute_quadratic_integrable (p b B_S η : ℝ) (hp : 2 < p) (hB : 0 < B_S)
    (hη : 0 < η) :
    ∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r) →
      ∀ L : ℝ, 0 < L → ∀ N : ℕ,
        (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
          physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2)) ∧
        Integrable (fun z : ℤ → ℂ => ∑' j : ℕ, |σ j| * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
          physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2) (fourierCoordinateLaw (evenSeries σ) L) ∧
        ∫ z, (∑' j : ℕ, |σ j| * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
          physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2) ∂(fourierCoordinateLaw (evenSeries σ) L) ≤
            (B_S / η) * (2 * N + 1) := by
  intro σ hc hS L hL N
  have hp0 : 0 < p := by linarith
  have hpS : ∀ r : ℝ, 0 < evenSeries σ r := fun r => by
    have hf : (1 : ℝ) ≤ factorialSymbol p b r := factorialSymbol_one_le (b := b) hp0 r
    exact lt_of_lt_of_le (mul_pos hη (lt_of_lt_of_le zero_lt_one hf)) (hS r)
  set A : ℝ → ℝ := fun r => ∑' j : ℕ, |σ j| * r ^ (2 * j) with hA
  have hsumA : ∀ r : ℝ, Summable (fun j : ℕ => |σ j| * r ^ (2 * j)) := by
    intro r
    have := summable_abs_mul_pow_of_bound (B := B_S) hp0 σ hc r
    refine this.congr fun j => ?_
    rw [pow_mul, pow_mul, sq_abs]
  have hAle : ∀ r : ℝ, A r ≤ (B_S / η) * evenSeries σ r := fun r =>
    Real.tsum_le_of_sum_range_le (fun j => mul_nonneg (abs_nonneg _) (by rw [pow_mul]; positivity))
      (fun M => partial_absolute_symbol_le hp0 hB.le hη σ hc hS M r)
  have hA0 : ∀ r : ℝ, 0 ≤ A r := fun r =>
    tsum_nonneg fun j => mul_nonneg (abs_nonneg _) (by rw [pow_mul]; positivity)
  have hpt : ∀ z : ℤ → ℂ, HasSum (fun j : ℕ => |σ j| * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2)
      (∑ n ∈ NlsGge.Pilot.symmetricModes N, A (physicalFrequency L n) * ‖z n‖ ^ 2) := by
    intro z
    have hs := hasSum_sum (s := NlsGge.Pilot.symmetricModes N) (fun n _ =>
      ((hsumA (physicalFrequency L n)).hasSum.mul_right (‖z n‖ ^ 2)))
    simpa only [Finset.mul_sum, mul_assoc] using hs
  refine ⟨fun z => (hpt z).summable, ?_, ?_⟩
  · have hi : ∀ n : ℤ, Integrable (fun z : ℤ → ℂ => A (physicalFrequency L n) * ‖z n‖ ^ 2)
        (fourierCoordinateLaw (evenSeries σ) L) := fun n =>
      (NlsGge.Measure.integrable_countableComplexGaussian_sqNorm
        (fun n => evenSeries σ (physicalFrequency L n)) n).const_mul _
    have := integrable_finsetSum (NlsGge.Pilot.symmetricModes N) (fun n _ => hi n)
    exact this.congr (Eventually.of_forall fun z => (hpt z).tsum_eq.symm)
  · have hi : ∀ n : ℤ, Integrable (fun z : ℤ → ℂ => A (physicalFrequency L n) * ‖z n‖ ^ 2)
        (fourierCoordinateLaw (evenSeries σ) L) := fun n =>
      (NlsGge.Measure.integrable_countableComplexGaussian_sqNorm
        (fun n => evenSeries σ (physicalFrequency L n)) n).const_mul _
    rw [integral_congr_ae (Eventually.of_forall fun z => (hpt z).tsum_eq),
      integral_finsetSum _ (fun n _ => hi n)]
    simp_rw [integral_const_mul,
      show ∀ n, (∫ z, ‖z n‖ ^ 2 ∂fourierCoordinateLaw (evenSeries σ) L) =
        1 / evenSeries σ (physicalFrequency L n) from fun n =>
          NlsGge.Measure.integral_countableComplexGaussian_sqNorm _
            (fun n => hpS (physicalFrequency L n)) n]
    calc ∑ n ∈ NlsGge.Pilot.symmetricModes N, A (physicalFrequency L n) *
          (1 / evenSeries σ (physicalFrequency L n))
        ≤ ∑ n ∈ NlsGge.Pilot.symmetricModes N, B_S / η := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [mul_one_div, div_le_iff₀ (hpS _)]
          exact hAle _
      _ = (B_S / η) * (2 * N + 1) := by
          rw [Finset.sum_const, card_symmetricModes, nsmul_eq_mul]
          push_cast; ring

end NlsGge.Signed.Periodic
