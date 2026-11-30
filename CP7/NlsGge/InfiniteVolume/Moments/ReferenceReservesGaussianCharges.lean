import NlsGge.Signed.GaussianExpectationSummability
import NlsGge.Signed.GaussianWordBridge
import NlsGge.InfiniteVolume.Moments.ReferenceReservesGaussianInterchange

/-! Actual finite Fourier Gaussian charge integrability. The full nonnegative
absolute-charge sum is controlled before signed expectation interchange.
These supporting results do not identify a removed-cutoff normalizer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Each unmodified full charge of the actual Gaussian Fourier field is
integrable, before any hierarchy summation is performed. -/
theorem integrable_gaussian_fourier_charge (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (N j : ℕ) :
    Integrable (fun z => periodCharge j L (fourierPartial L N z))
      (fourierCoordinateLaw S L) := by
  have he (z : ℤ → ℂ) := JacobiWick.periodCharge_scaled_physical hL N j z 1
  simp only [Complex.ofReal_one, one_mul, one_pow] at he
  have hi := integrable_finsetSum Finset.univ
    (fun (w : Fin (2 * j) → Fin 3) _ => (JacobiWick.integrable_physWordIntegral S L N w).re)
  exact hi.congr (Eventually.of_forall fun z => (he z).symm)

/-- Exact sector expansion of the actual physical charge expectation. -/
theorem gaussian_fourier_charge_expectation (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hS : ∀ n : ℤ, 0 < S (physicalFrequency L n)) (N j : ℕ) :
    (∫ z, periodCharge j L (fourierPartial L N z) ∂fourierCoordinateLaw S L) =
      L * ∑ k ∈ Finset.range (j + 1), wordSectorCoefficient S L N j k := by
  have h := wordSector_sum_identity S L N j hL hS
  simp only [expectedScaledCharge, gaussianWordField, Complex.ofReal_one, one_mul] at h
  rw [h]
  exact (mul_inv_cancel_left₀ hL.ne' _).symm

/-- The finite partial absolute symbol is bounded by the SAME reference,
using only its coefficient upper bound and positive factorial lower bound. -/
theorem partial_absolute_symbol_le {p b B η : ℝ} (hp : 0 < p)
    (hB : 0 ≤ B) (hη : 0 < η) (σ : ℕ → ℝ)
    (hc : ∀ j, |σ j| ≤ B * factorialWeight p b j)
    (hS : ∀ r, η * factorialSymbol p b r ≤ evenSeries σ r)
    (M : ℕ) (r : ℝ) :
    (∑ j ∈ Finset.range M, |σ j| * r ^ (2 * j)) ≤ (B / η) * evenSeries σ r := by
  have hn (j : ℕ) : 0 ≤ factorialWeight p b j * r ^ (2 * j) :=
    mul_nonneg (factorialWeight_nonneg _ _ _) (by rw [pow_mul]; positivity)
  calc (∑ j ∈ Finset.range M, |σ j| * r ^ (2 * j)) ≤
      ∑ j ∈ Finset.range M, B * (factorialWeight p b j * r ^ (2 * j)) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (hc j) (by rw [pow_mul]; positivity : 0 ≤ r ^ (2 * j))
    _ = B * ∑ j ∈ Finset.range M, factorialWeight p b j * r ^ (2 * j) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ B * factorialSymbol p b r := mul_le_mul_of_nonneg_left
      ((factorialSymbol_summable hp b r).sum_le_tsum (Finset.range M) (fun j _ => hn j)) hB
    _ ≤ (B / η) * evenSeries σ r := by
      have h := mul_le_mul_of_nonneg_left (hS r) (div_nonneg hB hη.le)
      convert h using 1
      field_simp

/-- Uniform bound on the actual finite partial quadratic expectations.
The mode set is the literal symmetric Fourier cutoff, including zero. -/
theorem partial_absolute_quadratic_expectation_le {p b B η : ℝ} (hp : 0 < p)
    (hB : 0 ≤ B) (hη : 0 < η) (σ : ℕ → ℝ)
    (hc : ∀ j, |σ j| ≤ B * factorialWeight p b j)
    (hS : ∀ r, η * factorialSymbol p b r ≤ evenSeries σ r)
    (L : ℝ) (hL : 0 < L) (N M : ℕ) :
    (∑ j ∈ Finset.range M, |σ j| *
      (L * wordSectorCoefficient (evenSeries σ) L N j 0)) ≤
        (B / η) * (NlsGge.Pilot.symmetricModes N).card := by
  have hpS (r : ℝ) : 0 < evenSeries σ r := by
    have hf : (1 : ℝ) ≤ factorialSymbol p b r := by
      have ht := (factorialSymbol_summable hp b r).le_tsum 0 (fun j _ =>
        mul_nonneg (factorialWeight_nonneg p b j) (by rw [pow_mul]; positivity))
      simpa only [factorialWeight_zero, Nat.mul_zero, pow_zero, mul_one,
        factorialSymbol, evenSeries] using ht
    exact lt_of_lt_of_le (mul_pos hη (lt_of_lt_of_le zero_lt_one hf)) (hS r)
  have hz (j : ℕ) : L * wordSectorCoefficient (evenSeries σ) L N j 0 =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        physicalFrequency L n ^ (2 * j) / evenSeries σ (physicalFrequency L n) := by
    obtain ⟨P, _, _, _, _, _, hw, _, h2⟩ :=
      chargePoly_exists (evenSeries σ) L N j hL (fun n => hpS _)
    rw [hw 0]
    simpa only [Nat.mul_zero, zero_add, h2, mul_inv_cancel_left₀ hL.ne']
  simp_rw [hz, Finset.mul_sum, ← mul_div_assoc]
  rw [Finset.sum_comm]
  calc (∑ n ∈ NlsGge.Pilot.symmetricModes N,
      ∑ j ∈ Finset.range M, |σ j| * physicalFrequency L n ^ (2 * j) /
        evenSeries σ (physicalFrequency L n)) ≤
      ∑ _n ∈ NlsGge.Pilot.symmetricModes N, B / η := by
        apply Finset.sum_le_sum
        intro n _
        rw [← Finset.sum_div, div_le_iff₀ (hpS _)]
        exact partial_absolute_symbol_le hp hB hη σ hc hS M _
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform finite hierarchy bounds for actual full Gaussian charges; C is
chosen before the signed symbol, the period and both cutoffs. -/
theorem gaussian_partial_absolute_charge_bound (p b B η : ℝ)
    (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℕ → ℝ,
      (∀ j, |σ j| ≤ B * factorialWeight p b j) →
      (∀ r, η * factorialSymbol p b r ≤ evenSeries σ r) →
      ∀ L : ℝ, 1 ≤ L → ∀ N M : ℕ,
      (∫ z, ∑ j ∈ Finset.range M, |σ j| * periodCharge j L (fourierPartial L N z)
        ∂fourierCoordinateLaw (evenSeries σ) L) ≤
          (B / η) * (NlsGge.Pilot.symmetricModes N).card + C * L := by
  obtain ⟨C, C₀, C₁, hC, _, _, _, hFP⟩ :=
    gaussian_nonlinear_expectation_summable p b B η hp hb hB hη
  refine ⟨C, hC, fun σ hc hS L hL N M => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hpS (r : ℝ) : 0 < evenSeries σ r :=
    sourceSymbol_pos hp hb hη hS r
  have hnon := (hFP σ hc hS L hL N).2.2.1
  let T := wordSectorCoefficient (evenSeries σ) L N
  have hb (M : ℕ) :
      (∑ j ∈ Finset.range M, |σ j| * ∑ k ∈ Finset.Icc 1 j, |T j k|) ≤ C := by
    cases M with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using hC.le
    | succ M =>
      rw [Finset.sum_range_succ']
      have hs := hnon.1.sum_le_tsum (Finset.range M) (fun n _ =>
        mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      have h := hs.trans hnon.2
      simpa only [Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
        Finset.sum_empty, mul_zero, add_zero, T] using h
  have hsplit (j : ℕ) :
      (∫ z, periodCharge j L (fourierPartial L N z) ∂fourierCoordinateLaw (evenSeries σ) L) ≤
        L * T j 0 + L * ∑ k ∈ Finset.Icc 1 j, |T j k| := by
    rw [gaussian_fourier_charge_expectation _ L hL0 (fun n => hpS _) N j,
      Finset.sum_range_succ']
    have he : (∑ k ∈ Finset.range j, T j (k + 1)) = ∑ k ∈ Finset.Icc 1 j, T j k := by
      symm
      rw [show Finset.Icc 1 j = Finset.Ico 1 (j + 1) by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    rw [he, mul_add]
    have hmono := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.Icc 1 j) (fun k _ => le_abs_self (T j k))) hL0.le
    simpa only [T, add_comm] using add_le_add_right hmono (L * T j 0)
  rw [integral_finsetSum _ fun j _ => (integrable_gaussian_fourier_charge _ L hL0 N j).const_mul _]
  simp_rw [integral_const_mul]
  calc (∑ j ∈ Finset.range M, |σ j| *
      ∫ z, periodCharge j L (fourierPartial L N z) ∂fourierCoordinateLaw (evenSeries σ) L) ≤
      ∑ j ∈ Finset.range M, |σ j| *
        (L * T j 0 + L * ∑ k ∈ Finset.Icc 1 j, |T j k|) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsplit j) (abs_nonneg _)
    _ = (∑ j ∈ Finset.range M, |σ j| * (L * T j 0)) +
        L * ∑ j ∈ Finset.range M, |σ j| * ∑ k ∈ Finset.Icc 1 j, |T j k| := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ ≤ _ := add_le_add
      (partial_absolute_quadratic_expectation_le (lt_trans zero_lt_two hp) hB.le hη σ hc hS L hL0 N M)
      (by simpa only [mul_comm C L] using mul_le_mul_of_nonneg_left (hb M) hL0.le)

/-- Full extended absolute energy is finite under the actual Fourier Gaussian,
BEFORE the signed full-charge series is integrated. No held FP input is used. -/
theorem gaussian_full_absolute_charge_integrability (p b B η : ℝ)
    (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℕ → ℝ,
      (∀ j, |σ j| ≤ B * factorialWeight p b j) →
      (∀ r, η * factorialSymbol p b r ≤ evenSeries σ r) →
      ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
      (∫⁻ z, ∑' j : ℕ, ENNReal.ofReal
        (|σ j| * periodCharge j L (fourierPartial L N z))
        ∂fourierCoordinateLaw (evenSeries σ) L) ≤
          ENNReal.ofReal ((B / η) * (NlsGge.Pilot.symmetricModes N).card + C * L) ∧
      (∫⁻ z, ∑' j : ℕ, ENNReal.ofReal
        (|σ j| * periodCharge j L (fourierPartial L N z))
        ∂fourierCoordinateLaw (evenSeries σ) L) < ⊤ ∧
      (∀ᵐ z ∂fourierCoordinateLaw (evenSeries σ) L,
        Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z))) ∧
      Integrable (fun z => ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z))
        (fourierCoordinateLaw (evenSeries σ) L) ∧
      HasSum (fun j : ℕ => ∫ z, σ j * periodCharge j L (fourierPartial L N z)
        ∂fourierCoordinateLaw (evenSeries σ) L)
        (∫ z, ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z)
          ∂fourierCoordinateLaw (evenSeries σ) L) := by
  obtain ⟨C, hC, hbound⟩ := gaussian_partial_absolute_charge_bound p b B η hp hb hB hη
  refine ⟨C, hC, fun σ hc hS L hL N => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hn (j : ℕ) (z : ℤ → ℂ) : 0 ≤ periodCharge j L (fourierPartial L N z) :=
    periodCharge_nonneg j L hL0.le _
  have he (j : ℕ) (z : ℤ → ℂ) : ‖σ j * periodCharge j L (fourierPartial L N z)‖ =
      |σ j| * periodCharge j L (fourierPartial L N z) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn j z)]
  have h := absolute_series_of_partial_integral_bounds
    (fourierCoordinateLaw (evenSeries σ) L)
    (fun j z => σ j * periodCharge j L (fourierPartial L N z))
    (fun j => (integrable_gaussian_fourier_charge _ L hL0 N j).const_mul _)
    ((B / η) * (NlsGge.Pilot.symmetricModes N).card + C * L)
    (by simpa only [he] using hbound σ hc hS L hL N)
  simpa only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hn _ _), he] using h

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
