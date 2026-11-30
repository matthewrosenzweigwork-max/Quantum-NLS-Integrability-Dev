import NlsGge.InfiniteVolume.Moments.ReferenceReservesGaussianCharges

/-! Actual Gaussian nonlinear remainder estimates. Absolute full charge and
quadratic integrability precede the signed interchange and the extensive bound.
No cutoff-removed normalizer is identified in this module. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Actual quadratic charge on the finite physical Fourier coordinates,
with its exact proper-complex expectation. -/
theorem gaussian_quadratic_charge_expectation (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hS : ∀ n : ℤ, 0 < S (physicalFrequency L n)) (N j : ℕ) :
    let D := fun z : ℤ → ℂ => ∑ n ∈ NlsGge.Pilot.symmetricModes N,
      physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2
    Integrable D (fourierCoordinateLaw S L) ∧
      (∫ z, D z ∂fourierCoordinateLaw S L) = L * wordSectorCoefficient S L N j 0 := by
  dsimp only
  have hi (n : ℤ) : Integrable (fun z : ℤ → ℂ =>
      physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2) (fourierCoordinateLaw S L) :=
    (NlsGge.Measure.integrable_countableComplexGaussian_sqNorm
    (fun n => S (physicalFrequency L n)) n).const_mul (physicalFrequency L n ^ (2 * j))
  refine ⟨integrable_finsetSum _ (fun n _ => hi n), ?_⟩
  rw [integral_finsetSum _ (fun n _ => hi n)]
  simp_rw [integral_const_mul,
    show ∀ n, (∫ z, ‖z n‖ ^ 2 ∂fourierCoordinateLaw S L) =
      1 / S (physicalFrequency L n) from fun n =>
        NlsGge.Measure.integral_countableComplexGaussian_sqNorm _ hS n]
  obtain ⟨P, _, _, _, _, _, hw, _, h2⟩ := chargePoly_exists S L N j hL hS
  rw [hw 0]
  simp only [Nat.mul_zero, zero_add, h2, mul_inv_cancel_left₀ hL.ne', div_eq_mul_inv, one_mul]

/-- The exact actual Gaussian expectation after subtracting the quadratic
charge. Integrability is proved before the subtraction and finite expansion. -/
theorem gaussian_nonlinear_charge_expectation (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hS : ∀ n : ℤ, 0 < S (physicalFrequency L n)) (N j : ℕ) :
    (∫ z, (periodCharge j L (fourierPartial L N z) -
      ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2) ∂fourierCoordinateLaw S L) =
      L * ∑ k ∈ Finset.Icc 1 j, wordSectorCoefficient S L N j k := by
  have hD := gaussian_quadratic_charge_expectation S L hL hS N j
  rw [integral_sub (integrable_gaussian_fourier_charge S L hL N j) hD.1,
    gaussian_fourier_charge_expectation S L hL hS N j, hD.2,
    Finset.sum_range_succ', mul_add, add_sub_cancel_right]
  congr 1
  symm
  rw [show Finset.Icc 1 j = Finset.Ico 1 (j + 1) by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]

/-- The actual full Gaussian nonlinear remainder has integrable absolute
hierarchy sum and signed expectation interchange, with an extensive mean bound.
Only the source coefficient majorant and S≥ηF are premises. C precedes the
symbol, L≥1 and N≥0. No convexity or held FP-03/06/12 input is assumed. -/
theorem gaussian_full_nonlinear_remainder_bound (p b B η : ℝ)
    (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℕ → ℝ,
      (∀ j, |σ j| ≤ B * factorialWeight p b j) →
      (∀ r, η * factorialSymbol p b r ≤ evenSeries σ r) →
      ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
      let Q := fun j z => periodCharge j L (fourierPartial L N z)
      let D := fun j (z : ℤ → ℂ) => ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2
      let V := fun z => ∑' j : ℕ, σ j * (Q j z - D j z)
      Integrable (fun z => ∑' j : ℕ, |σ j * (Q j z - D j z)|)
        (fourierCoordinateLaw (evenSeries σ) L) ∧
      Integrable V (fourierCoordinateLaw (evenSeries σ) L) ∧
      HasSum (fun j : ℕ => ∫ z, σ j * (Q j z - D j z)
        ∂fourierCoordinateLaw (evenSeries σ) L)
        (∫ z, V z ∂fourierCoordinateLaw (evenSeries σ) L) ∧
      |∫ z, V z ∂fourierCoordinateLaw (evenSeries σ) L| ≤ C * L := by
  obtain ⟨CQ, hCQ, hQbound⟩ := gaussian_partial_absolute_charge_bound p b B η hp hb hB hη
  obtain ⟨C, C₀, C₁, hC, _, _, _, hFP⟩ :=
    gaussian_nonlinear_expectation_summable p b B η hp hb hB hη
  refine ⟨C, hC, fun σ hc hS L hL N => ?_⟩
  dsimp only
  let μ := fourierCoordinateLaw (evenSeries σ) L
  let Q := fun j z => periodCharge j L (fourierPartial L N z)
  let D := fun j (z : ℤ → ℂ) => ∑ n ∈ NlsGge.Pilot.symmetricModes N,
    physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hpS (r : ℝ) : 0 < evenSeries σ r := sourceSymbol_pos hp hb hη hS r
  have hiQ (j : ℕ) : Integrable (Q j) μ := integrable_gaussian_fourier_charge _ L hL0 N j
  have hiD (j : ℕ) : Integrable (D j) μ :=
    (gaussian_quadratic_charge_expectation _ L hL0 (fun n => hpS _) N j).1
  have hDint (j : ℕ) : (∫ z, D j z ∂μ) = L * wordSectorCoefficient (evenSeries σ) L N j 0 :=
    (gaussian_quadratic_charge_expectation _ L hL0 (fun n => hpS _) N j).2
  have hbD (M : ℕ) : (∫ z, ∑ j ∈ Finset.range M, |σ j| * D j z ∂μ) ≤
      (B / η) * (NlsGge.Pilot.symmetricModes N).card := by
    rw [integral_finsetSum _ (fun j _ => (hiD j).const_mul _)]
    simp_rw [integral_const_mul, hDint]
    exact partial_absolute_quadratic_expectation_le (lt_trans zero_lt_two hp) hB.le hη σ hc hS L hL0 N M
  have hInter := remainder_interchange_of_absolute_charge_bounds μ σ Q D
    (fun j z => periodCharge_nonneg j L hL0.le _)
    (fun j z => Finset.sum_nonneg fun n _ => mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _))
    hiQ hiD ((B / η) * (NlsGge.Pilot.symmetricModes N).card + CQ * L)
    ((B / η) * (NlsGge.Pilot.symmetricModes N).card) (hQbound σ hc hS L hL N) hbD
  refine ⟨hInter.2.2.1, hInter.2.2.2.1, hInter.2.2.2.2, ?_⟩
  have hnon := (hFP σ hc hS L hL N).2.2.1
  let T := wordSectorCoefficient (evenSeries σ) L N
  have hterm (j : ℕ) : (∫ z, σ j * (Q j z - D j z) ∂μ) =
      L * (σ j * ∑ k ∈ Finset.Icc 1 j, T j k) := by
    rw [integral_const_mul, gaussian_nonlinear_charge_expectation _ L hL0 (fun n => hpS _) N j]
    ring
  have hbpart (M : ℕ) : |∑ j ∈ Finset.range M, ∫ z, σ j * (Q j z - D j z) ∂μ| ≤ C * L := by
    have ha (M : ℕ) : (∑ j ∈ Finset.range M, |σ j| * ∑ k ∈ Finset.Icc 1 j, |T j k|) ≤ C := by
      cases M with
      | zero => simpa only [Finset.range_zero, Finset.sum_empty] using hC.le
      | succ M =>
        rw [Finset.sum_range_succ']
        have hs := hnon.1.sum_le_tsum (Finset.range M) (fun n _ =>
          mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        simpa only [Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
          Finset.sum_empty, mul_zero, add_zero, T] using hs.trans hnon.2
    simp_rw [hterm]
    rw [← Finset.mul_sum, abs_mul, abs_of_pos hL0]
    calc L * |∑ j ∈ Finset.range M, σ j * ∑ k ∈ Finset.Icc 1 j, T j k| ≤
        L * ∑ j ∈ Finset.range M, |σ j| * ∑ k ∈ Finset.Icc 1 j, |T j k| := by
          apply mul_le_mul_of_nonneg_left _ hL0.le
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ C * L := by simpa only [mul_comm C L] using mul_le_mul_of_nonneg_left (ha M) hL0.le
  exact le_of_tendsto (hInter.2.2.2.2.tendsto_sum_nat.abs) (Eventually.of_forall hbpart)

/-- The full signed quadratic hierarchy sums to the SAME Gaussian quadratic
form, pointwise for every coordinate sequence. Only finitely many Fourier
modes occur, but no hierarchy truncation is made. -/
theorem gaussian_quadratic_hierarchy_hasSum {p b B : ℝ} (hp : 0 < p)
    (σ : ℕ → ℝ) (hc : ∀ j, |σ j| ≤ B * factorialWeight p b j)
    (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    HasSum (fun j : ℕ => σ j * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
      physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2)
      (∑ n ∈ NlsGge.Pilot.symmetricModes N,
        evenSeries σ (physicalFrequency L n) * ‖z n‖ ^ 2) := by
  have hs := hasSum_sum (s := NlsGge.Pilot.symmetricModes N) (fun n _ =>
    ((evenSeries_summable_of_bound hp hc (physicalFrequency L n)).hasSum.mul_right (‖z n‖ ^ 2)))
  simpa only [Finset.mul_sum, mul_assoc, evenSeries] using hs

/-- Almost everywhere the full charge-difference remainder is exactly the
full signed charge energy minus the reference Gaussian quadratic form.
Absolute charge summability is earned first from the actual Gaussian bound. -/
theorem gaussian_full_remainder_energy_identity (p b B η : ℝ)
    (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) (hη : 0 < η)
    (σ : ℕ → ℝ) (hc : ∀ j, |σ j| ≤ B * factorialWeight p b j)
    (hS : ∀ r, η * factorialSymbol p b r ≤ evenSeries σ r)
    (L : ℝ) (hL : 1 ≤ L) (N : ℕ) :
    ∀ᵐ z ∂fourierCoordinateLaw (evenSeries σ) L,
      Summable (fun j : ℕ => |σ j * (periodCharge j L (fourierPartial L N z) -
        ∑ n ∈ NlsGge.Pilot.symmetricModes N,
          physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2)|) ∧
      (∑' j : ℕ, σ j * (periodCharge j L (fourierPartial L N z) -
        ∑ n ∈ NlsGge.Pilot.symmetricModes N,
          physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2)) =
      (∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z)) -
        ∑ n ∈ NlsGge.Pilot.symmetricModes N,
          evenSeries σ (physicalFrequency L n) * ‖z n‖ ^ 2 := by
  obtain ⟨C, _, h⟩ := gaussian_full_absolute_charge_integrability p b B η hp hb hB hη
  filter_upwards [(h σ hc hS L hL N).2.2.1] with z hz
  have hsQ : Summable (fun j : ℕ => σ j * periodCharge j L (fourierPartial L N z)) := by
    apply Summable.of_abs
    exact hz.congr fun j => by
      rw [abs_mul, abs_of_nonneg (periodCharge_nonneg j L (lt_of_lt_of_le zero_lt_one hL).le _)]
  have hsD := gaussian_quadratic_hierarchy_hasSum (lt_trans zero_lt_two hp) σ hc L N z
  refine ⟨?_, ?_⟩
  · apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ (hsQ.abs.add hsD.summable.abs)
    intro j
    rw [mul_sub]
    exact abs_sub _ _
  simp_rw [mul_sub]
  rw [hsQ.tsum_sub hsD.summable, hsD.tsum_eq]

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
