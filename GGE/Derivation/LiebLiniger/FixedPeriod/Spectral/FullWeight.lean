import NlsGge.Weights.SecondDerivative

/-!
Full scalar hierarchy for the fixed-period Lieb–Liniger source, LLFP-S4-001.
The imported coefficient is exactly c j / (j!)^4; no cutoff is introduced.
-/
set_option autoImplicit false

noncomputable section

namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights

variable {c : ℕ → ℝ}

/-- The full weight and its first two differentiated series converge uniformly
on each real compact interval. -/
theorem fullWeight_series_uniform (b : CoefficientBounds c) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun N : ℕ => fun r : ℝ => ∑ j ∈ Finset.range N, weightTerm c r j)
      (weight c) Filter.atTop (Set.Icc (-R) R) ∧
    TendstoUniformlyOn
      (fun N : ℕ => fun r : ℝ => ∑ j ∈ Finset.range N, weightTermDerivative c r j)
      (fun r => ∑' j, weightTermDerivative c r j)
      Filter.atTop (Set.Icc (-R) R) ∧
    TendstoUniformlyOn
      (fun N : ℕ => fun r : ℝ => ∑ j ∈ Finset.range N, weightTermSecondDerivative c r j)
      (fun r => ∑' j, weightTermSecondDerivative c r j)
      Filter.atTop (Set.Icc (-R) R) := by
  refine ⟨weightSeries_tendstoUniformlyOn b.lower b.upper c b.lower_pos b.lower_le
    b.le_upper R hR, ?_, ?_⟩
  · apply tendstoUniformlyOn_tsum_nat
      (complexWeightDerivative_majorant_summable b.lower b.upper c
        b.lower_pos b.lower_le b.le_upper (max 1 R))
    intro j r hr
    have hrR : ‖(r : ℂ)‖ ≤ max 1 R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr ⟨hr.1, hr.2⟩).trans (le_max_right _ _)
    simpa only [complexWeightTermDerivative_ofReal, Complex.norm_real] using
      complexWeightTermDerivative_norm_le b.lower c b.lower_pos b.lower_le
        (max 1 R) (le_max_left _ _) (r : ℂ) hrR j
  · apply tendstoUniformlyOn_tsum_nat
      (complexWeightSecondDerivative_majorant_summable b.lower b.upper c
        b.lower_pos b.lower_le b.le_upper (max 1 R))
    intro j r hr
    have hrR : ‖(r : ℂ)‖ ≤ max 1 R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr ⟨hr.1, hr.2⟩).trans (le_max_right _ _)
    simpa only [complexWeightTermSecondDerivative_ofReal, Complex.norm_real] using
      complexWeightTermSecondDerivative_norm_le b.lower c b.lower_pos b.lower_le
        (max 1 R) (le_max_left _ _) (r : ℂ) hrR j

/-- Both derivatives are the sums of the differentiated full series. -/
theorem fullWeight_derivative_sums (b : CoefficientBounds c) (r : ℝ) :
    deriv (weight c) r = ∑' j, weightTermDerivative c r j ∧
    deriv (deriv (weight c)) r = ∑' j, weightTermSecondDerivative c r j := by
  exact ⟨(weight_hasDerivAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper r).deriv,
    (weight_deriv_hasDerivAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper r).deriv⟩

/-- Analyticity of the inherited entire series implies real C² regularity. -/
theorem fullWeight_contDiff (b : CoefficientBounds c) : ContDiff ℝ 2 (weight c) := by
  have hc : ContDiff ℂ 2 (complexWeight c) := by
    apply AnalyticOnNhd.contDiff
    intro z hz
    exact complexWeight_analyticAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper z
  have heq : (fun r : ℝ => (complexWeight c (r : ℂ)).re) = weight c := by
    funext r
    rw [complexWeight_ofReal b.lower b.upper c b.lower_pos b.lower_le b.le_upper r,
      Complex.ofReal_re]
  rw [← heq]
  exact hc.real_of_complex

lemma fullWeight_secondTerm_nonneg (b : CoefficientBounds c) (r : ℝ) (j : ℕ) :
    0 ≤ weightTermSecondDerivative c r j := by
  cases j with
  | zero =>
    simp only [weightTermSecondDerivative, Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul]
    exact le_rfl
  | succ j =>
    have hp : 0 ≤ r ^ (2 * (j + 1) - 2) := by
      rw [show 2 * (j + 1) - 2 = 2 * j by omega, pow_mul]
      positivity
    exact mul_nonneg
      (mul_nonneg (mul_nonneg
        (coefficient_pos b.lower c b.lower_pos b.lower_le (j + 1)).le
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hp

/-- Convexity uses the genuine second differentiated series, whose terms
are nonnegative also at r = 0. -/
theorem fullWeight_convex (b : CoefficientBounds c) : ConvexOn ℝ Set.univ (weight c) := by
  apply convexOn_univ_of_deriv2_nonneg
    (fun r => (weight_hasDerivAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper r).differentiableAt)
    (fun r => (weight_deriv_hasDerivAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper r).differentiableAt)
  intro r
  change 0 ≤ deriv (deriv (weight c)) r
  rw [(fullWeight_derivative_sums b r).2]
  exact tsum_nonneg (fullWeight_secondTerm_nonneg b r)

/-- Exact regularity, symmetry, strict positivity and convexity of the
unchanged complete source weight. -/
theorem fullWeight_regular (b : CoefficientBounds c) :
    ContDiff ℝ 2 (weight c) ∧ Function.Even (weight c) ∧
      (∀ r, 0 < weight c r) ∧ ConvexOn ℝ Set.univ (weight c) := by
  exact ⟨fullWeight_contDiff b, fun r => weight_even c r,
    weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper,
    fullWeight_convex b⟩

/-- The explicit upper bound in LLFP-S4-005. -/
theorem fullWeight_upper (b : CoefficientBounds c) (r : ℝ) :
    weight c r ≤ b.upper * Real.exp (4 * Real.sqrt |r|) :=
  weight_upper b.lower b.upper c b.lower_pos b.lower_le b.le_upper r

/-- Retaining one monomial controls each integer polynomial weight. -/
theorem fullWeight_nat_polynomial_domination (b : CoefficientBounds c) (k : ℕ) (r : ℝ) :
    (1 + r ^ 2) ^ k ≤
      (2 : ℝ) ^ (k - 1) * (b.lower⁻¹ + (b.lower / (Nat.factorial k : ℝ) ^ 4)⁻¹) * weight c r := by
  have hl := b.lower_pos
  have hc : 0 < b.lower / (Nat.factorial k : ℝ) ^ 4 := by positivity
  have ht : coefficient c k * r ^ (2 * k) ≤ weight c r :=
    (weightTerm_summable b.lower b.upper c b.lower_pos b.lower_le b.le_upper r).le_tsum k
      (fun j hj => weightTerm_nonneg b.lower c b.lower_pos b.lower_le r j)
  have hcoef : b.lower / (Nat.factorial k : ℝ) ^ 4 ≤ coefficient c k :=
    div_le_div_of_nonneg_right (b.lower_le k) (by positivity)
  have hterm : b.lower / (Nat.factorial k : ℝ) ^ 4 * r ^ (2 * k) ≤ weight c r :=
    (mul_le_mul_of_nonneg_right hcoef (by rw [pow_mul]; positivity)).trans ht
  have hp : r ^ (2 * k) ≤ weight c r / (b.lower / (Nat.factorial k : ℝ) ^ 4) := by
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm] using hterm
  have h0 : (1 : ℝ) ≤ weight c r / b.lower := by
    apply (le_div_iff₀ b.lower_pos).2
    simpa only [one_mul] using
      weight_lower b.lower b.upper c b.lower_pos b.lower_le b.le_upper r
  calc
    (1 + r ^ 2) ^ k ≤ (2 : ℝ) ^ (k - 1) * (1 + r ^ (2 * k)) := by
      simpa only [one_pow, ← pow_mul] using
        add_pow_le (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg r) k
    _ ≤ (2 : ℝ) ^ (k - 1) *
        (weight c r / b.lower + weight c r / (b.lower / (Nat.factorial k : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left (add_le_add h0 hp) (by positivity)
    _ = _ := by ring

/-- Domination of every real polynomial power, with its constant chosen
independently of the argument. -/
theorem fullWeight_polynomial_domination (b : CoefficientBounds c) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, (1 + r ^ 2) ^ s ≤ C * weight c r := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  refine ⟨(2 : ℝ) ^ (k - 1) * (b.lower⁻¹ + (b.lower / (Nat.factorial k : ℝ) ^ 4)⁻¹), ?_, ?_⟩
  · have hl := b.lower_pos
    positivity
  · intro r
    calc
      (1 + r ^ 2) ^ s ≤ (1 + r ^ 2) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg r]) hk
      _ = (1 + r ^ 2) ^ k := Real.rpow_natCast _ _
      _ ≤ _ := fullWeight_nat_polynomial_domination b k r

/-- An arbitrary positive fixed lattice spacing retains the integrable
quadratic reciprocal majorant. -/
lemma summable_reciprocal_quadratic_lattice (A : ℝ) (hA : 0 < A) :
    Summable (fun m : ℤ => 1 / (1 + (A * (m : ℝ)) ^ 2)) := by
  have hs : Summable (fun m : ℤ => 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  apply (hs.mul_left (A ^ 2)⁻¹).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hAmpos : 0 < (A * (m : ℝ)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hA.ne' hm0)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + (A * (m : ℝ)) ^ 2))]
  calc
    1 / (1 + (A * (m : ℝ)) ^ 2) ≤ 1 / (A * (m : ℝ)) ^ 2 := by
      exact one_div_le_one_div_of_le hAmpos (by linarith)
    _ = (A ^ 2)⁻¹ * (1 / (m : ℝ) ^ 2) := by
      simp only [mul_pow, one_div, mul_inv_rev]
      ring

/-- Exact reciprocal polynomial summability at any fixed positive period.
No upper cutoff or coefficient restriction is added. -/
theorem weight_polynomial_reciprocal_summable (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (s : ℝ) :
    Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s /
      weight c (2 * Real.pi * (m : ℝ) / L)) := by
  obtain ⟨C, _hC, hdom⟩ := fullWeight_polynomial_domination b (s + 1)
  have hA : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  have hs := (summable_reciprocal_quadratic_lattice (2 * Real.pi / L) hA).mul_left C
  apply hs.of_nonneg_of_le
    (fun m => div_nonneg (Real.rpow_nonneg (by positivity) _)
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le)
  intro m
  let r : ℝ := 2 * Real.pi * (m : ℝ) / L
  have hW : 0 < weight c r := weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper r
  have hx : 0 < 1 + r ^ 2 := by positivity
  have hmul : (1 + r ^ 2) ^ s * (1 + r ^ 2) ≤ C * weight c r := by
    simpa only [Real.rpow_add hx, Real.rpow_one] using hdom r
  change (1 + r ^ 2) ^ s / weight c r ≤ C * (1 / (1 + ((2 * Real.pi / L) * (m : ℝ)) ^ 2))
  have hfreq : ((2 * Real.pi / L) * (m : ℝ)) = r := by dsimp [r]; ring
  rw [hfreq, mul_one_div]
  exact (div_le_div_iff₀ hW hx).2 hmul

/-- The Japanese-bracket factor in admissibility costs at most one
quadratic polynomial in the physical lattice frequency. -/
lemma admissibility_denominator_bound (A : ℝ) (hA : 0 < A) (m : ℤ) :
    (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤
      (1 + A⁻¹ ^ 2) * (1 + (A * (m : ℝ)) ^ 2) := by
  have hb : 1 ≤ Real.sqrt (1 + (m : ℝ) ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (m : ℝ)])
  calc
    (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    _ = 1 + (m : ℝ) ^ 2 := by
      rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
    _ = 1 + A⁻¹ ^ 2 * (A * (m : ℝ)) ^ 2 := by
      field_simp [hA.ne']
      <;> ring
    _ ≤ (1 + A⁻¹ ^ 2) + (1 + A⁻¹ ^ 2) * (A * (m : ℝ)) ^ 2 :=
      add_le_add (le_add_of_nonneg_right (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _))
    _ = (1 + A⁻¹ ^ 2) * (1 + (A * (m : ℝ)) ^ 2) := by ring

/-- Source admissibility implies every polynomial action moment. For a
nonnegative summand, `Summable` is exactly finiteness of its nonnegative sum;
no value is assigned by a divergent totalized real `tsum` in this statement. -/
theorem admissible_polynomial_moments (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) (hEnonneg : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) (s : ℝ) :
    Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m) := by
  obtain ⟨C, _hC, hdom⟩ := fullWeight_polynomial_domination b (s + 1)
  let A : ℝ := 2 * Real.pi / L
  let K : ℝ := 1 + A⁻¹ ^ 2
  have hA : 0 < A := div_pos (by positivity) hL
  have hK : 0 < K := by dsimp [K]; positivity
  apply (hE.mul_left (K * C)).of_nonneg_of_le
    (fun m => mul_nonneg (Real.rpow_nonneg (by positivity) s) (hEnonneg m))
  intro m
  let r : ℝ := 2 * Real.pi * (m : ℝ) / L
  let D : ℝ := (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hx : 0 < 1 + r ^ 2 := by positivity
  have hfreq : A * (m : ℝ) = r := by dsimp [A, r]; ring
  have hden : D ≤ K * (1 + r ^ 2) := by
    simpa only [D, K, hfreq] using admissibility_denominator_bound A hA m
  have hpoly : D * (1 + r ^ 2) ^ s ≤ (K * C) * weight c r := by
    calc
      D * (1 + r ^ 2) ^ s ≤ (K * (1 + r ^ 2)) * (1 + r ^ 2) ^ s :=
        mul_le_mul_of_nonneg_right hden (Real.rpow_nonneg hx.le _)
      _ = K * (1 + r ^ 2) ^ (s + 1) := by
        rw [Real.rpow_add hx, Real.rpow_one]
        ring
      _ ≤ K * (C * weight c r) := mul_le_mul_of_nonneg_left (hdom r) hK.le
      _ = _ := by ring
  change (1 + r ^ 2) ^ s * E m ≤ (K * C) * (weight c r * E m / D)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hD).2
  convert mul_le_mul_of_nonneg_right hpoly (hEnonneg m) using 1 <;> ring

/-- The two action sums singled out in the source are finite. -/
theorem admissible_mass_energy_summable (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) (hEnonneg : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) :
    Summable E ∧ Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m) := by
  constructor
  · simpa only [Real.rpow_zero, one_mul] using
      admissible_polynomial_moments b L hL E hEnonneg hE 0
  · have hs := admissible_polynomial_moments b L hL E hEnonneg hE 1
    simp only [Real.rpow_one] at hs
    apply hs.of_nonneg_of_le
      (fun m => mul_nonneg (sq_nonneg _) (hEnonneg m))
    intro m
    exact mul_le_mul_of_nonneg_right (by linarith :
      (2 * Real.pi * (m : ℝ) / L) ^ 2 ≤ 1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) (hEnonneg m)

end LiebLiniger.FixedPeriod.Spectral
