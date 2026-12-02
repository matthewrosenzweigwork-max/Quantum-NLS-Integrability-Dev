import LiebLiniger.FixedPeriod.Spectral.LogWeightComparison
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi

/-!
Unconditional scalar leaves for LLFP-S4-007--010. These estimates concern the
actual full source series at arbitrary real arguments. They assume no root
localization or unfinished Bethe estimate, and therefore do not themselves
close the root-specific nodes while S1-022/030 remain open.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights

variable {c : ℕ → ℝ}

lemma exp_increment_bound (s : ℝ) :
    |Real.exp s - 1| ≤ Real.exp |s| * |s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Set.Icc (-|s|) |s|)
    (fun t ht => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht.2)
    (convex_Icc (-|s|) |s|)
    (show (0 : ℝ) ∈ Set.Icc (-|s|) |s| from ⟨neg_nonpos.mpr (abs_nonneg s), abs_nonneg s⟩)
    (show s ∈ Set.Icc (-|s|) |s| from ⟨neg_abs_le s, le_abs_self s⟩)
  simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero] using h

/-- A scalar comparison with no assumed displacement estimate. Root
localization can later be inserted directly into its right side. -/
theorem log_weight_reciprocal_distance (b : CoefficientBounds c) (x y : ℝ) (hy : y ≠ 0) :
    |Real.log (weight c x) - Real.log (weight c y)| ≤
      (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) * |x - y| / Real.sqrt |y| := by
  have hsy : 0 < Real.sqrt |y| := Real.sqrt_pos.mpr (abs_pos.mpr hy)
  have hsx : 0 ≤ Real.sqrt |x| := Real.sqrt_nonneg _
  have hsy0 : 0 ≤ Real.sqrt |y| := hsy.le
  have hfactor : |Real.sqrt (|x|) - Real.sqrt (|y|)| *
      (Real.sqrt |x| + Real.sqrt |y|) = |(|x|) - (|y|)| := by
    calc
      |Real.sqrt (|x|) - Real.sqrt (|y|)| * (Real.sqrt |x| + Real.sqrt |y|) =
          |Real.sqrt (|x|) - Real.sqrt (|y|)| * |Real.sqrt (|x|) + Real.sqrt (|y|)| := by
        rw [abs_of_nonneg (add_nonneg hsx hsy0)]
      _ = |(Real.sqrt |x| - Real.sqrt |y|) * (Real.sqrt |x| + Real.sqrt |y|)| :=
        (abs_mul _ _).symm
      _ = |(|x|) - (|y|)| := by
        congr 1
        nlinarith [Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y)]
  have hsqrt : |Real.sqrt (|x|) - Real.sqrt (|y|)| ≤ |x - y| / Real.sqrt |y| := by
    apply (le_div_iff₀ hsy).2
    calc
      |Real.sqrt (|x|) - Real.sqrt (|y|)| * Real.sqrt |y| ≤
          |Real.sqrt (|x|) - Real.sqrt (|y|)| * (Real.sqrt |x| + Real.sqrt |y|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsx) (abs_nonneg _)
      _ = |(|x|) - (|y|)| := hfactor
      _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  have hD : 0 ≤ 2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ)) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (div_nonneg
        (b.lower_pos.trans_le b.lower_le_upper).le b.lower_pos.le) _))
  calc
    |Real.log (weight c x) - Real.log (weight c y)| ≤
        (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) *
          |Real.sqrt (|x|) - Real.sqrt (|y|)| := (log_weight_global_comparison b x y).1
    _ ≤ (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) *
          (|x - y| / Real.sqrt |y|) := mul_le_mul_of_nonneg_left hsqrt hD
    _ = _ := by ring

/-- Exact exponentiation of a logarithmic difference for the positive full
weight. All logarithms and inverse factors have nonzero arguments. -/
lemma fullWeight_difference_identity (b : CoefficientBounds c) (x y : ℝ) :
    weight c x - weight c y = weight c y *
      (Real.exp (Real.log (weight c x) - Real.log (weight c y)) - 1) := by
  have hx := weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper x
  have hy := weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper y
  rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  field_simp [hy.ne']

/-- The exact scalar difference estimate used after global and local root
bounds are proved. It retains the original full weight at both arguments. -/
theorem fullWeight_difference_log_bound (b : CoefficientBounds c) (x y : ℝ) :
    |weight c x - weight c y| ≤ weight c y *
      (Real.exp |Real.log (weight c x) - Real.log (weight c y)| *
        |Real.log (weight c x) - Real.log (weight c y)|) := by
  rw [fullWeight_difference_identity b x y, abs_mul,
    abs_of_pos (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper y)]
  exact mul_le_mul_of_nonneg_left (exp_increment_bound _)
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper y).le

/-- An unconditional modulus for full-weight translations, including zero
and sign-changing segments. -/
theorem fullWeight_difference_distance_bound (b : CoefficientBounds c) (x y : ℝ) :
    |weight c x - weight c y| ≤ weight c y *
      (Real.exp ((2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) * Real.sqrt |x - y|) *
        ((2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) * Real.sqrt |x - y|)) := by
  apply (fullWeight_difference_log_bound b x y).trans
  apply mul_le_mul_of_nonneg_left _
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper y).le
  exact mul_le_mul (Real.exp_le_exp.mpr (log_weight_holder b x y))
    (log_weight_holder b x y) (abs_nonneg _) (Real.exp_pos _).le

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The literal source law: independent exponential actions of rates W(ξₘ).
The coefficient bounds ensure every factor is a probability measure. -/
def fullWeightActionLaw (b : CoefficientBounds c) (L : ℝ) : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun m : ℤ => expMeasure (weight c (2 * Real.pi * (m : ℝ) / L)))

instance fullWeightActionLaw_probability (b : CoefficientBounds c) (L : ℝ) :
    IsProbabilityMeasure (fullWeightActionLaw b L) := by
  letI (m : ℤ) : IsProbabilityMeasure
      (expMeasure (weight c (2 * Real.pi * (m : ℝ) / L))) :=
    isProbabilityMeasure_expMeasure
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)
  unfold fullWeightActionLaw
  infer_instance

lemma fullWeightActionLaw_map_eval (b : CoefficientBounds c) (L : ℝ) (m : ℤ) :
    (fullWeightActionLaw b L).map (fun E : ℤ → ℝ => E m) =
      expMeasure (weight c (2 * Real.pi * (m : ℝ) / L)) := by
  letI (n : ℤ) : IsProbabilityMeasure
      (expMeasure (weight c (2 * Real.pi * (n : ℝ) / L))) :=
    isProbabilityMeasure_expMeasure
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)
  exact Measure.infinitePi_map_eval _ m

/-- Multiplication by the normalized action turns the exponential density
into the gamma density of shape two, whose integral is already known. -/
lemma exponential_normalized_density (r : ℝ) (hr : 0 < r) (x : ℝ) :
    gammaPDF 1 r x * ENNReal.ofReal (r * x) = gammaPDF 2 r x := by
  by_cases hx : 0 ≤ x
  · have hG : Real.Gamma 2 = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num [Real.Gamma_one, hG, Real.rpow_two, Real.rpow_one]
    <;> ring
  · rw [gammaPDF_of_neg (not_le.mp hx), gammaPDF_of_neg (not_le.mp hx), zero_mul]

lemma exponential_normalized_mean (r : ℝ) (hr : 0 < r) :
    (∫⁻ x : ℝ, ENNReal.ofReal (r * x) ∂expMeasure r) = 1 := by
  unfold expMeasure gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul volume (f := gammaPDF 1 r)
    (measurable_gammaPDFReal 1 r).ennreal_ofReal (by fun_prop)]
  calc
    (∫⁻ x : ℝ, gammaPDF 1 r x * ENNReal.ofReal (r * x)) =
        ∫⁻ x : ℝ, gammaPDF 2 r x :=
      lintegral_congr (exponential_normalized_density r hr)
    _ = 1 := lintegral_gammaPDF_eq_one (by norm_num) hr

lemma exponential_nonnegative_ae (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  change expMeasure r (Set.Iio 0) = 0
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos (le_refl 0)

lemma fullWeightActionLaw_nonnegative_ae (b : CoefficientBounds c) (L : ℝ) :
    ∀ᵐ E ∂fullWeightActionLaw b L, ∀ m : ℤ, 0 ≤ E m := by
  rw [ae_all_iff]
  intro m
  have h := exponential_nonnegative_ae (weight c (2 * Real.pi * (m : ℝ) / L))
  rw [← fullWeightActionLaw_map_eval b L m] at h
  exact ae_of_ae_map (measurable_pi_apply m).aemeasurable h

/-- The admissibility sum is first defined in nonnegative extended reals. -/
def fullWeightActionSum (c : ℕ → ℝ) (L : ℝ) (E : ℤ → ℝ) : ℝ≥0∞ :=
  ∑' m : ℤ, ENNReal.ofReal (weight c (2 * Real.pi * (m : ℝ) / L) * E m /
    (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))

lemma fullWeightActionSum_measurable (c : ℕ → ℝ) (L : ℝ) :
    Measurable (fullWeightActionSum c L) := by
  exact Measurable.tsum (fun m => by fun_prop)

lemma japaneseBracket_reciprocal_summable :
    Summable (fun m : ℤ => 1 / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) := by
  apply (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hbr : |(m : ℝ)| ≤ Real.sqrt (1 + (m : ℝ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  have hbr0 : 0 < Real.sqrt (1 + (m : ℝ) ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
    ← Real.rpow_neg hbr0.le]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hm0) hbr (by norm_num)

/-- Exact expectation of S_W under the actual exponential product law. -/
theorem fullWeightActionSum_expectation (b : CoefficientBounds c) (L : ℝ) :
    (∫⁻ E : ℤ → ℝ, fullWeightActionSum c L E ∂fullWeightActionLaw b L) =
      ∑' m : ℤ, ENNReal.ofReal
        (1 / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) := by
  unfold fullWeightActionSum
  rw [lintegral_tsum (fun m : ℤ => (by fun_prop : Measurable
    (fun E : ℤ → ℝ => ENNReal.ofReal
      (weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))).aemeasurable)]
  apply tsum_congr
  intro m
  let r : ℝ := weight c (2 * Real.pi * (m : ℝ) / L)
  let d : ℝ := (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)
  have hr : 0 < r := weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _
  have hd : 0 < d := by dsimp [d]; positivity
  have hmean : (∫⁻ E : ℤ → ℝ, ENNReal.ofReal (r * E m) ∂fullWeightActionLaw b L) = 1 := by
    have h := exponential_normalized_mean r hr
    rw [← fullWeightActionLaw_map_eval b L m,
      lintegral_map (by fun_prop) (measurable_pi_apply m)] at h
    exact h
  have heq (E : ℤ → ℝ) : ENNReal.ofReal (r * E m / d) =
      ENNReal.ofReal (1 / d) * ENNReal.ofReal (r * E m) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / d)]
    congr 1
    ring
  change (∫⁻ E : ℤ → ℝ, ENNReal.ofReal (r * E m / d) ∂fullWeightActionLaw b L) =
    ENNReal.ofReal (1 / d)
  simp_rw [heq]
  rw [lintegral_const_mul _ (by fun_prop), hmean, mul_one]

/-- LLFP-S4-016: the unchanged full-weight admissibility sum is finite
almost surely under the independent exponential action law. -/
theorem exponential_actions_admissible_ae (b : CoefficientBounds c) (L : ℝ) :
    ∀ᵐ E ∂fullWeightActionLaw b L, fullWeightActionSum c L E < ⊤ := by
  apply ae_lt_top (fullWeightActionSum_measurable c L)
  rw [fullWeightActionSum_expectation b L]
  exact japaneseBracket_reciprocal_summable.tsum_ofReal_ne_top

/-- The bounded-label geometric estimate in S4-010 is independent of
Bethe-root existence and includes the zero mode. Its constant depends only on L. -/
theorem bounded_label_bracket (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ m : ℤ,
      |2 * Real.pi * (m : ℝ) / L| < max 1 (16 * Real.sqrt (M / L)) →
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤ C * (1 + M) := by
  let B : ℝ := (L / (2 * Real.pi)) ^ 2
  let C : ℝ := 1 + B + 256 * B / L
  have hB : 0 ≤ B := sq_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M hM m hp
  have hfreqsq : (2 * Real.pi * (m : ℝ) / L) ^ 2 ≤ 1 + 256 * M / L := by
    rcases le_total 1 (16 * Real.sqrt (M / L)) with hh | hh
    · rw [max_eq_right hh] at hp
      have hs := pow_le_pow_left₀ (abs_nonneg _) hp.le 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hM hL.le)] at hs
      calc
        (2 * Real.pi * (m : ℝ) / L) ^ 2 ≤ 16 ^ 2 * (M / L) := hs
        _ = 256 * M / L := by ring
        _ ≤ 1 + 256 * M / L := le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left hh] at hp
      have hs := pow_le_pow_left₀ (abs_nonneg _) hp.le 2
      rw [sq_abs, one_pow] at hs
      exact hs.trans (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) hM) hL.le))
  have hmfreq : (m : ℝ) = L / (2 * Real.pi) * (2 * Real.pi * (m : ℝ) / L) := by
    field_simp [hL.ne', Real.pi_ne_zero]
  have hmsq : (m : ℝ) ^ 2 = B * (2 * Real.pi * (m : ℝ) / L) ^ 2 := by
    calc
      (m : ℝ) ^ 2 = (L / (2 * Real.pi) * (2 * Real.pi * (m : ℝ) / L)) ^ 2 :=
        congrArg (fun t : ℝ => t ^ 2) hmfreq
      _ = _ := mul_pow _ _ 2
  have hbr : 1 ≤ Real.sqrt (1 + (m : ℝ) ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (m : ℝ)])
  calc
    (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbr (by norm_num)
    _ = 1 + (m : ℝ) ^ 2 := by rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
    _ ≤ 1 + B * (1 + 256 * M / L) := by
      rw [hmsq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfreqsq hB)
    _ = 1 + B + (256 * B / L) * M := by ring
    _ ≤ C * (1 + M) := by
      have hcoef : 0 ≤ 256 * B / L := div_nonneg (mul_nonneg (by norm_num) hB) hL.le
      have hprod : 0 ≤ (1 + B) * M := mul_nonneg (add_nonneg zero_le_one hB) hM
      dsimp [C]
      nlinarith only [hcoef, hprod]

/-- For nonnegative actions the ENNReal admissibility sum is finite exactly
when its real summand is summable. The conversion follows the finiteness gate. -/
theorem fullWeightActionSum_ne_top_iff (b : CoefficientBounds c) (L : ℝ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) :
    fullWeightActionSum c L E ≠ ⊤ ↔ Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) := by
  constructor
  · intro h
    have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
      (show (∑' m : ℤ, ((weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)).toNNReal : ℝ≥0∞)) ≠ ⊤ from h)
    exact hs.congr (fun m => Real.coe_toNNReal _
      (div_nonneg (mul_nonneg
        (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le (hE m))
        (by positivity)))
  · intro h
    exact h.tsum_ofReal_ne_top

/-- Under the actual action law every real polynomial moment is finite
almost surely, using S4-006 after nonnegative admissibility is established. -/
theorem exponential_actions_polynomial_moments_ae (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    ∀ᵐ E ∂fullWeightActionLaw b L, ∀ s : ℝ,
      Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m) := by
  filter_upwards [exponential_actions_admissible_ae b L,
    fullWeightActionLaw_nonnegative_ae b L] with E hS hE
  intro s
  exact admissible_polynomial_moments b L hL E hE
    ((fullWeightActionSum_ne_top_iff b L E hE).1 hS.ne) s

end LiebLiniger.FixedPeriod.Spectral
