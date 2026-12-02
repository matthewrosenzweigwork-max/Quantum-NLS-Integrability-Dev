import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import NlsGge.Weights.Size
import NlsGge.Weights.Regularity

/-!
# NLS-004 G02: scaled symbol estimates (support only)

For fixed positive scale and positive coefficient interval, the size constants
precede the bounded sequence. The derivative bound also holds for every finite
partial sum, including order zero. All series and differentiability facts are
inherited from the bounded base sequence at the argument `b * r`.

This file requires independent source-aware review; it makes no claim of NLS-004
acceptance. It does not use the separately assigned G01 proof.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Weights NlsGge.Pilot

/-- Termwise chain rule, with no positivity restriction on the argument. -/
theorem astra_scaledTerm_hasDerivAt (b : ℝ) (c : ℕ → ℝ) (j : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => weightTerm c (b * x) j)
      (weightTermDerivative c (b * r) j * b) r := by
  convert (weightTerm_hasDerivAt c (b * r) j).comp r
    ((hasDerivAt_id r).const_mul b) using 1 <;> simp only [Function.comp_def, mul_one]

/-- The full derivative is a convergent derivative series times the scale. -/
theorem astra_V_hasDerivAt (b lo up : ℝ)
    (d : BoundedCoefficients lo up) (r : ℝ) :
    HasDerivAt (V b d.val)
      ((∑' j : ℕ, weightTermDerivative d.val (b * r) j) * b) r := by
  convert (weight_hasDerivAt lo up d.val d.property.1
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) (b * r)).comp r
        ((hasDerivAt_id r).const_mul b) using 1 <;> simp only [Function.comp_def, mul_one]
  funext x
  exact V_def b d.val x

/-- Chain rule in terms of the unscaled derivative. -/
theorem astra_V_deriv (b lo up : ℝ) (d : BoundedCoefficients lo up) (r : ℝ) :
    deriv (V b d.val) r = b * deriv (weight d.val) (b * r) := by
  rw [(astra_V_hasDerivAt b lo up d r).deriv,
    (weight_hasDerivAt lo up d.val d.property.1
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) (b * r)).deriv]
  exact mul_comm _ _

/-- Finite partial-sum chain rule; `m = 0` is included. -/
theorem astra_partial_hasDerivAt (b : ℝ) (c : ℕ → ℝ) (m : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => partialWeight c m (b * x))
      (b * deriv (partialWeight c m) (b * r)) r := by
  convert (partialWeight_hasDerivAt c m (b * r)).comp r
    ((hasDerivAt_id r).const_mul b) using 1 <;>
    simp only [Function.comp_def, (partialWeight_hasDerivAt c m (b * r)).deriv, mul_one, mul_comm]

private lemma astra_scale_half (b r K : ℝ) (hb : 0 < b) (hr : 0 < r) :
    b * (K * (b * r) ^ (-1 / 2 : ℝ)) = K * Real.sqrt b * r ^ (-1 / 2 : ℝ) := by
  have h : b * b ^ (-1 / 2 : ℝ) = Real.sqrt b := by
    calc
      b * b ^ (-1 / 2 : ℝ) = b ^ (1 : ℝ) * b ^ (-1 / 2 : ℝ) := by
        rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) + (-1 / 2)) := (Real.rpow_add hb _ _).symm
      _ = Real.sqrt b := by rw [Real.sqrt_eq_rpow]; norm_num
  rw [Real.mul_rpow hb.le hr.le]
  calc
    b * (K * (b ^ (-1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ))) =
      K * (b * b ^ (-1 / 2 : ℝ)) * r ^ (-1 / 2 : ℝ) := by ring
    _ = _ := by rw [h]

/-- Nonnegative logarithmic derivative with the exact scaled constant. -/
theorem astra_V_logDerivative (b lo up : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (r : ℝ) (hr : 0 < r) :
    0 ≤ deriv (V b d.val) r / V b d.val r ∧
    deriv (V b d.val) r / V b d.val r ≤
      2 * (up / lo) ^ (1 / 4 : ℝ) * Real.sqrt b * r ^ (-1 / 2 : ℝ) := by
  rw [astra_V_deriv, V, mul_div_assoc]
  constructor
  · exact mul_nonneg hb.le (weight_logDerivative_nonneg lo up d.val d.property.1
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) _ (mul_pos hb hr))
  · calc
      b * (deriv (weight d.val) (b * r) / weight d.val (b * r)) ≤
        b * ((2 * (up / lo) ^ (1 / 4 : ℝ)) * (b * r) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (weight_logDerivative_le lo up d.val d.property.1
              (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2)
              _ (mul_pos hb hr)) hb.le
      _ = _ := astra_scale_half b r _ hb hr

/-- The same estimate is uniform over all finite partial sums. -/
theorem astra_partial_logDerivative (b lo up : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    0 ≤ deriv (fun x : ℝ => partialWeight d.val m (b * x)) r /
      partialWeight d.val m (b * r) ∧
    deriv (fun x : ℝ => partialWeight d.val m (b * x)) r /
      partialWeight d.val m (b * r) ≤
        2 * (up / lo) ^ (1 / 4 : ℝ) * Real.sqrt b * r ^ (-1 / 2 : ℝ) := by
  rw [(astra_partial_hasDerivAt b d.val m r).deriv, mul_div_assoc]
  constructor
  · exact mul_nonneg hb.le (partialWeight_logDerivative_nonneg lo d.val d.property.1
      (fun j => (d.property.2.2 j).1) m _ (mul_pos hb hr))
  · calc
      b * (deriv (partialWeight d.val m) (b * r) / partialWeight d.val m (b * r)) ≤
        b * ((2 * (up / lo) ^ (1 / 4 : ℝ)) * (b * r) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (partialWeight_logDerivative_le lo up d.val d.property.1
              (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2)
              m _ (mul_pos hb hr)) hb.le
      _ = _ := astra_scale_half b r _ hb hr

/-- Two-sided size constants depend only on the scale and coefficient interval. -/
theorem astra_V_two_sided_size (b lo up : ℝ) (hb : 0 < b)
    (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ d : BoundedCoefficients lo up, ∀ r : ℝ,
      A * (1 + |r|) ^ (-3 / 4 : ℝ) * Real.exp (4 * Real.sqrt (b * |r|)) ≤ V b d.val r ∧
      V b d.val r ≤ B * (1 + |r|) ^ (-3 / 4 : ℝ) * Real.exp (4 * Real.sqrt (b * |r|)) := by
  obtain ⟨A, B, hA, hB, hsize⟩ := weight_two_sided_size lo up hlo hlu
  have hmin : 0 < min 1 b := lt_min one_pos hb
  have hmax : 0 < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨A * (max 1 b) ^ (-3 / 4 : ℝ), B * (min 1 b) ^ (-3 / 4 : ℝ),
    mul_pos hA (Real.rpow_pos_of_pos hmax _),
    mul_pos hB (Real.rpow_pos_of_pos hmin _), ?_⟩
  intro d r
  have hbase := hsize d.val (fun j => (d.property.2.2 j).1)
    (fun j => (d.property.2.2 j).2) (b * r)
  rw [abs_mul, abs_of_pos hb] at hbase
  have hsmall : min 1 b * (1 + |r|) ≤ 1 + b * |r| := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 b) (abs_nonneg r)
    linarith only [h, min_le_left 1 b]
  have hlarge : 1 + b * |r| ≤ max 1 b * (1 + |r|) := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 b) (abs_nonneg r)
    linarith only [h, le_max_left 1 b]
  have hl := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + b * |r|)
    hlarge (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  have hu := Real.rpow_le_rpow_of_nonpos
    (mul_pos hmin (by positivity : 0 < 1 + |r|)) hsmall (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  rw [Real.mul_rpow hmax.le (by positivity : 0 ≤ 1 + |r|)] at hl
  rw [Real.mul_rpow hmin.le (by positivity : 0 ≤ 1 + |r|)] at hu
  constructor
  · calc
      (A * (max 1 b) ^ (-3 / 4 : ℝ)) * (1 + |r|) ^ (-3 / 4 : ℝ) *
          Real.exp (4 * Real.sqrt (b * |r|)) ≤
        A * (1 + b * |r|) ^ (-3 / 4 : ℝ) * Real.exp (4 * Real.sqrt (b * |r|)) := by
          simpa only [mul_assoc] using
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hA.le)
              (Real.exp_nonneg (4 * Real.sqrt (b * |r|))))
      _ ≤ V b d.val r := hbase.1
  · calc
      V b d.val r ≤
        B * (1 + b * |r|) ^ (-3 / 4 : ℝ) * Real.exp (4 * Real.sqrt (b * |r|)) := hbase.2
      _ ≤ (B * (min 1 b) ^ (-3 / 4 : ℝ)) * (1 + |r|) ^ (-3 / 4 : ℝ) *
          Real.exp (4 * Real.sqrt (b * |r|)) := by
          simpa only [mul_assoc] using
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hB.le)
              (Real.exp_nonneg (4 * Real.sqrt (b * |r|))))

/-- Complete uniform G02 package: constants are chosen before the sequence,
argument, and partial-sum order. `C` records the exact logarithmic constant. -/
theorem astra_G02_uniform (b lo up : ℝ) (hb : 0 < b)
    (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      C = 2 * (up / lo) ^ (1 / 4 : ℝ) * Real.sqrt b ∧
      ∀ d : BoundedCoefficients lo up,
        (∀ r : ℝ,
          A * (1 + |r|) ^ (-3 / 4 : ℝ) * Real.exp (4 * Real.sqrt (b * |r|)) ≤ V b d.val r ∧
          V b d.val r ≤ B * (1 + |r|) ^ (-3 / 4 : ℝ) * Real.exp (4 * Real.sqrt (b * |r|))) ∧
        (∀ r : ℝ, 0 < r →
          (0 ≤ deriv (V b d.val) r / V b d.val r ∧
            deriv (V b d.val) r / V b d.val r ≤ C * r ^ (-1 / 2 : ℝ)) ∧
          ∀ m : ℕ,
            0 ≤ deriv (fun x : ℝ => partialWeight d.val m (b * x)) r /
              partialWeight d.val m (b * r) ∧
            deriv (fun x : ℝ => partialWeight d.val m (b * x)) r /
              partialWeight d.val m (b * r) ≤ C * r ^ (-1 / 2 : ℝ)) := by
  obtain ⟨A, B, hA, hB, hs⟩ := astra_V_two_sided_size b lo up hb hlo hlu
  have hC : 0 < 2 * (up / lo) ^ (1 / 4 : ℝ) * Real.sqrt b :=
    mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (div_pos (hlo.trans_le hlu) hlo) _)) (Real.sqrt_pos_of_pos hb)
  refine ⟨A, B, 2 * (up / lo) ^ (1 / 4 : ℝ) * Real.sqrt b, hA, hB, hC, rfl, ?_⟩
  intro d
  refine ⟨hs d, ?_⟩
  intro r hr
  exact ⟨astra_V_logDerivative b lo up hb d r hr,
    fun m => astra_partial_logDerivative b lo up hb d m r hr⟩

end LiebLiniger.FixedPeriod.Conditional.Nls004
