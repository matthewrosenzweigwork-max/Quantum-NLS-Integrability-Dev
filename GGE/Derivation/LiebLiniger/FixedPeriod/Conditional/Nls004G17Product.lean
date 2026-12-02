import LiebLiniger.FixedPeriod.Conditional.Nls004G17Margin

/-!
# NLS-004 G17, ratio bounds, summability and the product `D_N` (SUPPORT-ONLY)

With `t_n = δ*(1+(2πn)^4)/a_n` (`tiltRatio`), `D_N = ∏_{|n|≤N}(1-t_n)` (`tiltProd`):
`0 ≤ t_n ≤ 1/4`, `Summable t`, `D_N → D > 0`, and the finite-plane rate algebra
`Vtilde(2πn) = a_n*(1-t_n)`, `∏ π/Vtilde(2πn) = (∏ π/a_n) * D_N⁻¹` (no square root).
The identity with the finite-plane Gaussian integral `f_N`, `Z_N(Vtilde)` is NOT proved here (needs G03/G05/G06).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot Filter Topology

/-- `4δ(1+r^4) ≤ V r` for every real `r`. -/
theorem four_delta_le_V {lo up : ℝ} {b : ℝ} (d : BoundedCoefficients lo up) (r : ℝ) :
    4 * tiltDelta b lo * (1 + r ^ 4) ≤ V b d.val r := by
  have hlo : 0 < lo := d.property.1
  have h := V_ge_two_terms (b := b) d r
  have hd0 := (d.property.2.2 0).1
  have hd2 := (d.property.2.2 2).1
  have hx : 0 ≤ r ^ 4 := by positivity
  have hm1 : min 1 (b ^ 4) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (b ^ 4) ≤ b ^ 4 := min_le_right _ _
  have h1 : lo * min 1 (b ^ 4) ≤ lo := by nlinarith
  have h2 : lo * min 1 (b ^ 4) * r ^ 4 ≤ lo * b ^ 4 * r ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hlo.le) hx
  have h3 : lo * b ^ 4 * r ^ 4 ≤ d.val 2 * b ^ 4 * r ^ 4 := by
    have : 0 ≤ b ^ 4 * r ^ 4 := by positivity
    nlinarith
  unfold tiltDelta
  nlinarith

theorem rate_pos {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (n : ℤ) :
    0 < rate b d.val n := by
  have hlo : 0 < lo := d.property.1
  have h := four_delta_le_V (b := b) d (2 * Real.pi * (n : ℝ))
  have hδ := tiltDelta_pos hb hlo
  have : 0 < 4 * tiltDelta b lo * (1 + (2 * Real.pi * (n : ℝ)) ^ 4) := by positivity
  exact lt_of_lt_of_le this h

theorem tiltRatio_nonneg {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (n : ℤ) :
    0 ≤ tiltRatio b lo d.val n := by
  have hδ := tiltDelta_pos hb d.property.1
  have := rate_pos hb d n
  unfold tiltRatio
  positivity

theorem tiltRatio_le_quarter {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (n : ℤ) :
    tiltRatio b lo d.val n ≤ 1 / 4 := by
  have hpos := rate_pos hb d n
  have h := four_delta_le_V (b := b) d (2 * Real.pi * (n : ℝ))
  unfold tiltRatio
  rw [div_le_iff₀ hpos]
  have : rate b d.val n = V b d.val (2 * Real.pi * (n : ℝ)) := rfl
  rw [this]
  linarith

/-- `t_n ≤ K / n^2` for `n ≠ 0`, with `K = 2592 δ / (lo b^6 (2π)^2)`. -/
theorem tiltRatio_le_inv_sq {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up)
    (n : ℤ) (hn : n ≠ 0) :
    tiltRatio b lo d.val n ≤
      (2592 * tiltDelta b lo / (lo * b ^ 6 * (2 * Real.pi) ^ 2)) * (1 / (n : ℝ) ^ 2) := by
  have hlo : 0 < lo := d.property.1
  have hδ := tiltDelta_pos hb hlo
  set r : ℝ := 2 * Real.pi * (n : ℝ) with hr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have h2 : (1 : ℤ) ≤ n ^ 2 := by
      have := one_le_pow₀ (n := 2) h1
      rwa [sq_abs] at this
    exact_mod_cast h2
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hr2 : r ^ 2 = (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2 := by rw [hr]; ring
  have hr2' : 1 ≤ r ^ 2 := by
    rw [hr2]; nlinarith [sq_nonneg (Real.pi - 3)]
  have hr4 : 1 ≤ r ^ 4 := by nlinarith
  have hr6pos : 0 < r ^ 6 := by
    have : 0 < r ^ 2 := by linarith
    have : 0 < (r ^ 2) ^ 3 := by positivity
    calc (0 : ℝ) < (r ^ 2) ^ 3 := this
      _ = r ^ 6 := by ring
  set A : ℝ := lo * b ^ 6 * r ^ 6 / 1296 with hA
  have hApos : 0 < A := by positivity
  have h3 := V_ge_sixth (b := b) d r
  have hd3 := (d.property.2.2 3).1
  have hAa : A ≤ rate b d.val n := by
    have : rate b d.val n = V b d.val r := rfl
    rw [this]
    have : lo * b ^ 6 * r ^ 6 ≤ d.val 3 * b ^ 6 * r ^ 6 := by
      have : 0 ≤ b ^ 6 * r ^ 6 := by positivity
      nlinarith
    rw [hA]; linarith
  have hX : tiltDelta b lo * (1 + r ^ 4) ≤ tiltDelta b lo * (2 * r ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hXn : 0 ≤ tiltDelta b lo * (1 + r ^ 4) := by positivity
  unfold tiltRatio
  have e1 : rate b d.val n = V b d.val r := rfl
  calc tiltDelta b lo * (1 + (2 * Real.pi * (n : ℝ)) ^ 4) / rate b d.val n
      ≤ tiltDelta b lo * (2 * r ^ 4) / A := by
        rw [← hr]
        calc tiltDelta b lo * (1 + r ^ 4) / rate b d.val n
            ≤ tiltDelta b lo * (1 + r ^ 4) / A :=
              div_le_div_of_nonneg_left hXn hApos hAa
          _ ≤ tiltDelta b lo * (2 * r ^ 4) / A := by gcongr
    _ = (2592 * tiltDelta b lo / (lo * b ^ 6 * (2 * Real.pi) ^ 2)) * (1 / (n : ℝ) ^ 2) := by
        rw [hA]
        have hb6 : b ^ 6 ≠ 0 := by positivity
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hn0' : (n : ℝ) ^ 2 ≠ 0 := hn0.ne'
        have hr0 : r ^ 2 ≠ 0 := by positivity
        have hrne : r ≠ 0 := by
          intro h; rw [h] at hr2'; norm_num at hr2'
        have : r ^ 6 = r ^ 4 * r ^ 2 := by ring
        rw [this, hr2]
        field_simp
        ring

theorem summable_tiltRatio {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) :
    Summable (tiltRatio b lo d.val) := by
  have hs : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  have hs' := hs.mul_left (2592 * tiltDelta b lo / (lo * b ^ 6 * (2 * Real.pi) ^ 2))
  refine Summable.of_norm_bounded_eventually hs' ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [Real.norm_of_nonneg (tiltRatio_nonneg hb d n)]
  exact tiltRatio_le_inv_sq hb d n hn

theorem one_sub_tiltRatio_bounds {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (n : ℤ) :
    3 / 4 ≤ 1 - tiltRatio b lo d.val n ∧ 1 - tiltRatio b lo d.val n ≤ 1 := by
  have h1 := tiltRatio_nonneg hb d n
  have h2 := tiltRatio_le_quarter hb d n
  constructor <;> linarith

theorem tiltProd_pos {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (N : ℕ) :
    0 < tiltProd b lo d.val N :=
  Finset.prod_pos (fun n _ => by linarith [(one_sub_tiltRatio_bounds hb d n).1])

lemma tendsto_Icc_finset : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x
    refine ⟨x.natAbs, ?_⟩
    simp only [Finset.mem_Icc]
    omega

/-- `-log(1 - t) ≤ 4t/3` for `0 ≤ t ≤ 1/4`. -/
lemma abs_log_one_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) :
    |Real.log (1 - t)| ≤ 4 / 3 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hle : Real.log (1 - t) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
  rw [abs_of_nonpos hle]
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at h
  have : (1 - t)⁻¹ - 1 ≤ 4 / 3 * t := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

theorem summable_log_one_sub_tiltRatio {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) :
    Summable (fun n : ℤ => Real.log (1 - tiltRatio b lo d.val n)) := by
  refine Summable.of_norm_bounded ((summable_tiltRatio hb d).mul_left (4 / 3)) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_one_sub_le (tiltRatio_nonneg hb d n) (tiltRatio_le_quarter hb d n)

theorem tiltProd_eq_exp_sum {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (N : ℕ) :
    tiltProd b lo d.val N =
      Real.exp (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.log (1 - tiltRatio b lo d.val n)) := by
  unfold tiltProd
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl (fun n _ => ?_)
  rw [Real.exp_log]
  linarith [(one_sub_tiltRatio_bounds hb d n).1]

/-- The product `D_N` converges to a positive limit `D` (`D = exp Σ log(1 - t_n)`). -/
theorem tiltProd_tendsto {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) :
    ∃ D : ℝ, 0 < D ∧ Tendsto (fun N : ℕ => tiltProd b lo d.val N) atTop (𝓝 D) := by
  have hs := (summable_log_one_sub_tiltRatio hb d).hasSum
  have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.log (1 - tiltRatio b lo d.val n)) atTop
      (𝓝 (∑' n : ℤ, Real.log (1 - tiltRatio b lo d.val n))) :=
    hs.comp tendsto_Icc_finset
  refine ⟨Real.exp (∑' n : ℤ, Real.log (1 - tiltRatio b lo d.val n)), Real.exp_pos _, ?_⟩
  have h2 := (Real.continuous_exp.tendsto _).comp h1
  refine h2.congr (fun N => ?_)
  simp only [Function.comp]
  rw [tiltProd_eq_exp_sum hb d]

/-- Finite-mode rate algebra: `Vtilde(2πn) = a_n * (1 - t_n)`. -/
theorem Vtilde_rate_eq {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (n : ℤ) :
    Vtilde b lo d.val (2 * Real.pi * (n : ℝ)) = rate b d.val n * (1 - tiltRatio b lo d.val n) := by
  have hpos := (rate_pos hb d n).ne'
  unfold Vtilde tiltRatio
  have : rate b d.val n = V b d.val (2 * Real.pi * (n : ℝ)) := rfl
  rw [← this]
  field_simp

theorem Vtilde_rate_pos {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (n : ℤ) :
    0 < Vtilde b lo d.val (2 * Real.pi * (n : ℝ)) := by
  rw [Vtilde_rate_eq hb d n]
  exact mul_pos (rate_pos hb d n) (by linarith [(one_sub_tiltRatio_bounds hb d n).1])

/-- Finite Gaussian-normalizer algebra: `∏ π/Vtilde(2πn) = (∏ π/a_n) * D_N⁻¹`. No square root. -/
theorem prod_pi_div_Vtilde {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (N : ℕ) :
    ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi / Vtilde b lo d.val (2 * Real.pi * (n : ℝ)) =
      (∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi / rate b d.val n) * (tiltProd b lo d.val N)⁻¹ := by
  unfold tiltProd
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun n _ => ?_)
  rw [Vtilde_rate_eq hb d n]
  have h1 := (rate_pos hb d n).ne'
  have h2 : 1 - tiltRatio b lo d.val n ≠ 0 := by
    linarith [(one_sub_tiltRatio_bounds hb d n).1]
  field_simp

end LiebLiniger.FixedPeriod.Conditional.Nls004
