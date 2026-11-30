import Mathlib

/-!
# HI-01 generic helper (hard-chain, round 49): the final coercivity / limit step of `proof:HI-01`


one for all sufficiently large `L` ... Coercivity therefore gives `sup_J ∫_K |u − v|² ≤ C_K sup_J y_L → 0`
... Smoothness implies equality at every point."

Generic form: if along `L_n → ∞` (with `S_n ≥ 1`) the coercive lower bound
`c · Σ_{m ≤ j} ∫ |∂^m f|² ≤ y_n(t)` holds for `f = a_{S_n} χ(x/L_n)(u(t) − v(t))` (literal HI-14 form,
`a_S(x) = exp(−⟨x/S⟩/2)`) and `y_n(t) → 0`, then `u(t) = v(t)`.  Instead of the source's
`a_S → e^{−1/2}` only the uniform lower bound `a_S(x) ≥ exp(−(1+|x|)/2)` for `S ≥ 1` is used
(equivalent for this step; recorded for review).  No HI-14 / HI-15 input.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

/-- the HI-14 weight `a_S(x) = exp(−⟨x/S⟩/2)` (literal) -/
def weightS (S x : ℝ) : ℝ := Real.exp (-(Real.sqrt (1 + (x / S) ^ 2)) / 2)

/-- the HI-14 localized difference `a_S χ(x/L)(u − v)` (literal) -/
def locDiff (χ : ℝ → ℝ) (L S : ℝ) (w : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (weightS S x : ℂ) * (χ (x / L) : ℂ) * w x

theorem weightS_lower {S : ℝ} (hS : 1 ≤ S) (x : ℝ) :
    Real.exp (-(1 + |x|) / 2) ≤ weightS S x := by
  unfold weightS
  apply Real.exp_le_exp.mpr
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS
  have h1 : |x / S| ≤ |x| := by
    rw [abs_div, abs_of_pos hS0]
    exact div_le_self (abs_nonneg x) hS
  have h2 : Real.sqrt (1 + (x / S) ^ 2) ≤ 1 + |x| := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (x / S) ^ 2 ≤ |x| ^ 2 := by
      rw [← sq_abs (x / S)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [abs_nonneg x]
  linarith

theorem continuous_weightS (S : ℝ) : Continuous (weightS S) := by
  unfold weightS; fun_prop

theorem integrable_sq_locDiff {χ : ℝ → ℝ} (hχc : Continuous χ) (hχs : tsupport χ ⊆ Icc (-2) 2)
    {L : ℝ} (hL : 0 < L) (S : ℝ) {w : ℝ → ℂ} (hw : Continuous w) :
    Integrable (fun x => ‖locDiff χ L S w x‖ ^ 2) := by
  have hc : Continuous (fun x => ‖locDiff χ L S w x‖ ^ 2) := by
    unfold locDiff
    have := continuous_weightS S
    fun_prop
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (K := Icc (-2 * L) (2 * L))
    isCompact_Icc fun x hx => ?_)
  have hχ0 : χ (x / L) = 0 := by
    by_contra h
    have hmem := hχs (subset_tsupport χ (Function.mem_support.mpr h))
    apply hx
    rw [mem_Icc] at hmem ⊢
    constructor
    · have := (le_div_iff₀ hL).mp hmem.1; linarith
    · have := (div_le_iff₀ hL).mp hmem.2; linarith
  simp [locDiff, hχ0]

/-- coercivity + `y_n → 0` force `u(t) = v(t)` -/
theorem eq_of_localized_energy_tendsto_zero {χ : ℝ → ℝ} (hχc : Continuous χ)
    (hχ1 : ∀ x ∈ Icc (-1 : ℝ) 1, χ x = 1) (hχs : tsupport χ ⊆ Icc (-2) 2)
    {w : ℝ → ℂ} (hw : Continuous w) {c : ℝ} (hc : 0 < c) (j : ℕ)
    (L S : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hS : ∀ n, 1 ≤ S n) (y : ℕ → ℝ)
    (hy : ∀ n, 0 < L n → c * ∑ m ∈ Finset.range (j + 1),
        ∫ x, ‖iteratedDeriv m (locDiff χ (L n) (S n) w) x‖ ^ 2 ≤ y n)
    (hy0 : Tendsto y atTop (𝓝 0)) : w = 0 := by
  funext x0
  by_contra hx0
  have hm : 0 < ‖w x0‖ := norm_pos_iff.mpr hx0
  -- a neighbourhood where `‖w‖ ≥ ‖w x0‖/2`
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hw x0 (‖w x0‖ / 2) (by linarith)
  set r := min (δ / 2) 1 with hr
  have hr0 : 0 < r := lt_min (by linarith) one_pos
  set ω := Real.exp (-(2 + |x0|) / 2) with hω
  set μ0 : ℝ := c * (2 * r) * (ω ^ 2 * (‖w x0‖ / 2) ^ 2) with hμ0
  have hμ : 0 < μ0 := by positivity
  -- for large `n`, `L n ≥ |x0| + 1`
  obtain ⟨N, hN⟩ := (hL.eventually (eventually_ge_atTop (|x0| + 1))).exists_forall_of_atTop
  obtain ⟨N', hN'⟩ := (hy0.eventually (gt_mem_nhds hμ)).exists_forall_of_atTop
  set n := max N N'
  have hLn : |x0| + 1 ≤ L n := hN n (le_max_left _ _)
  have hLpos : 0 < L n := by linarith [abs_nonneg x0]
  have hyn : y n < μ0 := hN' n (le_max_right _ _)
  -- lower bound for the `m = 0` term
  have hpt : ∀ x ∈ Icc (x0 - r) (x0 + r),
      ω ^ 2 * (‖w x0‖ / 2) ^ 2 ≤ ‖locDiff χ (L n) (S n) w x‖ ^ 2 := by
    intro x hx
    have hxr : |x - x0| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hxδ : dist x x0 < δ := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt hxr (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hwx : ‖w x0‖ / 2 ≤ ‖w x‖ := by
      have := hball x hxδ
      rw [dist_eq_norm] at this
      have := norm_sub_norm_le (w x0) (w x)
      rw [norm_sub_rev (w x0) (w x)] at this
      linarith
    have hx1 : |x| ≤ |x0| + 1 := by
      have := abs_sub_abs_le_abs_sub x x0
      linarith [hxr.trans (min_le_right (δ / 2) 1)]
    have hχx : χ (x / L n) = 1 := by
      apply hχ1
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hLpos, div_le_one hLpos]
      linarith
    have hωx : ω ≤ weightS (S n) x := by
      refine le_trans (Real.exp_le_exp.mpr ?_) (weightS_lower (hS n) x)
      linarith
    have hω0 : 0 ≤ ω := (Real.exp_pos _).le
    have hnorm : ‖locDiff χ (L n) (S n) w x‖ = weightS (S n) x * ‖w x‖ := by
      simp only [locDiff, hχx, Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), weightS]
    rw [hnorm, mul_pow, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hωx hwx (by positivity) (by
      unfold weightS; positivity)) 2
  have hint := integrable_sq_locDiff hχc hχs hLpos (S n) hw
  have h0 : 2 * r * (ω ^ 2 * (‖w x0‖ / 2) ^ 2) ≤ ∫ x, ‖locDiff χ (L n) (S n) w x‖ ^ 2 := by
    calc 2 * r * (ω ^ 2 * (‖w x0‖ / 2) ^ 2)
        = ∫ x in Icc (x0 - r) (x0 + r), ω ^ 2 * (‖w x0‖ / 2) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring_nf
      _ ≤ ∫ x in Icc (x0 - r) (x0 + r), ‖locDiff χ (L n) (S n) w x‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc hpt
      _ ≤ ∫ x, ‖locDiff χ (L n) (S n) w x‖ ^ 2 :=
          setIntegral_le_integral hint (Eventually.of_forall fun x => by positivity)
  have hsum : ∫ x, ‖locDiff χ (L n) (S n) w x‖ ^ 2 ≤ ∑ m ∈ Finset.range (j + 1),
      ∫ x, ‖iteratedDeriv m (locDiff χ (L n) (S n) w) x‖ ^ 2 := by
    have := Finset.single_le_sum (f := fun m => ∫ x, ‖iteratedDeriv m (locDiff χ (L n) (S n) w) x‖ ^ 2)
      (fun m _ => integral_nonneg fun x => by positivity) (Finset.mem_range.mpr (Nat.succ_pos j))
    simpa using this
  have := hy n hLpos
  have : μ0 ≤ y n := by
    rw [hμ0]
    calc c * (2 * r) * (ω ^ 2 * (‖w x0‖ / 2) ^ 2) = c * (2 * r * (ω ^ 2 * (‖w x0‖ / 2) ^ 2)) := by ring
      _ ≤ c * ∑ m ∈ Finset.range (j + 1), ∫ x, ‖iteratedDeriv m (locDiff χ (L n) (S n) w) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (h0.trans hsum) hc.le
      _ ≤ y n := this
  linarith

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
