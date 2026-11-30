import Mathlib

set_option autoImplicit false

/-!
# NS-15, scalar inputs



* `regularization`: the regularization inequality `(D01-regularization)`
  `y log₊^{k}(1/y) ≤ s^k (y + e^{-s})` for `0 < k ≤ s`, `y ≥ 0` (here `s = R^θ/4`, `k = p/2`).
  The source proves the small-`y` case by monotonicity of `y log^{k}(1/y)` on `[0,e^{-k}]`;
  here the same monotonicity is verified by comparing logarithms (`log r ≤ r - 1`).
* `rpow_le_split`: `x^q ≤ λ^{q-1} x + λ^q` for `0 ≤ q ≤ 1`; it replaces the time Hölder

* `log_gronwall`: integrated form of `|z'| ≤ B z` for a positive `C¹` function, via `log z`

-/

noncomputable section
open MeasureTheory Set

namespace NlsGge.InfiniteVolume.Nls.Uniqueness

/-- `(D01-regularization)`: for `0 < k ≤ s` and `y ≥ 0`,
`y · log₊^k (1/y) ≤ s^k (y + e^{-s})`. -/
theorem regularization {k s y : ℝ} (hk : 0 < k) (hks : k ≤ s) (hy : 0 ≤ y) :
    y * (max 0 (Real.log (1 / y))) ^ k ≤ s ^ k * (y + Real.exp (-s)) := by
  have hs : 0 < s := lt_of_lt_of_le hk hks
  have hsk : 0 ≤ s ^ k := Real.rpow_nonneg hs.le k
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  rcases hy.eq_or_lt with h0 | hpos
  · subst h0
    simp only [zero_mul]
    positivity
  have hlog : Real.log (1 / y) = -Real.log y := by rw [one_div, Real.log_inv]
  by_cases hbig : Real.exp (-s) ≤ y
  · -- `log(1/y) ≤ s`
    have h1 : -Real.log y ≤ s := by
      have := Real.log_le_log he hbig
      rw [Real.log_exp] at this
      linarith
    have hL : max 0 (Real.log (1 / y)) ≤ s := by rw [hlog]; exact max_le hs.le h1
    have hLk : (max 0 (Real.log (1 / y))) ^ k ≤ s ^ k :=
      Real.rpow_le_rpow (le_max_left _ _) hL hk.le
    calc y * (max 0 (Real.log (1 / y))) ^ k ≤ y * s ^ k :=
          mul_le_mul_of_nonneg_left hLk hy
      _ ≤ s ^ k * (y + Real.exp (-s)) := by nlinarith
  · replace hbig := not_le.mp hbig
    set w := -Real.log y with hw
    have hws : s < w := by
      have := Real.log_lt_log hpos hbig
      rw [Real.log_exp] at this
      linarith
    have hw0 : 0 < w := lt_trans hs hws
    have hL : max 0 (Real.log (1 / y)) = w := by rw [hlog]; exact max_eq_right hw0.le
    have hyw : y = Real.exp (-w) := by rw [hw, neg_neg, Real.exp_log hpos]
    rw [hL]
    -- compare logarithms: `-w + k log w ≤ -s + k log s`
    have key : k * (Real.log w - Real.log s) ≤ w - s := by
      have h1 : Real.log w - Real.log s = Real.log (w / s) := (Real.log_div hw0.ne' hs.ne').symm
      have h2 : Real.log (w / s) ≤ w / s - 1 := Real.log_le_sub_one_of_pos (div_pos hw0 hs)
      have h3 : k * (w / s - 1) ≤ w - s := by
        have : w / s - 1 = (w - s) / s := by field_simp
        rw [this, mul_div_assoc']
        rw [div_le_iff₀ hs]
        nlinarith
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left h2 hk.le]
    have hcmp : y * w ^ k ≤ s ^ k * Real.exp (-s) := by
      rw [hyw, Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos hs, ← Real.exp_add,
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc y * w ^ k ≤ s ^ k * Real.exp (-s) := hcmp
      _ ≤ s ^ k * (y + Real.exp (-s)) := by nlinarith

/-- `x^q ≤ λ^{q-1} x + λ^q` for `0 ≤ q ≤ 1`, `x ≥ 0`, `λ > 0`. -/
theorem rpow_le_split {q x l : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x) (hl : 0 < l) :
    x ^ q ≤ l ^ (q - 1) * x + l ^ q := by
  have hlq1 : 0 ≤ l ^ (q - 1) := Real.rpow_nonneg hl.le _
  rcases le_or_gt x l with h | h
  · have := Real.rpow_le_rpow hx h hq0
    nlinarith
  · have hx0 : 0 < x := lt_trans hl h
    have h1 : x ^ q = x ^ (q - 1) * x := by
      rw [Real.rpow_sub_one hx0.ne', div_mul_cancel₀ _ hx0.ne']
    have h2 : x ^ (q - 1) ≤ l ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hl h.le (by linarith)
    have h3 : 0 ≤ l ^ q := Real.rpow_nonneg hl.le _
    rw [h1]
    nlinarith

/-- Integrated logarithmic Gronwall estimate: if `z > 0` is `C¹` and `|z'| ≤ B z` almost
everywhere, with `B` integrable on `J = [τ₀, τ₁]`, then for `s, t ∈ J`,
`log z(t) ≤ log z(s) + ∫_J B`. -/
theorem log_gronwall {z B : ℝ → ℝ} {τ₀ τ₁ s t : ℝ} (hz : ContDiff ℝ 1 z) (hpos : ∀ r, 0 < z r)
    (hB : IntegrableOn B (Icc τ₀ τ₁)) (hd : ∀ᵐ r : ℝ, |deriv z r| ≤ B r * z r)
    (hs : s ∈ Icc τ₀ τ₁) (ht : t ∈ Icc τ₀ τ₁) :
    Real.log (z t) ≤ Real.log (z s) + ∫ r in Icc τ₀ τ₁, B r := by
  have hdiff : Differentiable ℝ z := hz.differentiable one_ne_zero
  have hcd : Continuous (deriv z) := hz.continuous_deriv le_rfl
  set f : ℝ → ℝ := fun r => deriv z r / z r with hf
  have hfc : Continuous f := hcd.div hz.continuous (fun r => (hpos r).ne')
  have hder : ∀ r ∈ uIcc s t, HasDerivAt (fun r => Real.log (z r)) (f r) r := fun r _ =>
    (hdiff r).hasDerivAt.log (hpos r).ne'
  have hFTC : ∫ r in s..t, f r = Real.log (z t) - Real.log (z s) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hfc.intervalIntegrable s t)
  -- `|f| ≤ B` a.e. and `B ≥ 0` a.e.
  have hfB : ∀ᵐ r : ℝ, ‖f r‖ ≤ B r := by
    filter_upwards [hd] with r hr
    rw [Real.norm_eq_abs, hf, abs_div, abs_of_pos (hpos r), div_le_iff₀ (hpos r)]
    exact hr
  have hB0 : ∀ᵐ r : ℝ, 0 ≤ B r := by
    filter_upwards [hfB] with r hr
    exact le_trans (norm_nonneg _) hr
  have hsub : uIoc s t ⊆ Icc τ₀ τ₁ := fun r hr =>
    ⟨le_trans (le_min hs.1 ht.1) (le_of_lt (by simpa [uIoc] using hr.1)),
      le_trans (by simpa [uIoc] using hr.2) (max_le hs.2 ht.2)⟩
  have h1 : ‖∫ r in s..t, f r‖ ≤ ∫ r in uIoc s t, ‖f r‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have h2 : ∫ r in uIoc s t, ‖f r‖ ≤ ∫ r in uIoc s t, B r := by
    apply setIntegral_mono_ae_restrict
    · exact (hfc.norm.integrableOn_Icc (a := min s t) (b := max s t)).mono_set uIoc_subset_uIcc
    · exact hB.mono_set hsub
    · exact ae_restrict_of_ae hfB
  have h3 : ∫ r in uIoc s t, B r ≤ ∫ r in Icc τ₀ τ₁, B r :=
    setIntegral_mono_set hB (ae_restrict_of_ae hB0) (Filter.Eventually.of_forall hsub)
  have h4 : Real.log (z t) - Real.log (z s) ≤ ∫ r in Icc τ₀ τ₁, B r := by
    rw [← hFTC]
    exact le_trans (le_abs_self _) (le_trans h1 (le_trans h2 h3))
  linarith

end NlsGge.InfiniteVolume.Nls.Uniqueness
