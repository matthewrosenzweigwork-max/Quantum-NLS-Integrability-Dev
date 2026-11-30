import Mathlib
import NlsGge.Composition.Weight
import NlsGge.Signed.CovarianceConvolutionAux

/-!
# IN-WEIGHTED-BIRKHOFF, M1 helpers (generic real analysis)

* `summable_jbr_exp`: `∑_n ⟨n⟩^β e^{-c|n|^ρ} < ∞` for `c, ρ > 0` (any real `β`).
* `young_rpow_le`: for `0<ρ<1`, `A t^ρ ≤ c t + C` (`t ≥ 0`).
* `stretchQ_antitone`: the source profile `q(t) = (1+bt)^α e^{-p(bt)^ρ}` is antitone on `[0,∞)`
  (`2<p`, `0<b`).
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.WeightedAux

open NlsGge.Composition Set

theorem jbr_le_two_mul_abs {t : ℝ} (ht : 1 ≤ |t|) : jbr t ≤ 2 * |t| := by
  unfold jbr
  have h : 1 + t ^ 2 ≤ (2 * |t|) ^ 2 := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt ((2 * |t|) ^ 2) := Real.sqrt_le_sqrt h
    _ = 2 * |t| := Real.sqrt_sq (by positivity)

theorem summable_jbr_exp (β : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    Summable fun n : ℤ => jbr (n : ℝ) ^ β * Real.exp (-(c * |(n : ℝ)| ^ ρ)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((|β| + 2) / ρ)
  have hρm : |β| + 2 ≤ ρ * m := by
    have := (div_le_iff₀ hρ).1 hm
    linarith
  have hs : Summable fun n : ℤ => |(n : ℝ)| ^ (-(2 : ℝ)) :=
    Real.summable_abs_int_rpow (by norm_num)
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℤ => (2 : ℝ) ^ |β| * (m.factorial / c ^ m) * |(n : ℝ)| ^ (-(2 : ℝ)))
    (hs.mul_left _) ?_
  have hcof : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 := by
    exact Filter.eventually_cofinite_ne 0
  filter_upwards [hcof] with n hn
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  set t : ℝ := |(n : ℝ)| with ht
  have ht0 : 0 < t := by linarith
  have hj1 : 1 ≤ jbr (n : ℝ) := one_le_jbr _
  have hjb : jbr (n : ℝ) ^ β ≤ (2 : ℝ) ^ |β| * t ^ |β| := by
    calc jbr (n : ℝ) ^ β ≤ jbr (n : ℝ) ^ |β| :=
          Real.rpow_le_rpow_of_exponent_le hj1 (le_abs_self β)
      _ ≤ (2 * t) ^ |β| :=
          Real.rpow_le_rpow (by linarith) (jbr_le_two_mul_abs hn1) (abs_nonneg β)
      _ = (2 : ℝ) ^ |β| * t ^ |β| := Real.mul_rpow (by norm_num) ht0.le
  have hexp : Real.exp (-(c * t ^ ρ)) ≤ m.factorial / (c ^ m * t ^ (ρ * m)) := by
    have hx : 0 ≤ c * t ^ ρ := by positivity
    have h1 := Real.pow_div_factorial_le_exp (c * t ^ ρ) hx m
    have hpow : (c * t ^ ρ) ^ m = c ^ m * t ^ (ρ * m) := by
      rw [mul_pow, ← Real.rpow_mul_natCast ht0.le]
    rw [hpow] at h1
    have hpos : 0 < c ^ m * t ^ (ρ * m) := by positivity
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpos]
    rw [div_le_iff₀ hfac] at h1
    nlinarith
  have hpowle : t ^ |β| / t ^ (ρ * m) ≤ t ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_sub ht0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [one_le_jbr (n:ℝ)]) _)
    (Real.exp_pos _).le)]
  calc jbr (n : ℝ) ^ β * Real.exp (-(c * t ^ ρ))
      ≤ ((2 : ℝ) ^ |β| * t ^ |β|) * (m.factorial / (c ^ m * t ^ (ρ * m))) := by
        apply mul_le_mul hjb hexp (Real.exp_pos _).le (by positivity)
    _ = (2 : ℝ) ^ |β| * (m.factorial / c ^ m) * (t ^ |β| / t ^ (ρ * m)) := by
        field_simp
    _ ≤ (2 : ℝ) ^ |β| * (m.factorial / c ^ m) * t ^ (-(2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hpowle (by positivity)

/-- Young-type absorption of a sublinear power: `A t^ρ ≤ c t + C`. -/
theorem young_rpow_le {A c ρ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → A * t ^ ρ ≤ c * t + C := by
  set δ : ℝ := c / ρ with hδ
  have hδ0 : 0 < δ := div_pos hc hρ0
  have hconj : (ρ⁻¹).HolderConjugate ((1 - ρ)⁻¹) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · exact one_lt_inv_iff₀.2 ⟨hρ0, hρ1⟩
    · rw [inv_inv, inv_inv]; ring
  set b : ℝ := A * δ ^ (-ρ) with hb
  have hb0 : 0 ≤ b := mul_nonneg hA (Real.rpow_nonneg hδ0.le _)
  refine ⟨b ^ ((1 - ρ)⁻¹) / (1 - ρ)⁻¹, by positivity, fun t ht => ?_⟩
  have hY := Real.young_inequality_of_nonneg (a := (δ * t) ^ ρ) (b := b)
    (Real.rpow_nonneg (by positivity) _) hb0 hconj
  have h1 : ((δ * t) ^ ρ) ^ (ρ⁻¹) = δ * t := by
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hρ0.ne', Real.rpow_one]
  have h2 : (δ * t) ^ ρ * b = A * t ^ ρ := by
    rw [hb, Real.mul_rpow hδ0.le ht]
    have : δ ^ ρ * δ ^ (-ρ) = 1 := by
      rw [← Real.rpow_add hδ0]; simp
    calc δ ^ ρ * t ^ ρ * (A * δ ^ (-ρ)) = A * t ^ ρ * (δ ^ ρ * δ ^ (-ρ)) := by ring
      _ = A * t ^ ρ := by rw [this, mul_one]
  rw [h1, h2] at hY
  have h3 : δ * t / ρ⁻¹ = c * t := by
    rw [div_inv_eq_mul, hδ]; field_simp
  rw [h3] at hY
  exact hY


/-- `α/(1+u) ≤ 2 u^{ρ-1}` for `u > 0`, `0 ≤ α ≤ 1`, `0 < ρ ≤ 1`. -/
theorem key_ineq {α ρ u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hu : 0 < u) :
    α / (1 + u) ≤ 2 * u ^ (ρ - 1) := by
  have h1 : (1 + u) ^ (ρ - 1) ≤ u ^ (ρ - 1) :=
    Real.rpow_le_rpow_of_nonpos hu (by linarith) (by linarith)
  have h2 : (1 + u)⁻¹ ≤ (1 + u) ^ (ρ - 1) := by
    have : (1 + u) ^ (ρ - 1) = (1 + u) ^ (-1 : ℝ) * (1 + u) ^ ρ := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    rw [this, Real.rpow_neg_one]
    have : (1 : ℝ) ≤ (1 + u) ^ ρ := Real.one_le_rpow (by linarith) hρ0
    nlinarith [inv_pos.2 (by linarith : (0 : ℝ) < 1 + u)]
  have h3 : α / (1 + u) ≤ (1 + u)⁻¹ := by
    rw [div_eq_mul_inv]; nlinarith [inv_pos.2 (by linarith : (0 : ℝ) < 1 + u)]
  have : 0 ≤ u ^ (ρ - 1) := Real.rpow_nonneg hu.le _
  linarith


open NlsGge.Signed.CovarianceAux in
/-- The source profile `q` is antitone on `[0,∞)`. -/
theorem stretchQ_antitone {p b : ℝ} (hp : 2 < p) (hb : 0 < b) :
    AntitoneOn (fun t => stretchQ p b t) (Ici 0) := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  have hρ1 : 2 / p < 1 := by rw [div_lt_one hp0]; linarith
  set α : ℝ := (p - 1) / p with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hp0.le
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hp0]; linarith
  set h : ℝ → ℝ := fun t => α * Real.log (1 + b * t) - p * (b * t) ^ (2 / p) with hh
  have hq : ∀ t, 0 ≤ t → stretchQ p b t = Real.exp (h t) := by
    intro t ht
    have h1 : 0 < 1 + b * t := by nlinarith [mul_nonneg hb.le ht]
    simp only [stretchQ, hh]
    rw [Real.rpow_def_of_pos h1, ← Real.exp_add]
    congr 1
    ring
  have hanti : AntitoneOn h (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht
      have ht0 : 0 ≤ t := ht
      apply ContinuousAt.continuousWithinAt
      have h1 : 0 < 1 + b * t := by nlinarith [mul_nonneg hb.le ht0]
      apply ContinuousAt.sub
      · exact continuousAt_const.mul (ContinuousAt.log (by fun_prop) h1.ne')
      · exact continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hρ0.le))
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : 0 < 1 + b * t := by nlinarith [mul_pos hb ht0]
      have hbt : b * t ≠ 0 := (mul_pos hb ht0).ne'
      have hA : HasDerivAt (fun s => 1 + b * s) b t := by
        simpa using ((hasDerivAt_id t).const_mul b).const_add 1
      have hL := (hA.log h1.ne').const_mul α
      have hB : HasDerivAt (fun s => (b * s) ^ (2 / p)) (b * (2 / p * (b * t) ^ (2 / p - 1))) t := by
        have hm : HasDerivAt (fun s => b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
        have := hm.rpow_const (p := 2 / p) (Or.inl hbt)
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      have hd : HasDerivAt h (α * (b / (1 + b * t)) - p * (b * (2 / p * (b * t) ^ (2 / p - 1)))) t := by
        rw [hh]; exact hL.sub (hB.const_mul p)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : 0 < 1 + b * t := by nlinarith [mul_pos hb ht0]
      have hbt : b * t ≠ 0 := (mul_pos hb ht0).ne'
      have hA : HasDerivAt (fun s => 1 + b * s) b t := by
        simpa using ((hasDerivAt_id t).const_mul b).const_add 1
      have hL := (hA.log h1.ne').const_mul α
      have hB : HasDerivAt (fun s => (b * s) ^ (2 / p)) (b * (2 / p * (b * t) ^ (2 / p - 1))) t := by
        have hm : HasDerivAt (fun s => b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
        have := hm.rpow_const (p := 2 / p) (Or.inl hbt)
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      have hd : HasDerivAt h (α * (b / (1 + b * t)) - p * (b * (2 / p * (b * t) ^ (2 / p - 1)))) t := by
        rw [hh]; exact hL.sub (hB.const_mul p)
      rw [hd.deriv]
      have hk := key_ineq hα0 hα1 hρ0.le hρ1.le (mul_pos hb ht0)
      have e1 : p * (b * (2 / p * (b * t) ^ (2 / p - 1))) = 2 * b * (b * t) ^ (2 / p - 1) := by
        field_simp
      have e2 : α * (b / (1 + b * t)) = b * (α / (1 + b * t)) := by ring
      rw [e1, e2]
      nlinarith [mul_le_mul_of_nonneg_left hk hb.le]
  intro x hx y hy hxy
  simp only
  rw [hq x hx, hq y hy]
  exact Real.exp_le_exp.2 (hanti hx hy hxy)

end NlsGge.Signed.WeightedAux
