import NlsGge.InfiniteVolume.Nls.Uniqueness.Scalar

set_option autoImplicit false

/-!
# NS-15, fixed-radius decay on a short interval

Source: `proof:NS-15`.  With `θ = 2/(p-2)`, `q = p/(2(p-2))`, `d = 1/(m+1)`, `σ_R = R^θ/4`,
`ε_R = e^{-σ_R}` and `z_R = y_R + ε_R`, the inequality of NS-19 gives `|z_R'| ≤ B_R z_R`
(`pointwise_bound`).  Integrating `log z_R` (`log_gronwall`) on a short interval `J` on which
`y_R` vanishes at one point, and bounding `∫_J B_R` with the averaged-energy bound
`∫_J E_R ≤ 4R²G`, gives `sup_J y_R ≤ exp(-R^θ/8)` (`fixed_radius_decay`).
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Nls.Uniqueness

/-- Absorption of the NS-19 right side into `B_R z_R`, with `z_R = y_R + e^{-σ}`. -/
theorem pointwise_bound {C R k σ Y X D Xq Xd : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hk : 0 < k)
    (hkσ : k ≤ σ) (hY : 0 ≤ Y) (hX : 0 ≤ X) (hXq : 0 ≤ Xq) (hXd : 0 ≤ Xd)
    (hD : |D| ≤ C / R * Y * (1 + Xq + (max 0 (Real.log (1 / Y))) ^ k) + C * Xd * Y +
      C * R ^ (-2 : ℤ) * Real.exp (-R) * X) :
    |D| ≤ (C / R * (1 + Xq) + C / R * σ ^ k + C * Xd +
      C * R ^ (-2 : ℤ) * Real.exp (-R) * Real.exp σ * X) * (Y + Real.exp (-σ)) := by
  have reg := regularization hk hkσ hY
  have hε : 0 < Real.exp (-σ) := Real.exp_pos _
  have he : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
  have ha : 0 ≤ C / R := div_nonneg hC hR.le
  have hc : 0 ≤ C * R ^ (-2 : ℤ) * Real.exp (-R) := by positivity
  set a := C / R
  set c := C * R ^ (-2 : ℤ) * Real.exp (-R)
  set ε := Real.exp (-σ)
  set Lk := (max 0 (Real.log (1 / Y))) ^ k
  have h1 : a * Y * (1 + Xq + Lk) ≤ a * (1 + Xq) * (Y + ε) + a * (σ ^ k * (Y + ε)) := by
    calc a * Y * (1 + Xq + Lk) = a * (1 + Xq) * Y + a * (Y * Lk) := by ring
      _ ≤ a * (1 + Xq) * (Y + ε) + a * (σ ^ k * (Y + ε)) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (mul_le_mul_of_nonneg_left reg ha)
  have h2 : C * Xd * Y ≤ C * Xd * (Y + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : c * X ≤ c * Real.exp σ * X * (Y + ε) := by
    have h0 : 0 ≤ Real.exp σ * Y := mul_nonneg (Real.exp_pos σ).le hY
    have : 1 ≤ Real.exp σ * (Y + ε) := by rw [mul_add, he]; linarith
    calc c * X = c * X * 1 := by ring
      _ ≤ c * X * (Real.exp σ * (Y + ε)) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hc hX)
      _ = c * Real.exp σ * X * (Y + ε) := by ring
  have e : (a * (1 + Xq) + a * σ ^ k + C * Xd + c * Real.exp σ * X) * (Y + ε) =
      a * (1 + Xq) * (Y + ε) + a * (σ ^ k * (Y + ε)) + C * Xd * (Y + ε) +
        c * Real.exp σ * X * (Y + ε) := by ring
  rw [e]
  linarith

/-- The exponent bookkeeping of `proof:NS-15`. -/
theorem exponent_facts {p : ℝ} {m : ℕ} (hp : 4 ≤ p) (hm : p - 2 < (m : ℝ) + 1) :
    0 < 2 / (p - 2) ∧ 2 / (p - 2) ≤ 1 ∧ 0 ≤ p / (2 * (p - 2)) ∧ p / (2 * (p - 2)) ≤ 1 ∧
      2 * (p / (2 * (p - 2))) = 1 + 2 / (p - 2) ∧ 0 ≤ 1 / ((m : ℝ) + 1) ∧
      1 / ((m : ℝ) + 1) ≤ 1 ∧ 2 * (1 / ((m : ℝ) + 1)) < 2 / (p - 2) ∧
      2 / (p - 2) * (p / 2) = 1 + 2 / (p - 2) := by
  have hp2 : 0 < p - 2 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : 0 < (m : ℝ) + 1 := by linarith
  refine ⟨div_pos two_pos hp2, by rw [div_le_one hp2]; linarith, by positivity,
    by rw [div_le_one (by positivity)]; linarith, by field_simp; ring, by positivity,
    by rw [div_le_one hm1]; linarith, ?_, by field_simp; ring⟩
  rw [mul_one_div, div_lt_div_iff_of_pos_left two_pos hm1 hp2]
  exact hm

/-- The final numerical comparison `α Δ + β ∫_J E_R ≤ R^θ/8`. -/
theorem sum_bound {C Δ G P Λ : ℝ} (hC : 0 ≤ C) (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hP : 2 ≤ P)
    (hΛ0 : 0 ≤ Λ) (hΛP : Λ ≤ P / 2) (h : 80 * (C * (Δ + G)) < 1) :
    (C + 2 * (C * P) + C * Λ) * Δ + (4 * G * (C * P) + 4 * G * (C * Λ) + 4 * G * C) ≤ P / 8 := by
  have p1 : 0 ≤ C * Δ := mul_nonneg hC hΔ
  have p2 : 0 ≤ C * Δ * P := mul_nonneg p1 (by linarith)
  have p3 : 0 ≤ C * Δ * Λ := mul_nonneg p1 hΛ0
  have hX : 0 ≤ C * (Δ + G) := mul_nonneg hC (by linarith)
  have e1 : (C + 2 * (C * P) + C * Λ) * Δ + (4 * G * (C * P) + 4 * G * (C * Λ) + 4 * G * C)
      = 4 * (C * (Δ + G)) * (1 + P + Λ) - (3 * (C * Δ) + 2 * (C * Δ * P) + 3 * (C * Δ * Λ)) := by
    ring
  have e2 : 4 * (C * (Δ + G)) * (1 + P + Λ) ≤ 4 * (C * (Δ + G)) * (2 * P) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : C * (Δ + G) * P ≤ (1 / 80) * P :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e4 : 4 * (C * (Δ + G)) * (2 * P) = 8 * (C * (Δ + G) * P) := by ring
  rw [e1]
  linarith

set_option maxHeartbeats 400000 in
/-- Fixed-radius decay on a short interval: if `y_R` vanishes at one point `s ∈ J` and
`∫_J E_R ≤ 4R²G` with `|J| + G < 1/(80C)`, then `y_R ≤ exp(-R^θ/8)` on `J`. -/
theorem fixed_radius_decay {p C R G τ₀ τ₁ s : ℝ} {m : ℕ} (hp : 4 ≤ p)
    (hm : p - 2 < (m : ℝ) + 1) (hC : 0 < C) (hR : 2 ≤ R)
    (hRk : p / 2 ≤ R ^ (2 / (p - 2)) / 4)
    (hRd : R ^ (2 * (1 / ((m : ℝ) + 1))) ≤ R ^ (2 / (p - 2)) / 2)
    (hR2 : 2 ≤ R ^ (2 / (p - 2)))
    {E : ℝ → ℝ≥0∞} {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y) (hEm : AEMeasurable E volume)
    (hEint : ∀ T : ℝ, 0 < T → (∫⁻ t in Icc (-T) T, E t) < ⊤)
    (hae : ∀ᵐ t : ℝ, E t < ⊤ ∧
      |deriv y t| ≤ C / R * y t * (1 + (E t).toReal ^ (p / (2 * (p - 2))) +
          (max 0 (Real.log (1 / y t))) ^ (p / 2)) +
        C * (E t).toReal ^ (1 / ((m : ℝ) + 1)) * y t +
        C * R ^ (-2 : ℤ) * Real.exp (-R) * (E t).toReal)
    (hy0 : ∀ t, 0 ≤ y t) (hτ : τ₀ < τ₁) (hs : s ∈ Icc τ₀ τ₁) (hys : y s = 0)
    (hG : 0 ≤ G) (hδ : (τ₁ - τ₀) + G < 1 / (80 * C))
    (hI : ∫⁻ t in Icc τ₀ τ₁, E t ≤ ENNReal.ofReal (4 * R ^ 2 * G)) :
    ∀ t ∈ Icc τ₀ τ₁, y t ≤ Real.exp (-(R ^ (2 / (p - 2)) / 8)) := by
  intro t ht
  obtain ⟨hθ0, hθ1, hq0, hq1, h2q, hd0, hd1, -, hθk⟩ := exponent_facts hp hm
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hk0 : 0 < p / 2 := by linarith
  set θ := 2 / (p - 2) with hθ
  set q := p / (2 * (p - 2)) with hq
  set d := 1 / ((m : ℝ) + 1) with hd
  set k := p / 2 with hk
  set P := R ^ θ with hP
  set σ := P / 4 with hσ
  set ε := Real.exp (-σ) with hε
  set lam : ℝ := R ^ (2 : ℝ) with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hR0 _
  have hlamR : lam = R ^ 2 := Real.rpow_two R
  set X : ℝ → ℝ := fun r => (E r).toReal with hX
  have hX0 : ∀ r, 0 ≤ X r := fun r => ENNReal.toReal_nonneg
  set c5 := C * R ^ (-2 : ℤ) * Real.exp (-R) * Real.exp σ with hc5
  have hc5n : 0 ≤ c5 := by positivity
  set α := C / R + C / R * σ ^ k + C / R * lam ^ q + C * lam ^ d with hα
  set β := C / R * lam ^ (q - 1) + C * lam ^ (d - 1) + c5 with hβ
  have hCR : 0 ≤ C / R := div_nonneg hC.le hR0.le
  have hβ0 : 0 ≤ β := by positivity
  set z : ℝ → ℝ := fun r => y r + ε with hz
  have hzC : ContDiff ℝ 1 z := hy.add contDiff_const
  have hzpos : ∀ r, 0 < z r := fun r => add_pos_of_nonneg_of_pos (hy0 r) (Real.exp_pos _)
  -- `|z'| ≤ (α + β X) z` almost everywhere
  have hBd : ∀ᵐ r : ℝ, |deriv z r| ≤ (α + β * X r) * z r := by
    filter_upwards [hae] with r hr
    have hdz : deriv z r = deriv y r := deriv_add_const ε
    rw [hdz]
    have h1 := pointwise_bound (σ := σ) hC.le hR0 hk0 hRk (hy0 r) (hX0 r)
      (Real.rpow_nonneg (hX0 r) q) (Real.rpow_nonneg (hX0 r) d) hr.2
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hzpos r).le)
    have sq := rpow_le_split hq0 hq1 (hX0 r) hlam0
    have sd := rpow_le_split hd0 hd1 (hX0 r) hlam0
    have t1 := mul_le_mul_of_nonneg_left sq hCR
    have t2 := mul_le_mul_of_nonneg_left sd hC.le
    simp only [hα, hβ, hX, hc5] at t1 t2 ⊢
    nlinarith [t1, t2]
  -- integrability of `X` on `J`
  have hXint : IntegrableOn X (Icc τ₀ τ₁) := by
    set T := |τ₀| + |τ₁| + 1
    have hT : 0 < T := by positivity
    have hsub : Icc τ₀ τ₁ ⊆ Icc (-T) T := Icc_subset_Icc
      (by linarith [neg_abs_le τ₀, abs_nonneg τ₁]) (by linarith [le_abs_self τ₁, abs_nonneg τ₀])
    exact integrable_toReal_of_lintegral_ne_top hEm.restrict
      (lt_of_le_of_lt (lintegral_mono_set hsub) (hEint T hT)).ne
  have hBint : IntegrableOn (fun r => α + β * X r) (Icc τ₀ τ₁) :=
    (continuous_const.integrableOn_Icc).add (hXint.const_mul β)
  have hlog := log_gronwall hzC hzpos hBint hBd hs ht
  have hzs : z s = ε := by simp only [hz, hys, zero_add]
  rw [hzs, hε, Real.log_exp] at hlog
  -- the integral of the majorant
  have hintX : ∫ r in Icc τ₀ τ₁, X r ≤ 4 * R ^ 2 * G := by
    have hfin : ∀ᵐ r ∂(volume.restrict (Icc τ₀ τ₁)), E r < ⊤ :=
      ae_restrict_of_ae (hae.mono fun r hr => hr.1)
    rw [hX, integral_toReal hEm.restrict hfin]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hI
  have hintB : ∫ r in Icc τ₀ τ₁, (α + β * X r) = α * (τ₁ - τ₀) + β * ∫ r in Icc τ₀ τ₁, X r := by
    rw [integral_add (continuous_const.integrableOn_Icc) (hXint.const_mul β), setIntegral_const,
      Real.volume_real_Icc_of_le hτ.le, smul_eq_mul, integral_const_mul]
    ring
  rw [hintB] at hlog
  -- numerical identities
  have hPpos : 0 < P := Real.rpow_pos_of_pos hR0 θ
  have hlamq : lam ^ q = R * P := by
    rw [hlam, ← Real.rpow_mul hR0.le, h2q, Real.rpow_add hR0, Real.rpow_one]
  have hlamd : lam ^ d = R ^ (2 * d) := by rw [hlam, ← Real.rpow_mul hR0.le]
  have hlamq1 : lam ^ (q - 1) * R ^ 2 = R * P := by
    rw [Real.rpow_sub_one hlam0.ne', ← hlamR, div_mul_cancel₀ _ hlam0.ne', hlamq]
  have hlamd1 : lam ^ (d - 1) * R ^ 2 = lam ^ d := by
    rw [Real.rpow_sub_one hlam0.ne', ← hlamR, div_mul_cancel₀ _ hlam0.ne']
  have hσk : σ ^ k ≤ R * P := by
    have h1 : σ ^ k ≤ P ^ k := Real.rpow_le_rpow (by positivity) (by linarith) hk0.le
    have h2 : P ^ k = R * P := by
      rw [hP, ← Real.rpow_mul hR0.le, hθk, Real.rpow_add hR0, Real.rpow_one]
    linarith
  have hσR : σ ≤ R := by
    have : P ≤ R := by
      have := Real.rpow_le_rpow_of_exponent_le hR1 hθ1
      rwa [Real.rpow_one] at this
    linarith
  have hc5R : c5 * R ^ 2 ≤ C := by
    have hz2 : R ^ (-2 : ℤ) * R ^ 2 = 1 := by
      rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (by positivity)]
    have hexp : Real.exp (-R) * Real.exp σ ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    calc c5 * R ^ 2 = C * (R ^ (-2 : ℤ) * R ^ 2) * (Real.exp (-R) * Real.exp σ) := by
          simp only [hc5]; ring
      _ ≤ C * 1 * 1 := by
          rw [hz2]; exact mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = C := by ring
  have hCR1 : C / R ≤ C := div_le_self hC.le hR1
  -- `α Δ + β ∫X ≤ P/8`
  set Δ := τ₁ - τ₀ with hΔ
  have hΔ0 : 0 < Δ := by linarith
  set Λ := lam ^ d with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛP : Λ ≤ P / 2 := by rw [hlamd]; exact hRd
  have hαb : α ≤ C + 2 * (C * P) + C * Λ := by
    have a1 : C / R * σ ^ k ≤ C * P := by
      calc C / R * σ ^ k ≤ C / R * (R * P) := mul_le_mul_of_nonneg_left hσk hCR
        _ = C * P := by field_simp
    have a2 : C / R * lam ^ q = C * P := by rw [hlamq]; field_simp
    simp only [hα]
    linarith
  have hβb : β * (4 * R ^ 2 * G) ≤ 4 * G * (C * P) + 4 * G * (C * Λ) + 4 * G * C := by
    have b1 : C / R * lam ^ (q - 1) * (4 * R ^ 2 * G) = 4 * G * (C * P) := by
      calc C / R * lam ^ (q - 1) * (4 * R ^ 2 * G)
          = 4 * G * (C / R * (lam ^ (q - 1) * R ^ 2)) := by ring
        _ = 4 * G * (C * P) := by rw [hlamq1]; field_simp
    have b2 : C * lam ^ (d - 1) * (4 * R ^ 2 * G) = 4 * G * (C * Λ) := by
      calc C * lam ^ (d - 1) * (4 * R ^ 2 * G) = 4 * G * (C * (lam ^ (d - 1) * R ^ 2)) := by ring
        _ = _ := by rw [hlamd1]
    have b3 : c5 * (4 * R ^ 2 * G) ≤ 4 * G * C := by
      have := mul_le_mul_of_nonneg_left hc5R (by positivity : (0 : ℝ) ≤ 4 * G)
      linarith
    have e : β * (4 * R ^ 2 * G) = C / R * lam ^ (q - 1) * (4 * R ^ 2 * G) +
        C * lam ^ (d - 1) * (4 * R ^ 2 * G) + c5 * (4 * R ^ 2 * G) := by simp only [hβ]; ring
    rw [e]; linarith
  have hβI : β * ∫ r in Icc τ₀ τ₁, X r ≤ β * (4 * R ^ 2 * G) :=
    mul_le_mul_of_nonneg_left hintX hβ0
  have hαΔ : α * Δ ≤ (C + 2 * (C * P) + C * Λ) * Δ := mul_le_mul_of_nonneg_right hαb hΔ0.le
  have hX0' : 80 * (C * (Δ + G)) < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 80 * C)).mp hδ
    calc 80 * (C * (Δ + G)) = (Δ + G) * (80 * C) := by ring
      _ < 1 := this
  have hsum := sum_bound hC.le hΔ0.le hG hR2 hΛ0 hΛP hX0'
  have hfinal : Real.log (z t) ≤ -(P / 8) := by
    linarith only [hlog, hαΔ, hβI, hβb, hsum, hσ]
  have hzt : z t ≤ Real.exp (-(P / 8)) := (Real.log_le_iff_le_exp (hzpos t)).mp hfinal
  have hyz : y t ≤ z t := le_add_of_nonneg_right (Real.exp_pos _).le
  linarith only [hyz, hzt]

end NlsGge.InfiniteVolume.Nls.Uniqueness
