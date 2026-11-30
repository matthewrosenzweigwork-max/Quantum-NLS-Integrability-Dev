import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinalAux

/-!
# HI-14: the final constant `C_L` and the scalar inequality (hard-chain, round 68)

`CLfun` is the explicit constant `1 + (2 + K₁ + C'K₁^j) + (A₁ + B) + 2 B Q₁ + 2√2 B Q₂` built from the coefficient bounds
`K_L` (`K₁ = (C_r+1)K_L`), `Kt_L`, `A₁ = c_j⁻¹ (C_r' Kt_L + 2 C_c K_L M_L)`, `B = c₀ K_L^j` and the forcing constants
`Q₁, Q₂` (static's `Fout_Hj_bound`, `Fin_Hj_bound`); `CLfun_SP`: it is subpolynomial.  `final_numeric`: the scalar
step from the per-time derivative bound and the forcing bounds to HI-14's displayed inequality.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy

/-- the final constant -/
def CLfun (j : ℕ) (cj C' Cr Cr' Cc c0 : ℝ) (KL Kt Q1 Q2 : ℕ → ℝ) (L : ℕ) : ℝ :=
  1 + (2 + (Cr + 1) * KL L + C' * ((Cr + 1) * KL L) ^ j) +
    (cj⁻¹ * (Cr' * Kt L + Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j)) + c0 * KL L ^ j) +
    2 * (c0 * KL L ^ j) * Q1 L + 2 * Real.sqrt 2 * (c0 * KL L ^ j) * Q2 L

theorem CLfun_SP (j : ℕ) {cj C' Cr Cr' Cc c0 : ℝ} (hcj : 0 < cj) (hC' : 0 ≤ C') (hCr : 0 ≤ Cr) (hCr' : 0 ≤ Cr')
    (hCc : 0 ≤ Cc) (hc0 : 0 ≤ c0) {KL Kt Q1 Q2 : ℕ → ℝ} (hK : SP KL) (hKt : SP Kt) (hQ1 : SP Q1) (hQ2 : SP Q2) :
    SP (CLfun j cj C' Cr Cr' Cc c0 KL Kt Q1 Q2) := by
  have hK1 : SP (fun L => (Cr + 1) * KL L) := hK.const_mul (by linarith)
  have hK1j : SP (fun L => ((Cr + 1) * KL L) ^ j) := hK1.pow j
  have hM : SP (fun L => 1 + C' * ((Cr + 1) * KL L) ^ j) := (SP.const zero_le_one).add (hK1j.const_mul hC')
  have h2 : SP (fun L => 2 + (Cr + 1) * KL L + C' * ((Cr + 1) * KL L) ^ j) :=
    ((SP.const (by norm_num : (0 : ℝ) ≤ 2)).add hK1).add (hK1j.const_mul hC')
  have hKKM : SP (fun L => Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j)) :=
    ((hK.const_mul (by norm_num : (0 : ℝ) ≤ 2)).const_mul hCc).mul hM
  have hA : SP (fun L => cj⁻¹ * (Cr' * Kt L + Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j))) :=
    ((hKt.const_mul hCr').add hKKM).const_mul (inv_nonneg.mpr hcj.le)
  have hB : SP (fun L => c0 * KL L ^ j) := (hK.pow j).const_mul hc0
  have hAB := hA.add hB
  have hBQ1 : SP (fun L => 2 * (c0 * KL L ^ j) * Q1 L) := (hB.const_mul (by norm_num : (0 : ℝ) ≤ 2)).mul hQ1
  have hBQ2 : SP (fun L => 2 * Real.sqrt 2 * (c0 * KL L ^ j) * Q2 L) :=
    (hB.const_mul (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)).mul hQ2
  have := ((((SP.const zero_le_one).add h2).add hAB).add hBQ1).add hBQ2
  exact this

/-- the scalar step -/
theorem final_numeric {Y H3 HF X Q1 Q2 S A1 B CL D : ℝ} (hY : 0 ≤ Y) (hH3 : 0 ≤ H3) (hX : 0 ≤ X) (hS : 0 < S)
    (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2) (hB : 0 ≤ B) (hHF0 : 0 ≤ HF)
    (hHF : HF ≤ 2 * (Q1 * X) + 2 * ((Q2 / S) ^ 2 * H3))
    (hD : |D| ≤ A1 * Y + 2 * B * Real.sqrt Y * Real.sqrt HF)
    (hc1 : A1 + B ≤ CL) (hc2 : 2 * B * Q1 ≤ CL) (hc3 : 2 * Real.sqrt 2 * B * Q2 ≤ CL) :
    |D| ≤ CL * Y + CL / S * Real.sqrt Y * Real.sqrt H3 + CL * X := by
  set s := Real.sqrt Y with hs
  set P := Q2 / S * Real.sqrt H3 with hP
  set r := Real.sqrt (2 * Q1 * X) with hr
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hP0 : 0 ≤ P := by positivity
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hss : s ^ 2 = Y := Real.sq_sqrt hY
  have hrr : r ^ 2 = 2 * Q1 * X := Real.sq_sqrt (by positivity)
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hPP : P ^ 2 = (Q2 / S) ^ 2 * H3 := by rw [hP, mul_pow, Real.sq_sqrt hH3]
  -- `√HF ≤ r + √2 P`
  have hW : Real.sqrt HF ≤ r + Real.sqrt 2 * P := by
    have hW0 : 0 ≤ r + Real.sqrt 2 * P := by positivity
    have hsq : HF ≤ (r + Real.sqrt 2 * P) ^ 2 := by
      have : (r + Real.sqrt 2 * P) ^ 2 = r ^ 2 + 2 * Real.sqrt 2 * r * P + Real.sqrt 2 ^ 2 * P ^ 2 := by ring
      rw [this, hrr, h22, hPP]
      nlinarith [mul_nonneg (mul_nonneg hs2 hr0) hP0]
    calc Real.sqrt HF ≤ Real.sqrt ((r + Real.sqrt 2 * P) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r + Real.sqrt 2 * P := Real.sqrt_sq hW0
  have hamgm : 2 * s * r ≤ Y + 2 * Q1 * X := by nlinarith [sq_nonneg (s - r)]
  have h1 : 2 * B * s * Real.sqrt HF ≤ B * Y + 2 * B * Q1 * X + 2 * Real.sqrt 2 * B * Q2 / S * (s * Real.sqrt H3) := by
    have := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2 * B * s)
    have e : 2 * Real.sqrt 2 * B * Q2 / S * (s * Real.sqrt H3) = 2 * B * s * (Real.sqrt 2 * P) := by
      rw [hP]; field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hamgm hB]
  have h3 : 2 * Real.sqrt 2 * B * Q2 / S * (s * Real.sqrt H3) ≤ CL / S * s * Real.sqrt H3 := by
    have hsH : 0 ≤ s * Real.sqrt H3 := mul_nonneg hs0 (Real.sqrt_nonneg _)
    rw [mul_assoc (CL / S)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc3 hS.le) hsH
  have hYc : (A1 + B) * Y ≤ CL * Y := mul_le_mul_of_nonneg_right hc1 hY
  have hXc : 2 * B * Q1 * X ≤ CL * X := mul_le_mul_of_nonneg_right hc2 hX
  nlinarith

end NlsGge.InfiniteVolume.Hierarchy
