import NlsGge.InfiniteVolume.Hierarchy.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.UniquenessGronwall

/-!
# HI-01 helpers (hard-chain, round 50)

1. `le_mul_exp_integral_of_abs_derivWithin_le`: the log-Grönwall step for a `C¹`-on-`J` function with
   the one-sided derivative `derivWithin z J` (the form produced by HI-14: `ContDiffOn ℝ 1 y (Icc a b)`,
   bound on `|derivWithin y (Icc a b) t|`).
2. `HI15InterpolationStatement`: the exact approved statement of HI-15's interpolation assertion

   `comparison_of_HI15` is the named conditional helper producing the comparison input
   `√y ‖f‖_{H^{j+d}} ≤ C' y √X ((1+log X)^{2d} + log_+^{2d}(1/y))` of `proof:HI-01`

   `1 + log(M/b)` with `0 < b ≤ M`; `log_+(1/y)` is `max 0 (−log y)` (source: `log_+ 0 = 0`).
   The remaining source inputs (`c_j b² ≤ y ≤ C_L b²` from HI-14's comparison, `ρ^{-d} ≤ A√X`,
   `log M ≤ A(1+log X)` from HI-15's weight shift + the adaptive bound, `log C_L ≤ A(1+log X)`)
   enter as explicit numerical hypotheses.  `hi15_interpolation_statement` records that the compiled
   (uncertified) HI-15 theorem provides the hypothesis.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

/-! ## 1. log-Grönwall with `derivWithin` -/

theorem le_mul_exp_integral_of_abs_derivWithin_le {z lam : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hz : ContDiffOn ℝ 1 z (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < z t)
    (hlam : IntegrableOn lam (Icc a b))
    (hle : ∀ᵐ t ∂volume, t ∈ Icc a b → |derivWithin z (Icc a b) t| ≤ lam t * z t) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, z t ≤ z s * Real.exp (∫ x in Icc a b, lam x) := by
  intro s hs t ht
  set z' := derivWithin z (Icc a b) with hz'def
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hzc : ContinuousOn z (Icc a b) := hz.continuousOn
  have hz'c : ContinuousOn z' (Icc a b) :=
    hz.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hfc : ContinuousOn (fun x => z' x / z x) (uIcc s t) :=
    (hz'c.mono hsub).div (hzc.mono hsub) fun x hx => (hpos x (hsub hx)).ne'
  have hlogc : ContinuousOn (fun y => Real.log (z y)) (uIcc s t) :=
    (hzc.mono hsub).log fun x hx => (hpos x (hsub hx)).ne'
  have hderiv : ∀ x ∈ Ioo (min s t) (max s t),
      HasDerivAt (fun y => Real.log (z y)) (z' x / z x) x := by
    intro x hx
    have hxJ : x ∈ Ioo a b := by
      constructor
      · exact lt_of_le_of_lt (le_min hs.1 ht.1) hx.1
      · exact lt_of_lt_of_le hx.2 (max_le hs.2 ht.2)
    have hn : Icc a b ∈ nhds x := Icc_mem_nhds hxJ.1 hxJ.2
    have hd : DifferentiableAt ℝ z x :=
      ((hz.differentiableOn one_ne_zero) x (Ioo_subset_Icc_self hxJ)).differentiableAt hn
    have hdz : HasDerivAt z (z' x) x := by
      rw [hz'def, derivWithin_of_mem_nhds hn]; exact hd.hasDerivAt
    exact hdz.log (hpos x (Ioo_subset_Icc_self hxJ)).ne'
  have hftc : ∫ x in s..t, z' x / z x = Real.log (z t) - Real.log (z s) := by
    rcases le_total s t with hst | hst
    · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => Real.log (z y)) hst ?_ ?_
        hfc.intervalIntegrable
      · simpa [uIcc_of_le hst] using hlogc
      · intro x hx; exact hderiv x (by simpa [hst] using hx)
    · rw [intervalIntegral.integral_symm]
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => Real.log (z y)) hst
        (by simpa [uIcc_of_ge hst] using hlogc)
        (fun x hx => hderiv x (by simpa [hst] using hx)) (hfc.intervalIntegrable).symm
      rw [this]; ring
  have hnn : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ lam x := by
    filter_upwards [hle] with x hx hxJ
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hx hxJ)) (hpos x hxJ)
  have hbound : |∫ x in s..t, z' x / z x| ≤ ∫ x in Icc a b, lam x := by
    rw [← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : IntegrableOn (fun x => ‖z' x / z x‖) (uIoc s t) :=
      ((hfc.norm).integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
    have hJ : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans hsub
    calc ∫ x in uIoc s t, ‖z' x / z x‖ ≤ ∫ x in uIoc s t, lam x := by
          refine setIntegral_mono_on_ae hint (hlam.mono_set hJ) measurableSet_uIoc ?_
          filter_upwards [hle] with x hx hxs
          have hxJ := hJ hxs
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos x hxJ), div_le_iff₀ (hpos x hxJ)]
          exact hx hxJ
      _ ≤ ∫ x in Icc a b, lam x :=
          setIntegral_mono_set hlam (by
            rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
            exact hnn.mono fun x hx hxJ => hx hxJ) (Filter.Eventually.of_forall hJ)
  have hlt : Real.log (z t) ≤ Real.log (z s) + ∫ x in Icc a b, lam x := by
    have := (le_abs_self _).trans hbound
    rw [hftc] at this
    linarith
  calc z t = Real.exp (Real.log (z t)) := (Real.exp_log (hpos t ht)).symm
    _ ≤ Real.exp (Real.log (z s) + ∫ x in Icc a b, lam x) := Real.exp_le_exp.mpr hlt
    _ = z s * Real.exp (∫ x in Icc a b, lam x) := by rw [Real.exp_add, Real.exp_log (hpos s hs)]

/-! ## 2. the comparison input from HI-15 -/

/-- the exact approved statement of HI-15's interpolation assertion -/
def HI15InterpolationStatement : Prop :=
  ∀ (j d : ℕ) (hd : 1 ≤ d) (aH : ℝ) (haH : 2 < aH),
    ∃ C : ℝ, 0 < C ∧
      ∀ rho : ℝ, 0 < rho → rho ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
      ∀ hM : shiftedFactorialNormSq j aH rho f hf < ⊤,
      let b := sobolevBaseline j f
      let M := finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩
      0 < b → b ≤ M →
        sobolevBaseline (j + d) f ≤
          C * rho ^ (-(d : ℤ)) * b * (1 + Real.log (M / b)) ^ (2 * d)

/-- the compiled (not yet certified) HI-15 theorem provides the hypothesis -/
theorem hi15_interpolation_statement : HI15InterpolationStatement :=
  fun j d hd aH haH => factorial_interpolation_fixed_sobolev_baseline j d hd aH haH

/-- pure inequality: interpolation bound + norm comparisons give the comparison input -/
theorem comparison_of_interpolation_bound (d : ℕ) {N b M y X rho C A cj CL : ℝ}
    (hinterp : N ≤ C * rho ^ (-(d : ℤ)) * b * (1 + Real.log (M / b)) ^ (2 * d))
    (hb : 0 < b) (hbM : b ≤ M) (hC : 0 ≤ C) (hA : 0 ≤ A) (hrho : 0 < rho) (hX : 1 ≤ X)
    (hcj : 0 < cj) (hylo : cj * b ^ 2 ≤ y) (hyhi : y ≤ CL * b ^ 2) (hCL : 1 ≤ CL)
    (hrhoX : rho ^ (-(d : ℤ)) ≤ A * Real.sqrt X)
    (hMX : Real.log M ≤ A * (1 + Real.log X)) (hCLX : Real.log CL ≤ A * (1 + Real.log X)) :
    Real.sqrt y * N ≤ C * A / Real.sqrt cj * ((1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d)) *
      y * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) + (max 0 (-Real.log y)) ^ (2 * d)) := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hylo
  have hM0 : 0 < M := lt_of_lt_of_le hb hbM
  have hP : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  set P := 1 + Real.log X with hPdef
  set ℓ := max 0 (-Real.log y) with hℓ
  have hℓ0 : 0 ≤ ℓ := le_max_left _ _
  -- `1 + log(M/b) ∈ [1, (1+2A)(P + ℓ)]`
  have hlogMb0 : 0 ≤ Real.log (M / b) := Real.log_nonneg ((one_le_div hb).mpr hbM)
  have hlogb : -Real.log b ≤ (1 / 2) * Real.log CL + (1 / 2) * ℓ := by
    -- `b² ≥ y / CL`
    have hb2 : y / CL ≤ b ^ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hl := Real.log_le_log (by positivity) hb2
    rw [Real.log_div hy0.ne' (by linarith), Real.log_pow] at hl
    have : -Real.log y ≤ ℓ := le_max_right _ _
    push_cast at hl
    linarith
  have hup : 1 + Real.log (M / b) ≤ (1 + 2 * A) * (P + ℓ) := by
    rw [Real.log_div hM0.ne' hb.ne']
    have h1 : (1 / 2) * Real.log CL ≤ (1 / 2) * (A * P) := by linarith
    nlinarith
  have hpow : (1 + Real.log (M / b)) ^ (2 * d) ≤ (1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d) * (P ^ (2 * d) + ℓ ^ (2 * d)) := by
    have hPl : P + ℓ ≤ 2 * max P ℓ := by
      have := le_max_left P ℓ; have := le_max_right P ℓ; linarith
    have hmax : (max P ℓ) ^ (2 * d) ≤ P ^ (2 * d) + ℓ ^ (2 * d) := by
      rcases le_total P ℓ with h | h
      · rw [max_eq_right h]; have : 0 ≤ P ^ (2 * d) := by positivity
        linarith
      · rw [max_eq_left h]; have : 0 ≤ ℓ ^ (2 * d) := by positivity
        linarith
    calc (1 + Real.log (M / b)) ^ (2 * d) ≤ ((1 + 2 * A) * (P + ℓ)) ^ (2 * d) :=
          pow_le_pow_left₀ (by linarith) hup _
      _ ≤ ((1 + 2 * A) * (2 * max P ℓ)) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hPl (by linarith)) _
      _ = (1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d) * (max P ℓ) ^ (2 * d) := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
  -- `√y · b ≤ y / √cj`
  have hyb : Real.sqrt y * b ≤ y / Real.sqrt cj := by
    have hb2 : b ≤ Real.sqrt y / Real.sqrt cj := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hcj), ← Real.sqrt_sq hb.le, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc Real.sqrt y * b ≤ Real.sqrt y * (Real.sqrt y / Real.sqrt cj) :=
          mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg _)
      _ = y / Real.sqrt cj := by
          rw [← mul_div_assoc, Real.mul_self_sqrt hy0.le]
  have hrho0 : 0 ≤ rho ^ (-(d : ℤ)) := zpow_nonneg hrho.le _
  have hL0 : 0 ≤ (1 + Real.log (M / b)) ^ (2 * d) := by positivity
  calc Real.sqrt y * N ≤ Real.sqrt y * (C * rho ^ (-(d : ℤ)) * b * (1 + Real.log (M / b)) ^ (2 * d)) :=
        mul_le_mul_of_nonneg_left hinterp (Real.sqrt_nonneg _)
    _ = C * rho ^ (-(d : ℤ)) * (Real.sqrt y * b) * (1 + Real.log (M / b)) ^ (2 * d) := by ring
    _ ≤ C * (A * Real.sqrt X) * (y / Real.sqrt cj) *
          ((1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d) * (P ^ (2 * d) + ℓ ^ (2 * d))) := by
        gcongr
    _ = _ := by ring

/-- **named conditional helper on HI-15**: the comparison input of `proof:HI-01` -/
theorem comparison_of_HI15 (hHI15 : HI15InterpolationStatement) (j d : ℕ) (hd : 1 ≤ d) (aH : ℝ)
    (haH : 2 < aH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A cj CL y X : ℝ), 0 ≤ A → 0 < cj → 1 ≤ CL → 1 ≤ X →
      ∀ rho : ℝ, 0 < rho → rho ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
      ∀ hM : shiftedFactorialNormSq j aH rho f hf < ⊤,
      0 < sobolevBaseline j f →
      sobolevBaseline j f ≤ finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩ →
      cj * sobolevBaseline j f ^ 2 ≤ y → y ≤ CL * sobolevBaseline j f ^ 2 →
      rho ^ (-(d : ℤ)) ≤ A * Real.sqrt X →
      Real.log (finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩) ≤ A * (1 + Real.log X) →
      Real.log CL ≤ A * (1 + Real.log X) →
        Real.sqrt y * sobolevBaseline (j + d) f ≤
          C * A / Real.sqrt cj * ((1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d)) *
            y * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) + (max 0 (-Real.log y)) ^ (2 * d)) := by
  obtain ⟨C, hC, hI⟩ := hHI15 j d hd aH haH
  refine ⟨C, hC, fun A cj CL y X hA hcj hCL hX rho hrho hrho1 f hf hc hM hb hbM hylo hyhi hrhoX hMX hCLX => ?_⟩
  exact comparison_of_interpolation_bound d (hI rho hrho hrho1 f hf hc hM hb hbM) hb hbM hC.le hA hrho
    hX hcj hylo hyhi hCL hrhoX hMX hCLX

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
