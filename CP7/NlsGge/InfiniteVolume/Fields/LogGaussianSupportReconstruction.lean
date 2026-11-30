import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights

/-! Smooth Fourier reconstruction on the logarithmic coefficient carrier.
The comparison below changes only an auxiliary polynomial exponent; the same
reference symbol, geometric radius, and every physical Fourier coefficient are retained. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff

namespace NlsGge.Thermodynamic.LogReconstruction
open NlsGge.InfiniteVolume NlsGge.Signed

/-- A coarse polynomial majorant, used only to place coefficients in an existing
smooth Fourier reconstruction domain. -/
theorem logWeightL_le_polynomial (r : ℝ) :
    logWeightL r ≤ (Real.exp 1 + 1) * (1 + r ^ 2) := by
  have h := Real.log_le_self (by positivity : 0 ≤ Real.exp 1 + |r|)
  have he := Real.exp_pos (1 : ℝ)
  have ha : |r| ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (|r| - 1), sq_abs r]
  unfold logWeightL
  nlinarith [mul_nonneg he.le (sq_nonneg r)]

/-- Every real logarithmic power has a polynomial majorant. -/
theorem logWeightL_rpow_le_polynomial (q r : ℝ) :
    logWeightL r ^ q ≤ (Real.exp 1 + 1) ^ |q| * (1 + r ^ 2) ^ |q| := by
  calc
    logWeightL r ^ q ≤ logWeightL r ^ |q| :=
      Real.rpow_le_rpow_of_exponent_le (one_le_logWeightL r) (le_abs_self q)
    _ ≤ ((Real.exp 1 + 1) * (1 + r ^ 2)) ^ |q| :=
      Real.rpow_le_rpow (logWeightL_pos r).le (logWeightL_le_polynomial r) (abs_nonneg q)
    _ = _ := Real.mul_rpow (by positivity) (by positivity)

/-- A fixed polynomially weaker Sobolev weight is controlled by the logarithmic
weight at every frequency, for every real q. -/
theorem sobolevWeight_le_logWeight (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (q r : ℝ) :
    (sobolevWeight S hS (|q| + 1 / 2)).toFun r ≤
      (Real.exp 1 + 1) ^ |q| * (logSobolevWeight S hS q).toFun r := by
  have hb : 0 < 1 + r ^ 2 := by positivity
  have hl := logWeightL_pos r
  have hp := logWeightL_rpow_le_polynomial q r
  have he : (1 + r ^ 2) ^ (-(|q| + 1 / 2)) =
      (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) / (1 + r ^ 2) ^ |q| := by
    rw [← Real.rpow_sub hb]
    congr 1
    ring
  have he' : logWeightL r ^ (-q) = (logWeightL r ^ q)⁻¹ := Real.rpow_neg hl.le _
  change S r * (1 + r ^ 2) ^ (-(|q| + 1 / 2)) ≤ _
  dsimp only [logSobolevWeight]
  rw [he, he']
  have hden : 0 < (1 + r ^ 2) ^ |q| := Real.rpow_pos_of_pos hb _
  have hlog : 0 < logWeightL r ^ q := Real.rpow_pos_of_pos hl _
  have hh : 1 / (1 + r ^ 2) ^ |q| ≤
      (Real.exp 1 + 1) ^ |q| / logWeightL r ^ q := by
    apply (div_le_div_iff₀ hden hlog).mpr
    simpa only [one_mul] using hp
  calc
    S r * ((1 + r ^ 2) ^ (-(1 / 2 : ℝ)) / (1 + r ^ 2) ^ |q|) =
        (S r * (1 + r ^ 2) ^ (-(1 / 2 : ℝ))) * (1 / (1 + r ^ 2) ^ |q|) := by ring
    _ ≤ (S r * (1 + r ^ 2) ^ (-(1 / 2 : ℝ))) *
        ((Real.exp 1 + 1) ^ |q| / logWeightL r ^ q) :=
      mul_le_mul_of_nonneg_left hh
        (mul_nonneg (hS r).le (Real.rpow_nonneg hb.le _))
    _ = _ := by ring

/-- The inverse logarithmic weight has every polynomial lattice moment. -/
theorem summable_pow_div_logWeight {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ) {T : ℝ} (hT : 0 < T)
    (k : ℕ) :
    Summable (fun n : ℤ => freq T n ^ (2 * k) /
      (logSobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) q).toFun (freq T n)) := by
  have hs := (summable_pow_div_convexWeight hp hb hsc (|q| + 1 / 2) hT k).mul_left
    ((Real.exp 1 + 1) ^ |q|)
  apply Summable.of_nonneg_of_le (fun n => by
    exact div_nonneg (by rw [pow_mul]; positivity)
      ((logSobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) q).nonneg _)) (fun n => ?_) hs
  have hcmp := sobolevWeight_le_logWeight (evenSeries sc) (hsc.evenSeries_pos hp) q (freq T n)
  have hpos := (convexSobolevWeight hp hsc (|q| + 1 / 2)).pos (freq T n)
  have hlpos := (logSobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) q).pos (freq T n)
  have hinv : 1 / (logSobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) q).toFun (freq T n) ≤
      (Real.exp 1 + 1) ^ |q| / (convexSobolevWeight hp hsc (|q| + 1 / 2)).toFun (freq T n) := by
    apply (div_le_div_iff₀ hlpos hpos).mpr
    simpa only [one_mul, convexSobolevWeight] using hcmp
  have h := mul_le_mul_of_nonneg_left hinv (show 0 ≤ freq T n ^ (2 * k) by rw [pow_mul]; positivity)
  dsimp only [convexSobolevWeight, sobolevWeight] at h
  convert h using 1 <;> ring

/-- All derivative Fourier series of a logarithmic-space sequence are absolutely
summable. This proof uses the convergent weighted sums directly. -/
theorem summable_norm_mul_pow_freq {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ) {T : ℝ} (hT : 0 < T)
    (c : LogWeightedCircle (evenSeries sc) (hsc.evenSeries_pos hp) q T) (k : ℕ) :
    Summable (fun n : ℤ => ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k) := by
  let w := logSobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) q
  have hw := NlsGge.Pilot.weightedHilbert_hasSum (fun n : ℤ => w.toFun (freq T n)) c
  have hinv := summable_pow_div_logWeight hp hb hsc q hT k
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hw.summable.add hinv).mul_left (1 / 2 : ℝ))
  have hwp : 0 < w.toFun (freq T n) := w.pos _
  have he2 : freq T n ^ (2 * k) = (|freq T n| ^ k) ^ 2 := by
    rw [pow_mul, ← sq_abs (freq T n), ← pow_mul, mul_comm 2 k, pow_mul]
  rw [he2]
  have hsq := div_nonneg (sq_nonneg
    (w.toFun (freq T n) * ‖(c : ℤ → ℂ) n‖ - |freq T n| ^ k)) hwp.le
  have he : (w.toFun (freq T n) * ‖(c : ℤ → ℂ) n‖ - |freq T n| ^ k) ^ 2 /
      w.toFun (freq T n) =
      w.toFun (freq T n) * ‖(c : ℤ → ℂ) n‖ ^ 2 +
        (|freq T n| ^ k) ^ 2 / w.toFun (freq T n) -
          2 * (‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k) := by
    field_simp
    ring
  rw [he] at hsq
  linarith only [hsq]

/-- The convergent physical Fourier series of a logarithmic-space sequence is smooth. -/
theorem fourierSeriesTsum_contDiff {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ) {T : ℝ} (hT : 0 < T)
    (c : LogWeightedCircle (evenSeries sc) (hsc.evenSeries_pos hp) q T) :
    ContDiff ℝ ∞ (fourierSeriesTsum T (c : ℤ → ℂ)) := by
  rw [fourierSeriesTsum_eq]
  exact contDiff_tsum (N := ⊤)
    (v := fun k n => ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k * (Real.sqrt T)⁻¹)
    (fun n => fourierTerm_contDiff T _ n)
    (fun k _ => (summable_norm_mul_pow_freq hp hb hsc q hT c k).mul_right _)
    (fun k n x _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fourierTerm]
      exact le_of_eq (by ring))

open AddCircle MeasureTheory in
/-- Continuous periodic fields with absolutely summable orthonormal Fourier
coefficients equal their physical Fourier reconstruction. -/
theorem fourierSeriesTsum_realizes {T : ℝ} (hT : 0 < T) (u : ℝ → ℂ)
    (hcont : Continuous u) (hper : Function.Periodic u T)
    (c : ℤ → ℂ) (hc : c = periodicFourierCoeff T u)
    (hs : Summable (fun n => ‖c n‖)) : fourierSeriesTsum T c = u := by
  have : Fact (0 < T) := ⟨hT⟩
  have hsq : ((Real.sqrt T : ℝ) : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
  let f : C(AddCircle T, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
  have hf : ∀ x : ℝ, f (x : AddCircle T) = u x := fun x => Function.Periodic.lift_coe hper x
  have hcoef : ∀ n : ℤ, fourierCoeff f n = (((Real.sqrt T : ℝ) : ℂ))⁻¹ * c n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add]
    have hint : ∫ x in (0 : ℝ)..T, @fourier T (-n) (x : AddCircle T) • f (x : AddCircle T) =
        ∫ x in (0 : ℝ)..T, u x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [hf, fourier_coe_apply, smul_eq_mul]
      rw [mul_comm]
      congr 2
      unfold freq
      push_cast
      field_simp
    rw [hint, hc]
    have hinv : (((Real.sqrt T : ℝ) : ℂ))⁻¹ * (((Real.sqrt T : ℝ) : ℂ))⁻¹ = 1 / (T : ℂ) := by
      rw [← mul_inv, ← sq, hsq, one_div]
    unfold periodicFourierCoeff
    rw [Complex.real_smul]
    push_cast
    rw [← mul_assoc, hinv]
  have hsumf : Summable (fourierCoeff f) := by
    exact (hs.of_norm.mul_left _).congr (fun n => (hcoef n).symm)
  funext x
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumf (x : AddCircle T)
  rw [hf x] at hpt
  have hterm : ∀ i : ℤ, fourierCoeff f i • fourier i (x : AddCircle T) =
      c i * ((((Real.sqrt T : ℝ) : ℂ))⁻¹ *
        Complex.exp (Complex.I * (freq T i : ℝ) * (x : ℝ))) := by
    intro i
    rw [hcoef, smul_eq_mul, fourier_coe_apply]
    have he : Complex.exp (2 * Real.pi * Complex.I * i * x / T) =
        Complex.exp (Complex.I * (freq T i : ℝ) * (x : ℝ)) := by
      congr 1
      unfold freq
      push_cast
      ring
    rw [he]
    ring
  simp_rw [hterm] at hpt
  exact hpt.tsum_eq

end NlsGge.Thermodynamic.LogReconstruction
