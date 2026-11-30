import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization

/-! Reconstruction on the actual containing cell for supported fields.  The
periodic reconstruction is identified only within that cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory AddCircle Set
open scoped ContDiff Topology
namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed

/-- Compact support inside a cell identifies its line integral with the cell integral. -/
theorem supported_integral_eq_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a T : ℝ} (hT : 0 < T)
    (hs : tsupport f ⊆ Ioo a (a + T)) :
    (∫ x : ℝ, f x) = ∫ x in a..a + T, f x := by
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + T)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact image_eq_zero_of_notMem_tsupport
    (fun hf => hx ⟨(hs hf).1, (hs hf).2.le⟩)

/-- Absolute Fourier summability reconstructs a continuous supported field on
its containing cell, using the same orthonormal cell coefficients. -/
theorem fourierSeriesTsum_supported_cell {T a : ℝ} (hT : 0 < T)
    {f : ℝ → ℂ} (hf : Continuous f) (hs : tsupport f ⊆ Ioo a (a + T))
    (c : ℤ → ℂ) (hc : c = cellFourierCoeff T f)
    (hcs : Summable (fun n => ‖c n‖)) :
    ∀ x ∈ Ioo a (a + T), fourierSeriesTsum T c x = f x := by
  let : Fact (0 < T) := ⟨hT⟩
  have ha : f a = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hs h).1)
  have hb : f (a + T) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (a + T)) (hs h).2)
  let F : C(AddCircle T, ℂ) :=
    ⟨liftIco T a f, liftIco_continuous (ha.trans hb.symm) hf.continuousOn⟩
  have hF (x : ℝ) (hx : x ∈ Ioo a (a + T)) : F (x : AddCircle T) = f x :=
    liftIco_coe_apply (Ioo_subset_Ico_self hx)
  have hsq : (Real.sqrt T : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
  have hcoef (n : ℤ) : fourierCoeff F n = (Real.sqrt T : ℂ)⁻¹ * c n := by
    rw [fourierCoeff_eq_intervalIntegral F n a]
    have hint : (∫ x in a..a + T, fourier (-n) (x : AddCircle T) • F (x : AddCircle T)) =
        ∫ x in a..a + T, f x * Complex.exp (-(Complex.I * (freq T n : ℂ) * (x : ℂ))) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith : a ≤ a + T)
      intro x hx
      dsimp only
      rw [hF x hx, smul_eq_mul, mul_comm]
      congr 1
      simp only [fourier_coe_apply]
      congr 1
      unfold freq
      push_cast
      ring
    rw [hint, ← supported_integral_eq_interval hT (tsupport_mul_subset_left.trans hs), hc]
    unfold cellFourierCoeff
    rw [Complex.real_smul, ← mul_assoc, ← mul_inv, ← sq, hsq]
    push_cast
    rw [one_div]
  have hsum : Summable (fourierCoeff F) :=
    (hcs.of_norm.mul_left _).congr (fun n => (hcoef n).symm)
  intro x hx
  have hpoint := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle T)
  rw [hF x hx] at hpoint
  have hterm (n : ℤ) : fourierCoeff F n • fourier n (x : AddCircle T) =
      c n * ((Real.sqrt T : ℂ)⁻¹ * Complex.exp (Complex.I * (freq T n : ℂ) * (x : ℂ))) := by
    rw [hcoef, smul_eq_mul, fourier_coe_apply]
    have he : Complex.exp (2 * Real.pi * Complex.I * n * x / T) =
        Complex.exp (Complex.I * (freq T n : ℂ) * (x : ℂ)) := by
      congr 1
      unfold freq
      push_cast
      ring
    rw [he]
    ring
  simp_rw [hterm] at hpoint
  exact hpoint.tsum_eq

/-- Logarithmic Hilbert coefficients reconstruct the same field inside its
containing cell, without claiming a global identity for a periodic extension. -/
theorem log_fourierSeriesTsum_supported_cell {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ)
    {T a : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : tsupport f ⊆ Ioo a (a + T))
    (c : LogWeightedCircle (evenSeries sc) (hsc.evenSeries_pos hp) q T)
    (hc : (c : ℤ → ℂ) = cellFourierCoeff T f) :
    ∀ x ∈ Ioo a (a + T), fourierSeriesTsum T (c : ℤ → ℂ) x = f x := by
  have hsum := LogReconstruction.summable_norm_mul_pow_freq hp hb hsc q hT c 0
  simp only [pow_zero, mul_one] at hsum
  exact fourierSeriesTsum_supported_cell hT hf hs _ hc hsum

end NlsGge.Thermodynamic.LogGaussianLocalization
