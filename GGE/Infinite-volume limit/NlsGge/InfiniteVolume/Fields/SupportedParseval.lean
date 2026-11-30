import NlsGge.InfiniteVolume.Fields.PrecisionFourier

/-! Parseval and derivative moments for a smooth field supported strictly inside
an arbitrary containing cell. The integrals here are on the physical line. -/
set_option autoImplicit false
open MeasureTheory Set AddCircle
open scoped ContDiff Topology
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume

/-- A containing-cell integral is the physical-line integral for supported data. -/
theorem integral_eq_interval_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hsupp : tsupport f ⊆ Ioo a b) :
    (∫ x : ℝ, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact image_eq_zero_of_notMem_tsupport
    (fun hf => hx ⟨(hsupp hf).1, (hsupp hf).2.le⟩)

/-- The source orthonormal cell coefficient is sqrt(T) times Mathlib's
normalized-Haar coefficient on any containing physical cell. -/
theorem cellFourierCoeff_eq_sqrt_mul_coeffOn {T a : ℝ} (hT : 0 < T)
    {f : ℝ → ℂ} (hsupp : tsupport f ⊆ Ioo a (a + T)) (n : ℤ) :
    cellFourierCoeff T f n = (Real.sqrt T : ℂ) *
      fourierCoeffOn (show a < a + T by linarith) f n := by
  have hab : a < a + T := by linarith
  rw [fourierCoeffOn_eq_integral f n hab, add_sub_cancel_left, Complex.real_smul]
  have hint : (∫ x in a..a + T,
      fourier (-n) (x : AddCircle T) • f x) =
      ∫ x in a..a + T, f x *
        Complex.exp (-(Complex.I * (freq T n : ℂ) * (x : ℂ))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1
    simp only [fourier_coe_apply]
    congr 1
    dsimp only [freq]
    push_cast
    ring
  rw [hint]
  unfold cellFourierCoeff
  rw [integral_eq_interval_of_tsupport_subset hab.le
    (tsupport_mul_subset_left.trans hsupp), ← mul_assoc]
  congr 1
  have hsq : (Real.sqrt T : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
  have hs0 : (Real.sqrt T : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  field_simp
  rw [← hsq]

/-- Parseval for supported continuous data, in the exact orthonormal convention. -/
theorem cellFourierCoeff_parseval {T a : ℝ} (hT : 0 < T)
    {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ioo a (a + T)) :
    HasSum (fun n : ℤ => ‖cellFourierCoeff T f n‖ ^ 2)
      (∫ x : ℝ, ‖f x‖ ^ 2) := by
  have hab : a < a + T := by linarith
  have hcont2 : Continuous (fun x : ℝ => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hc2 : HasCompactSupport (fun x : ℝ => ‖f x‖ ^ 2) :=
    HasCompactSupport.comp_left hc (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hi : Integrable (fun x : ℝ => ‖f x‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport hcont2 hc2
  have hm : MemLp f 2 (volume.restrict (Ioc a (a + T))) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hi.integrableOn
  have h := (hasSum_sq_fourierCoeffOn hab hm).mul_left T
  change HasSum _ (T * ((a + T - a)⁻¹ *
    (∫ x in a..a + T, ‖f x‖ ^ 2))) at h
  simp only [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at h
  have hs : tsupport (fun x => ‖f x‖ ^ 2) ⊆ Ioo a (a + T) := by
    have heq : (fun x => ‖f x‖ ^ 2).support = f.support := by
      ext x
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero]
    change closure (fun x => ‖f x‖ ^ 2).support ⊆ _
    rw [heq]
    exact hsupp
  rw [← integral_eq_interval_of_tsupport_subset hab.le hs] at h
  convert h using 1
  funext n
  rw [cellFourierCoeff_eq_sqrt_mul_coeffOn hT hsupp, norm_mul, mul_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg T),
    Real.sq_sqrt hT.le]

/-- Physical-line normalization, without any support or integrability assertion. -/
theorem cellFourierCoeff_eq_physicalIntegral (T : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    cellFourierCoeff T f n = (Real.sqrt T : ℂ)⁻¹ *
      ∫ x : ℝ, f x * Complex.exp (-((freq T n * x : ℝ) : ℂ) * Complex.I) := by
  unfold cellFourierCoeff
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  congr 2
  push_cast
  ring

/-- Exact derivative Fourier coefficients for a compact smooth physical field. -/
theorem cellFourierCoeff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) (T : ℝ) (n : ℤ) :
    cellFourierCoeff T (iteratedDeriv k f) n =
      (Complex.I * (freq T n : ℂ)) ^ k * cellFourierCoeff T f n := by
  rw [cellFourierCoeff_eq_physicalIntegral, cellFourierCoeff_eq_physicalIntegral,
    lineFourier_iteratedDeriv hf hc]
  ring

/-- Every supported smooth derivative has an integrable squared norm. -/
theorem integrable_sq_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    Integrable (fun x : ℝ => ‖iteratedDeriv k f x‖ ^ 2) := by
  have hcder : HasCompactSupport (iteratedDeriv k f) := hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_iteratedDeriv_subset f k)
  have hcont2 : Continuous (fun x : ℝ => ‖iteratedDeriv k f x‖ ^ 2) :=
    (contDiff_iteratedDeriv hf k).continuous.norm.pow 2
  have hc2 : HasCompactSupport (fun x : ℝ => ‖iteratedDeriv k f x‖ ^ 2) :=
    HasCompactSupport.comp_left hcder (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact Continuous.integrable_of_hasCompactSupport hcont2 hc2

/-- Parseval for every derivative, with physical frequencies and the zero mode retained. -/
theorem cellFourierCoeff_moment {T a : ℝ} (hT : 0 < T)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ioo a (a + T)) (k : ℕ) :
    HasSum (fun n : ℤ => freq T n ^ (2 * k) * ‖cellFourierCoeff T f n‖ ^ 2)
      (∫ x : ℝ, ‖iteratedDeriv k f x‖ ^ 2) := by
  have hs := cellFourierCoeff_parseval hT (contDiff_iteratedDeriv hf k).continuous
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedDeriv_subset f k))
    ((tsupport_iteratedDeriv_subset f k).trans hsupp)
  apply hs.congr_fun
  intro n
  symm
  rw [cellFourierCoeff_iteratedDeriv hf hc, norm_mul, mul_pow, norm_pow]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]

end NlsGge.Thermodynamic.GaussianLocalization
