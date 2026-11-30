import NlsGge.InfiniteVolume.Fields.LogGaussianSupportReconstruction
import NlsGge.Signed.PeriodicGaussian

/-! Literal localized fields and physical Fourier matrices for ST-08.
The five definitions below are the exact independently approved statement helpers.
Matrix convergence is proved from absolute coefficient summability before any
identity involving a Fourier-series integral is used. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic

namespace LogGaussianLocalization

/-- Recenter each physical patch onto its fixed auxiliary circle. -/
def localizedField (χ : ℝ → ℝ) (h : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (χ x : ℂ) * f (x + h)

/-- Extended squared norm, including the zero mode. -/
def localizedEnergy (w : PositiveWeight) (T : ℝ) (χ : ℝ → ℝ)
    (h : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  cellWeightedNormSq w T (localizedField χ h f)

/-- Tail outside the finite set of auxiliary modes with |ξ| ≤ R. -/
def localizedTail (w : PositiveWeight) (T R : ℝ) (χ : ℝ → ℝ)
    (h : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℤ, if R < |freq T n| then
    ENNReal.ofReal (w.toFun (freq T n)) *
      (‖cellFourierCoeff T (localizedField χ h f) n‖₊ : ℝ≥0∞) ^ 2 else 0

/-- Physical line Fourier transform (no normalized frequency substitution). -/
def cutoffFourier (χ : ℝ → ℝ) (r : ℝ) : ℂ :=
  ∫ x : ℝ, (χ x : ℂ) * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)

/-- Actual smooth-restriction observations, matching the ST-07 interface. -/
@[instance_reducible] def observedSigma (L : ℝ) (O : TopologicalSpace.Opens ℝ) :
    MeasurableSpace (SmoothPeriodic L) :=
  MeasurableSpace.comap
    (fun u : SmoothPeriodic L => SmoothField.restrict (show O ≤ ⊤ from le_top) u.val)
    (borel (SmoothField O))


/-- Compact continuous cutoffs have an integrable physical Fourier integrand. -/
theorem cutoffFourier_integrable (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (r : ℝ) :
    Integrable (fun x : ℝ => (χ x : ℂ) * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)) := by
  have hc : Continuous (fun x : ℝ => (χ x : ℂ) *
      Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)) := by fun_prop
  exact hc.integrable_of_hasCompactSupport
    ((hχc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right)

/-- Compact localization has an integrable field before its Fourier integrals
are used, even when the ambient field is only continuous. -/
theorem localizedField_integrable (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (f : ℝ → ℂ) (hf : Continuous f) (h : ℝ) :
    Integrable (localizedField χ h f) := by
  have hc : Continuous (fun x => (χ x : ℂ) * f (x + h)) := by fun_prop
  exact hc.integrable_of_hasCompactSupport
    ((hχc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right)

/-- The absolute-integral bound for the physical Fourier transform. -/
theorem cutoffFourier_norm_le (χ : ℝ → ℝ) (r : ℝ) :
    ‖cutoffFourier χ r‖ ≤ ∫ x : ℝ, |χ x| := by
  unfold cutoffFourier
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change ‖(χ x : ℂ) * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)‖ = |χ x|
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp)

/-- The norm of a real-frequency oscillation is one. -/
theorem norm_physical_phase (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- Exact Fourier integral of one localized physical mode, including the phase. -/
theorem cellFourierCoeff_localized_fourierTerm (χ : ℝ → ℝ)
    (T L h : ℝ) (a : ℂ) (n m : ℤ) :
    cellFourierCoeff T (localizedField χ h (fourierTerm L a n)) m =
      (((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt L : ℝ) : ℂ)⁻¹) *
        cutoffFourier χ (freq T m - freq L n) *
          Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * a := by
  have he (x : ℝ) :
      localizedField χ h (fourierTerm L a n) x *
        Complex.exp (-(Complex.I * (freq T m : ℝ) * (x : ℝ))) =
      (((Real.sqrt L : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * a) *
        ((χ x : ℂ) * Complex.exp (-(((freq T m - freq L n) * x : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [localizedField, fourierTerm]
    have hx : Complex.I * (freq L n : ℝ) * ((x + h : ℝ) : ℂ) =
        Complex.I * ((freq L n * h : ℝ) : ℂ) +
          Complex.I * (freq L n : ℝ) * (x : ℂ) := by push_cast; ring
    rw [hx, Complex.exp_add]
    have hy : Complex.exp (Complex.I * (freq L n : ℝ) * (x : ℂ)) *
        Complex.exp (-(Complex.I * (freq T m : ℝ) * (x : ℂ))) =
        Complex.exp (-(((freq T m - freq L n) * x : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      _ = (((Real.sqrt L : ℝ) : ℂ)⁻¹ *
            Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * a) * (χ x : ℂ) *
          (Complex.exp (Complex.I * (freq L n : ℝ) * (x : ℂ)) *
           Complex.exp (-(Complex.I * (freq T m : ℝ) * (x : ℂ)))) := by ring
      _ = _ := by rw [hy]; ring
  unfold cellFourierCoeff
  simp_rw [he]
  rw [integral_const_mul]
  unfold cutoffFourier
  ring

/-- A compact cutoff allows termwise integration of every absolutely summable
physical Fourier series. The resulting matrix series really converges. -/
theorem hasSum_localized_matrix (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (T L h : ℝ)
    (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) (m : ℤ) :
    HasSum (fun n : ℤ =>
      (((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt L : ℝ) : ℂ)⁻¹) *
        cutoffFourier χ (freq T m - freq L n) *
          Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * c n)
      (cellFourierCoeff T (localizedField χ h (fourierSeriesTsum L c)) m) := by
  let F : ℤ → ℝ → ℂ := fun n x =>
    localizedField χ h (fourierTerm L (c n) n) x *
      Complex.exp (-(Complex.I * (freq T m : ℝ) * (x : ℝ)))
  have hnorm (n : ℤ) (x : ℝ) :
      ‖F n x‖ = ‖c n‖ * (Real.sqrt L)⁻¹ * |χ x| := by
    have hn := iteratedDeriv_fourierTerm L (c n) n 0 (x + h)
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at hn
    dsimp only [F, localizedField]
    rw [norm_mul, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs]
    have he : ‖Complex.exp (-(Complex.I * (freq T m : ℝ) * (x : ℝ)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [he]
    ring
  have hcont (n : ℤ) : Continuous (F n) := by
    have hterm := (fourierTerm_contDiff L (c n) n).continuous
    dsimp only [F, localizedField]
    fun_prop
  have hlim (x : ℝ) : HasSum (fun n => F n x)
      (localizedField χ h (fourierSeriesTsum L c) x *
        Complex.exp (-(Complex.I * (freq T m : ℝ) * (x : ℝ)))) := by
    have hs : Summable (fun n => fourierTerm L (c n) n (x + h)) := by
      apply Summable.of_norm_bounded (hc.mul_right (Real.sqrt L)⁻¹)
      intro n
      have hn := iteratedDeriv_fourierTerm L (c n) n 0 (x + h)
      simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hn.le
    have hs' := (hs.hasSum.mul_left (χ x : ℂ)).mul_right
      (Complex.exp (-(Complex.I * (freq T m : ℝ) * (x : ℝ))))
    simpa only [F, localizedField, fourierSeriesTsum_eq] using hs'
  have hbound : Integrable (fun x : ℝ =>
      ∑' n : ℤ, ‖c n‖ * (Real.sqrt L)⁻¹ * |χ x|) := by
    simp_rw [tsum_mul_right]
    exact (hχ.integrable_of_hasCompactSupport hχc).norm.const_mul _
  have hi := hasSum_integral_of_dominated_convergence
    (fun n x => ‖c n‖ * (Real.sqrt L)⁻¹ * |χ x|)
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun x => (hnorm n x).le))
    (ae_of_all _ (fun x => (hc.mul_right _).mul_right _)) hbound
    (ae_of_all _ hlim)
  have hi' := hi.mul_left (((Real.sqrt T : ℝ) : ℂ)⁻¹)
  have he (n : ℤ) :
      (((Real.sqrt T : ℝ) : ℂ)⁻¹) * (∫ x, F n x) =
      (((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt L : ℝ) : ℂ)⁻¹) *
        cutoffFourier χ (freq T m - freq L n) *
          Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * c n :=
    cellFourierCoeff_localized_fourierTerm χ T L h (c n) n m
  simpa only [he, cellFourierCoeff] using hi'

/-- Product normalization of two orthonormal Fourier bases. -/
theorem physical_matrix_normalization (L T : ℝ) (hL : 0 ≤ L) :
    (((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt L : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) := by
  rw [Real.sqrt_mul hL]
  push_cast
  rw [mul_inv]
  ring

/-- The source physical normalization and translation phase, with a convergent sum. -/
theorem hasSum_localized_matrix_physical (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (T L h : ℝ) (hL : 0 ≤ L)
    (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) (m : ℤ) :
    HasSum (fun n : ℤ =>
      (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
        cutoffFourier χ (freq T m - freq L n) *
          Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * c n)
      (cellFourierCoeff T (localizedField χ h (fourierSeriesTsum L c)) m) := by
  simpa only [physical_matrix_normalization L T hL] using
    hasSum_localized_matrix χ hχ hχc T L h c hc m

/-- Instantiate the actual convergent Fourier matrix on logarithmic coefficients.
The bounded map between weighted carriers is a separate Schur estimate. -/
theorem log_hasSum_localized_matrix {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc) (q : ℝ)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (T L h : ℝ) (hL : 0 < L)
    (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc) (hsc.evenSeries_pos hp) q L)
    (m : ℤ) :
    HasSum (fun n : ℤ =>
      (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
        cutoffFourier χ (freq T m - freq L n) *
          Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * (c : ℤ → ℂ) n)
      (cellFourierCoeff T (localizedField χ h (fourierSeriesTsum L (c : ℤ → ℂ))) m) := by
  have hs := LogReconstruction.summable_norm_mul_pow_freq hp hb hsc q hL c 0
  simp only [pow_zero, mul_one] at hs
  exact hasSum_localized_matrix_physical χ hχ hχc T L h hL.le _ hs m

/-- The actual smooth periodic field with logarithmic Fourier coefficients is
the absolutely convergent reconstruction of those same coefficients. -/
theorem log_fourierSeriesTsum_realizes {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc) (q : ℝ)
    {L : ℝ} (hL : 0 < L) (f : SmoothPeriodic L)
    (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc) (hsc.evenSeries_pos hp) q L)
    (hc : (c : ℤ → ℂ) = smoothFourierCoefficients L f) :
    fourierSeriesTsum L (c : ℤ → ℂ) = f.val.toFun := by
  have hc' : (c : ℤ → ℂ) = periodicFourierCoeff L f.val.toFun :=
    hc.trans (smoothFourierCoefficients_eq_periodicFourierCoeff L f)
  have hs := LogReconstruction.summable_norm_mul_pow_freq hp hb hsc q hL c 0
  simp only [pow_zero, mul_one] at hs
  exact LogReconstruction.fourierSeriesTsum_realizes hL f.val.toFun
    (smoothPeriodic_contDiff L f).continuous f.property (c : ℤ → ℂ) hc' hs

/-- Field correspondence of the physical logarithmic Fourier matrix. -/
theorem log_hasSum_localized_matrix_field {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc) (q : ℝ)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (T L h : ℝ) (hL : 0 < L) (f : SmoothPeriodic L)
    (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc) (hsc.evenSeries_pos hp) q L)
    (hc : (c : ℤ → ℂ) = smoothFourierCoefficients L f) (m : ℤ) :
    HasSum (fun n : ℤ =>
      (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
        cutoffFourier χ (freq T m - freq L n) *
          Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * (c : ℤ → ℂ) n)
      (cellFourierCoeff T (localizedField χ h f.val.toFun) m) := by
  have hs := log_hasSum_localized_matrix hp hb hsc q χ hχ hχc T L h hL c m
  rw [log_fourierSeriesTsum_realizes hp hb hsc q hL f c hc] at hs
  exact hs

end LogGaussianLocalization
end NlsGge.Thermodynamic
