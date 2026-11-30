import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftCovariance
import NlsGge.InfiniteVolume.Fields.PrecisionFourier
import Mathlib.Analysis.Fourier.PoissonSummation

/-! The covariance representer of a compact precision test is its periodization.
No hypothesis that a test fits into one physical period is imposed. -/
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff FourierTransform SchwartzMap
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed.Periodic NlsGge.Probability

/-- Physical-frequency scaling of the Fourier transform. -/
theorem harmonic_fourier_scaled (χ : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (n : ℤ) :
    𝓕 (fun y : ℝ => (χ (L * y) : ℂ)) (n : ℝ) =
      (L : ℂ)⁻¹ * multiplierFT χ (freq L n) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let g : ℝ → ℂ := fun x =>
    Complex.exp (((-2 * Real.pi * (x / L) * n : ℝ) : ℂ) * Complex.I) * (χ x : ℂ)
  have he (y : ℝ) :
      Complex.exp (((-2 * Real.pi * y * n : ℝ) : ℂ) * Complex.I) * (χ (L * y) : ℂ) =
      g (L * y) := by
    dsimp only [g]
    congr 3
    field_simp
  simp_rw [he]
  rw [MeasureTheory.Measure.integral_comp_mul_left g L]
  have hg : multiplierFT χ (freq L n) = ∫ x, g x := by
    unfold multiplierFT
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [g]
    rw [mul_comm]
    congr 3
    unfold freq
    push_cast
    ring
  rw [hg, abs_of_pos (inv_pos.mpr hL)]
  simp only [Complex.real_smul, Complex.ofReal_inv]

/-- Poisson summation with the actual orthonormal cell coefficients. -/
theorem harmonic_periodization {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    (∑' k : ℤ, (χ (x + k * L) : ℂ)) =
      ∑' n : ℤ, Lift.evalCoeff L x n * cellFourierCoeff L (fun y => (χ y : ℂ)) n := by
  have hsm : ContDiff ℝ ∞ (fun y : ℝ => (χ (L * y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_const.mul contDiff_id))
  have hcs : HasCompactSupport (fun y : ℝ => (χ (L * y) : ℂ)) :=
    (hc.comp_isClosedEmbedding (Homeomorph.mulLeft₀ L hL.ne').isClosedEmbedding).comp_left
      Complex.ofReal_zero
  have h := SchwartzMap.tsum_eq_tsum_fourier (hcs.toSchwartzMap hsm) (x / L)
  have he (k : ℤ) : (hcs.toSchwartzMap hsm) (x / L + k) = (χ (x + k * L) : ℂ) := by
    change (χ (L * (x / L + k)) : ℂ) = _
    congr 2
    field_simp
  have hf (n : ℤ) : (𝓕 (hcs.toSchwartzMap hsm)) (n : ℝ) =
      (L : ℂ)⁻¹ * multiplierFT χ (freq L n) := harmonic_fourier_scaled χ hL n
  simp_rw [he, hf] at h
  rw [h]
  apply tsum_congr
  intro n
  rw [cellFourierCoeff_ofReal, fourier_coe_apply]
  have hs : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by exact_mod_cast Real.sq_sqrt hL.le
  have hs0 : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hexp : 2 * ↑Real.pi * Complex.I * ↑n * ↑(x / L) =
      Complex.I * (freq L n : ℂ) * (x : ℂ) := by
    unfold freq
    push_cast
    ring
  rw [hexp]
  unfold Lift.evalCoeff physicalFrequency
  have hexp' : (↑(2 * Real.pi * ↑n / L * x) : ℂ) * Complex.I =
      Complex.I * (freq L n : ℂ) * ↑x := by
    unfold freq
    push_cast
    ring
  rw [hexp']
  simp only [Complex.ofReal_one, div_one]
  field_simp
  rw [← hs]
  ring

/-- Any Hilbert vector with the compact test's coefficients evaluates to its
periodization, even when the test spans several cells. -/
theorem pointEvalC_eq_periodization
    (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (z : GaussianHilbert S L s)
    (hz : cmPhysicalCoefficients S L s z = cellFourierCoeff L (fun y => (χ y : ℂ)))
    (x : ℝ) : Lift.pointEvalC S L s hL hsum x z = ∑' k : ℤ, (χ (x + k * L) : ℂ) := by
  rw [harmonic_periodization hχ hc hL]
  have h := (Lift.pointEvalC_hasSum S L s hL hsum x z).tsum_eq
  rw [hz] at h
  exact h.symm

/-- Membership in a periodic observation region persists under every integer lift. -/
theorem observation_add_int_mul {L : ℝ} {O : Set ℝ}
    (hO : ∀ x : ℝ, x + L ∈ O ↔ x ∈ O) {x : ℝ} (hx : x ∈ O) (k : ℤ) :
    x + k * L ∈ O := by
  have hp : Function.Periodic (fun x => x ∈ O) L := fun x => propext (hO x)
  have hk := hp.int_mul k x
  simpa only [zsmul_eq_mul] using hk.symm ▸ hx

/-- A supported test vanishes on every lift of every observed point. -/
theorem periodization_eq_zero_on_observed {L : ℝ} {O I : Set ℝ}
    (hO : ∀ x : ℝ, x + L ∈ O ↔ x ∈ O) (hIO : Disjoint I O)
    {χ : ℝ → ℝ} (hχI : tsupport χ ⊆ I) {x : ℝ} (hx : x ∈ O) :
    (∑' k : ℤ, (χ (x + k * L) : ℂ)) = 0 := by
  trans ∑' k : ℤ, (0 : ℂ)
  · apply tsum_congr
    intro k
    have hk := observation_add_int_mul hO hx k
    have hn : x + k * L ∉ tsupport χ := fun ht =>
      Set.disjoint_left.mp hIO (hχI ht) hk
    rw [image_eq_zero_of_notMem_tsupport hn, Complex.ofReal_zero]
  · exact tsum_zero

end NlsGge.Thermodynamic.GaussianLocalization
