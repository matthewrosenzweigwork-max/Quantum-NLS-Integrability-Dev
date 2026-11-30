import NlsGge.InfiniteVolume.Fields.LogGaussianSupportOperators
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGaussianRows

/-! The physical logarithmic double trace, uniformly in all periods L >= 1.
The nonnegative double sum is used throughout, without a finiteness convention
for divergent real sums. -/
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed

/-- Fixed auxiliary circles have a translated nonnegative exponential trace
bound with one constant before all frequency translations. -/
theorem auxiliary_exponential_trace_bound {T c β : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hβ : 0 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
      (∑' m : ℤ, ENNReal.ofReal (Real.exp (-c * |freq T m - y| ^ β))) ≤
        ENNReal.ofReal B := by
  let I : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-c * t ^ β)
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  refine ⟨2 + 2 * I / (2 * Real.pi / T), by positivity, fun y => ?_⟩
  obtain ⟨hs, hb⟩ := GaussianLocalization.translated_stretched_exponential_lattice hc hβ
    (h := 2 * Real.pi / T) (by positivity) y
  have he (m : ℤ) : |y - (2 * Real.pi / T) * m| = |freq T m - y| := by
    rw [abs_sub_comm]
    congr 1
    dsimp only [freq]
    ring
  simp_rw [he] at hs hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs]
  exact ENNReal.ofReal_le_ofReal hb

/-- A concrete conjugated Fourier envelope bounds the full physical double
trace. This deterministic lemma is specialized below with all premises proved. -/
theorem double_trace_le_of_envelope (S : ℝ → ℝ) (hS : ∀ x, 0 < S x)
    {q T K c β : ℝ} (hq : 1 < q) (hT : 0 < T) (hK : 0 ≤ K)
    (hc : 0 < c) (hβ : 0 < β) (χ : ℝ → ℝ)
    (henv : ∀ x y : ℝ,
      (Real.sqrt ((logSobolevWeight S hS q).toFun x) /
        Real.sqrt ((logSobolevWeight S hS q).toFun y)) * ‖cutoffFourier χ (x - y)‖ ≤
        K * Real.exp (-c * |x - y| ^ β)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ h : ℝ,
      (∑' m : ℤ, ∑' n : ℤ, ENNReal.ofReal
        ((logSobolevWeight S hS q).toFun (freq T m) / S (freq L n) *
          ‖physicalLocalizationKernel χ T L h m n‖ ^ 2)) ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, haux⟩ := auxiliary_exponential_trace_bound hT (show 0 < 2 * c by positivity) hβ
  obtain ⟨D, hD, hdensity⟩ := LogLattice.uniform_tsum_ofReal_density_freq_bound hq
  refine ⟨(T⁻¹ * K ^ 2 * B) * D, by positivity, fun L hL h => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let a : ℝ := (L * T)⁻¹ * K ^ 2
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hentry (m n : ℤ) :
      (logSobolevWeight S hS q).toFun (freq T m) / S (freq L n) *
        ‖physicalLocalizationKernel χ T L h m n‖ ^ 2 ≤
      a * LogLattice.density q (freq L n) *
        Real.exp (-(2 * c) * |freq T m - freq L n| ^ β) := by
    rw [physicalLocalizationKernel, physical_matrix_trace_entry S hS q χ hL0 hT]
    calc
      _ ≤ (L * T)⁻¹ * (LogLattice.density q (freq L n) * K ^ 2 *
          Real.exp (-(2 * c) * |freq T m - freq L n| ^ β)) :=
        mul_le_mul_of_nonneg_left
          (log_trace_entry_le S hS q _ _ _ hK (henv _ _)) (by positivity)
      _ = _ := by dsimp only [a]; ring
  calc
    _ = ∑' n : ℤ, ∑' m : ℤ, ENNReal.ofReal
        ((logSobolevWeight S hS q).toFun (freq T m) / S (freq L n) *
          ‖physicalLocalizationKernel χ T L h m n‖ ^ 2) := ENNReal.tsum_comm
    _ ≤ ∑' n : ℤ, ∑' m : ℤ, ENNReal.ofReal
        (a * LogLattice.density q (freq L n) *
          Real.exp (-(2 * c) * |freq T m - freq L n| ^ β)) :=
      ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hentry m n)
    _ = ∑' n : ℤ, (ENNReal.ofReal a * ENNReal.ofReal (LogLattice.density q (freq L n))) *
        ∑' m : ℤ, ENNReal.ofReal (Real.exp (-(2 * c) * |freq T m - freq L n| ^ β)) := by
      simp_rw [ENNReal.ofReal_mul (mul_nonneg ha (LogLattice.density_pos q _).le),
        ENNReal.ofReal_mul ha, ENNReal.tsum_mul_left]
    _ ≤ ∑' n : ℤ, (ENNReal.ofReal a * ENNReal.ofReal (LogLattice.density q (freq L n))) *
        ENNReal.ofReal B :=
      ENNReal.tsum_le_tsum fun n => mul_le_mul_right (haux (freq L n)) _
    _ = ENNReal.ofReal (T⁻¹ * K ^ 2 * B) *
        (ENNReal.ofReal L⁻¹ * ∑' n : ℤ, ENNReal.ofReal (LogLattice.density q (freq L n))) := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      have halg : a * B = (T⁻¹ * K ^ 2 * B) * L⁻¹ := by dsimp only [a]; ring
      rw [mul_right_comm, ← ENNReal.ofReal_mul ha, halg,
        ENNReal.ofReal_mul (by positivity : 0 ≤ T⁻¹ * K ^ 2 * B), mul_assoc]
    _ ≤ ENNReal.ofReal (T⁻¹ * K ^ 2 * B) * ENNReal.ofReal D :=
      mul_le_mul_right (hdensity L hL) _
    _ = _ := (ENNReal.ofReal_mul (by positivity : 0 ≤ T⁻¹ * K ^ 2 * B)).symm

/-- The exact source logarithmic localization matrix has uniformly finite
Gaussian double trace for every q>1. C precedes all L>=1 and translations. -/
theorem log_uniform_double_trace {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {T : ℝ} (hT : 0 < T) {q : ℝ} (hq : 1 < q) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ h : ℝ,
      (∑' m : ℤ, ∑' n : ℤ, ENNReal.ofReal
        ((logSobolevWeight (evenSeries sc) hS q).toFun (freq T m) / evenSeries sc (freq L n) *
          ‖physicalLocalizationKernel χ T L h m n‖ ^ 2)) ≤ ENNReal.ofReal C := by
  dsimp only
  obtain ⟨K, c, hK, hc0, henv⟩ := log_multiplication_fourier_envelope hp hb hsc hσ hσp hχ hc q
  exact double_trace_le_of_envelope _ _ hq hT hK.le hc0 (by positivity : 0 < 1 / σ) χ henv

end NlsGge.Thermodynamic.LogGaussianLocalization
