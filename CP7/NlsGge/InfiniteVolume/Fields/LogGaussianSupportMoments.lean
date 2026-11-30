import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLattice
import NlsGge.Signed.GaussianSupport

/-! Exact logarithmic norm moments for the admitted physical Gaussian.
These are supporting results for ST-08, not its localization or divergence theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic

/-- The extended coefficient norm is the existing literal nonnegative sequence
energy, on every sequence, including sequences of infinite energy. -/
theorem coeffNormSq_eq_sequenceEnergy (w : PositiveWeight) (T : ℝ) (c : ℤ → ℂ) :
    coeffNormSq w T c = NlsGge.Measure.sequenceEnergy (fun n => w.toFun (freq T n)) c := by
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_mul (w.nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
  congr 2
  exact (ENNReal.ofReal_coe_nnreal (p := ‖c n‖₊)).symm

/-- Borel measurability is proved on the whole coefficient space. -/
theorem measurable_coeffNormSq (w : PositiveWeight) (T : ℝ) :
    Measurable (coeffNormSq w T) := by
  simp_rw [funext (coeffNormSq_eq_sequenceEnergy w T)]
  exact NlsGge.Measure.measurable_sequenceEnergy _

/-- Cancellation of the same precision S in the physical trace. -/
theorem logWeight_div_precision (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (q r : ℝ) :
    (logSobolevWeight S hS q).toFun r / S r = LogLattice.density q r := by
  dsimp only [logSobolevWeight, LogLattice.density]
  field_simp [(hS r).ne']

/-- Exact extended second moment, prior to any conversion to a real norm. -/
theorem physicalGaussian_lintegral_logNormSq
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (T : ℝ) (hT : 0 < T) (q : ℝ) :
    let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
      (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
    (∫⁻ u : SmoothPeriodic T,
      coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) T
        (smoothFourierCoefficients T u)
      ∂physicalGaussianLaw p b hp hb sc hsc T hT) =
      ∑' n : ℤ, ENNReal.ofReal (LogLattice.density q (freq T n)) := by
  dsimp only
  let S := NlsGge.Signed.evenSeries sc
  let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
    (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
  let w := logSobolevWeight S hS q
  have hmap := (physicalGaussianLaw_characterization p b hp hb sc hsc T hT).2.1
  rw [← lintegral_map (measurable_coeffNormSq w T) (measurable_smoothFourierCoefficients T), hmap]
  simp_rw [coeffNormSq_eq_sequenceEnergy]
  have heq := NlsGge.Measure.lintegral_sequenceEnergy
    (fun n => S (freq T n)) (fun n => w.toFun (freq T n))
    (fun n => hS _) (fun n => w.nonneg _)
  change (∫⁻ z : ℤ → ℂ, NlsGge.Measure.sequenceEnergy (fun n => w.toFun (freq T n)) z
    ∂NlsGge.Measure.countableComplexGaussian (fun n => S (freq T n))) = _
  rw [heq]
  exact tsum_congr (fun n => congrArg ENNReal.ofReal (logWeight_div_precision S hS q _))

/-- Above q=1 the actual Gaussian logarithmic norm is finite almost surely.
No hypothesis from the open ST-07 is used. -/
theorem physicalGaussian_ae_logNormSq_lt_top
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (T : ℝ) (hT : 0 < T) (q : ℝ) (hq : 1 < q) :
    let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
      (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
    ∀ᵐ u : SmoothPeriodic T ∂physicalGaussianLaw p b hp hb sc hsc T hT,
      coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) T
        (smoothFourierCoefficients T u) < ⊤ := by
  dsimp only
  apply ae_lt_top
    ((measurable_coeffNormSq _ T).comp (measurable_smoothFourierCoefficients T))
  dsimp only [Function.comp_def]
  rw [physicalGaussian_lintegral_logNormSq p b hp hb sc hsc T hT q]
  exact ((LogLattice.tsum_ofReal_density_freq_lt_top_iff hT q).mpr hq).ne

/-- Infinite expectation at and below q=1. This statement alone does not imply
almost-sure divergence; the independent-product Laplace argument is separate. -/
theorem physicalGaussian_lintegral_logNormSq_eq_top
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (T : ℝ) (hT : 0 < T) (q : ℝ) (hq : q ≤ 1) :
    let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
      (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
    (∫⁻ u : SmoothPeriodic T,
      coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) T
        (smoothFourierCoefficients T u)
      ∂physicalGaussianLaw p b hp hb sc hsc T hT) = ⊤ := by
  dsimp only [Function.comp_def]
  rw [physicalGaussian_lintegral_logNormSq p b hp hb sc hsc T hT q]
  exact LogLattice.tsum_ofReal_density_freq_eq_top hT hq

/-- The finite-logarithmic-energy event is Borel for every real q, and has
probability one for q>1 under the actual smooth physical field law. -/
theorem physicalGaussian_logSupport_one
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (T : ℝ) (hT : 0 < T) (q : ℝ) :
    let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
      (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
    let E := {u : SmoothPeriodic T |
      coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) T
        (smoothFourierCoefficients T u) < ⊤}
    MeasurableSet E ∧ (1 < q → physicalGaussianLaw p b hp hb sc hsc T hT E = 1) := by
  dsimp only
  have hm := (measurable_coeffNormSq
    (logSobolevWeight (NlsGge.Signed.evenSeries sc)
      (NlsGge.Signed.IsConvexReference.evenSeries_pos
        (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc) q) T).comp
          (measurable_smoothFourierCoefficients T)
  have hE := measurableSet_lt hm (measurable_const (a := (⊤ : ℝ≥0∞)))
  refine ⟨hE, fun hq => ?_⟩
  let : IsProbabilityMeasure (physicalGaussianLaw p b hp hb sc hsc T hT) :=
    (physicalGaussianLaw_characterization p b hp hb sc hsc T hT).1
  exact (mem_ae_iff_prob_eq_one hE).mp
    (physicalGaussian_ae_logNormSq_lt_top p b hp hb sc hsc T hT q hq)

/-- Uniform moment per unit physical length, with the constant outside L≥1. -/
theorem physicalGaussian_uniform_logNormSq_trace
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (q : ℝ) (hq : 1 < q) :
    let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
      (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ENNReal.ofReal L⁻¹ * (∫⁻ u : SmoothPeriodic L,
        coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) L
          (smoothFourierCoefficients L u)
        ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤ ENNReal.ofReal C := by
  dsimp only
  obtain ⟨C, hC, hbound⟩ := LogLattice.uniform_tsum_ofReal_density_freq_bound hq
  refine ⟨C, hC, fun L hL hL1 => ?_⟩
  rw [physicalGaussian_lintegral_logNormSq p b hp hb sc hsc L hL q]
  exact hbound L hL1

end NlsGge.Thermodynamic
