import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLaplace
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportMoments

/-! Sharp support threshold for the actual smooth physical Gaussian law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic

/-- At and below q=1, the actual physical logarithmic squared norm is infinite
almost surely, by the independent finite-product negative Laplace estimate. -/
theorem physicalGaussian_ae_logNormSq_eq_top
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (T : ℝ) (hT : 0 < T) (q : ℝ) (hq : q ≤ 1) :
    let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
      (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
    ∀ᵐ u : SmoothPeriodic T ∂physicalGaussianLaw p b hp hb sc hsc T hT,
      coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) T
        (smoothFourierCoefficients T u) = ⊤ := by
  dsimp only
  let S := NlsGge.Signed.evenSeries sc
  let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
    (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
  let w := logSobolevWeight S hS q
  have htrace : (∑' n : ℤ, ENNReal.ofReal (w.toFun (freq T n) / S (freq T n))) = ⊤ := by
    simp_rw [show ∀ n : ℤ, w.toFun (freq T n) / S (freq T n) =
      LogLattice.density q (freq T n) from fun n => logWeight_div_precision S hS q _]
    exact LogLattice.tsum_ofReal_density_freq_eq_top hT hq
  have hae := LogLaplace.ae_sequenceEnergy_eq_top
    (fun n => S (freq T n)) (fun n => w.toFun (freq T n))
    (fun _ => hS _) (fun _ => w.nonneg _) htrace
  have hmap := (physicalGaussianLaw_characterization p b hp hb sc hsc T hT).2.1
  change ∀ᵐ z : ℤ → ℂ ∂fourierCoordinateLaw (NlsGge.Signed.evenSeries sc) T,
    NlsGge.Measure.sequenceEnergy (fun n => w.toFun (freq T n)) z = ⊤ at hae
  rw [← hmap] at hae
  have hpull := ae_of_ae_map (measurable_smoothFourierCoefficients T).aemeasurable hae
  simpa only [coeffNormSq_eq_sequenceEnergy] using hpull

/-- The complete fixed-circle support clause of ST-08: exact Borel event,
probability one iff q>1, and almost-sure divergence for q≤1. -/
theorem physicalGaussian_logSupport_iff
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (T : ℝ) (hT : 0 < T) (q : ℝ) :
    let hS := NlsGge.Signed.IsConvexReference.evenSeries_pos
      (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc
    let γ := physicalGaussianLaw p b hp hb sc hsc T hT
    let E := {u : SmoothPeriodic T |
      coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) T
        (smoothFourierCoefficients T u) < ⊤}
    MeasurableSet E ∧ (γ E = 1 ↔ 1 < q) ∧
      (q ≤ 1 → ∀ᵐ u : SmoothPeriodic T ∂γ,
        coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q) T
          (smoothFourierCoefficients T u) = ⊤) := by
  dsimp only
  obtain ⟨hm, hone⟩ := physicalGaussian_logSupport_one p b hp hb sc hsc T hT q
  refine ⟨hm, ⟨fun h => ?_, hone⟩,
    physicalGaussian_ae_logNormSq_eq_top p b hp hb sc hsc T hT q⟩
  by_contra hq
  have hae := physicalGaussian_ae_logNormSq_eq_top p b hp hb sc hsc T hT q (le_of_not_gt hq)
  have hzero : physicalGaussianLaw p b hp hb sc hsc T hT
      {u : SmoothPeriodic T |
        coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc)
          (NlsGge.Signed.IsConvexReference.evenSeries_pos
            (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc) q) T
          (smoothFourierCoefficients T u) < ⊤} = 0 := by
    apply measure_mono_null (t := {u : SmoothPeriodic T |
      coeffNormSq (logSobolevWeight (NlsGge.Signed.evenSeries sc)
        (NlsGge.Signed.IsConvexReference.evenSeries_pos
          (lt_trans (by norm_num : (0 : ℝ) < 2) hp) hsc) q) T
        (smoothFourierCoefficients T u) ≠ ⊤})
    · intro u hu
      exact ne_of_lt hu
    · exact ae_iff.mp hae
  rw [hzero] at h
  exact zero_ne_one h

end NlsGge.Thermodynamic
