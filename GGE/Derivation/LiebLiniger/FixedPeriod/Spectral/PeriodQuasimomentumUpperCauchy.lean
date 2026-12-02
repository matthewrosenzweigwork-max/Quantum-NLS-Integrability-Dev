import LiebLiniger.FixedPeriod.Quantum.PeriodMonodromyRescalingWhole
import NlsGge.Spectral.ActualQuasimomentumDecayE02_38
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The actual period-L Cauchy formula, transported from the SAME rescaled
physical field. This draft preserves the inherited H1 domain explicitly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.Analysis NlsGge.SpectralFoundations
variable (L : ℝ) [Fact (0 < L)]

theorem rescaledPeriodQuasimomentum_upper_cauchy
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hu : SobolevSquareSummable 1
      (physicalFourier (periodRescaledPhysicalPotential L u)))
    (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun t : ℝ => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) ∧
    rescaledPeriodQuasimomentum L u z = z +
      (1 / Real.pi : ℂ) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hzL : 0 < ((L : ℂ) * z).im := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using mul_pos hL hz
  obtain ⟨hint, heq⟩ := actualQuasimomentum_herglotz_E02_38
    (periodRescaledPhysicalPotential L u) hu ((L : ℂ) * z) hzL
  let g : ℝ → ℂ := fun s =>
    (actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) s : ℂ) /
      ((s : ℂ) - (L : ℂ) * z)
  have hfun : (fun t : ℝ => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) =
      (fun t : ℝ => g (L * t)) := by
    funext t
    simp only [rescaledPeriodHeight_eq_unit, Complex.ofReal_div,
      Complex.ofReal_mul, g]
    rw [← mul_sub]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hscaled : Integrable (fun t : ℝ => g (L * t)) :=
    (integrable_comp_mul_left_iff g hL.ne').2 hint
  have hi : (∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) =
      (∫ s : ℝ, g s) / (L : ℂ) := by
    rw [hfun, Measure.integral_comp_mul_left]
    rw [abs_of_pos (inv_pos.mpr hL)]
    simp only [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  refine ⟨hfun.symm ▸ hscaled, ?_⟩
  change actualQuasimomentumE02_38 (periodRescaledPhysicalPotential L u)
    ((L : ℂ) * z) / (L : ℂ) = _
  rw [heq, hi]
  change ((L : ℂ) * z + (1 / Real.pi : ℂ) * ∫ s : ℝ, g s) / (L : ℂ) = _
  field_simp [hLc] <;> ring

end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
