import LiebLiniger.FixedPeriod.Quantum.IntrinsicCoherentResolution
import LiebLiniger.FixedPeriod.Quantum.Q2003GenericPositiveBorn

/-! Genuine all-sector finite-mode positive state Husimi probability, with the
same actual coherent Born law and no finite-particle truncation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Nonnegative extended occupation diagonal of a genuine bounded operator on
actual all-sector Fock. The physical trace-class bridge is a separate step. -/
def intrinsicOccupationTraceENN {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) : ℝ≥0∞ :=
  ∑' a : AllModeOccupation d, ENNReal.ofReal
    (inner ℂ (intrinsicAllOccupationBasis μ e he a)
      (rho (intrinsicAllOccupationBasis μ e he a))).re

/-- Actual scaled coherent Born diagonal. The source prefactor is already
inside the independently constructed coherent vector, once in each slot. -/
def intrinsicCoherentBornDensity {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (epsilon : ℝ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (z : Fin d → ℂ) : ℝ :=
  (inner ℂ (intrinsicScaledCoherentVector μ e epsilon z)
    (rho (intrinsicScaledCoherentVector μ e epsilon z))).re

/-- Literal Born density against ordinary complex Lebesgue volume. No
Gaussian reference probability is renamed and no normalizer is assumed. -/
def intrinsicPositiveHusimiMeasure {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (epsilon : ℝ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    Measure (Fin d → ℂ) :=
  volume.withDensity (fun z => ENNReal.ofReal (intrinsicCoherentBornDensity μ e epsilon rho z))

theorem intrinsicCoherentBornDensity_nonneg {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (epsilon : ℝ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) (z : Fin d → ℂ) :
    0 ≤ intrinsicCoherentBornDensity μ e epsilon rho z :=
  hrho.re_inner_nonneg_right _

theorem intrinsicCoherentBornDensity_aestronglyMeasurable {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) :
    AEStronglyMeasurable (intrinsicCoherentBornDensity μ e epsilon rho) volume := by
  have hσ : (MeasureSpace.pi.toMeasurableSpace : MeasurableSpace (Fin d → ℂ)) =
      MeasurableSpace.pi := by
    have h₁ : @BorelSpace (Fin d → ℂ) inferInstance
        MeasureSpace.pi.toMeasurableSpace := by infer_instance
    have h₂ : @BorelSpace (Fin d → ℂ) inferInstance
        MeasurableSpace.pi := by infer_instance
    exact h₁.measurable_eq.trans h₂.measurable_eq.symm
  have h := q2003GenericPositiveBorn_aestronglyMeasurable volume
      (intrinsicAllOccupationBasis μ e he) (intrinsicScaledCoherentVector μ e epsilon) rho hrho
      (intrinsicCoherent_resolution μ e he epsilon hepsilon)
  unfold intrinsicCoherentBornDensity
  exact h.mono hσ.le

theorem intrinsicCoherentBorn_lintegral_eq_trace {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) :
    (∫⁻ z : Fin d → ℂ, ENNReal.ofReal (intrinsicCoherentBornDensity μ e epsilon rho z)) =
      intrinsicOccupationTraceENN μ e he rho := by
  simpa only [intrinsicCoherentBornDensity, intrinsicOccupationTraceENN] using
    (q2003GenericPositiveBorn_lintegral volume
      (intrinsicAllOccupationBasis μ e he) (intrinsicScaledCoherentVector μ e epsilon) rho hrho
      (intrinsicCoherent_resolution μ e he epsilon hepsilon))

/-- Every actual positive trace-one all-sector finite-mode state has the
literal source-normalized coherent Born probability. -/
theorem intrinsicPositiveHusimi_probability {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) (htrace : intrinsicOccupationTraceENN μ e he rho = 1) :
    Integrable (intrinsicCoherentBornDensity μ e epsilon rho) volume ∧
    (∫ z : Fin d → ℂ, intrinsicCoherentBornDensity μ e epsilon rho z) = 1 ∧
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ e epsilon rho) := by
  have h := q2003GenericPositiveBorn_probability volume
      (intrinsicAllOccupationBasis μ e he) (intrinsicScaledCoherentVector μ e epsilon) rho hrho
      (intrinsicCoherent_resolution μ e he epsilon hepsilon) htrace
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · unfold intrinsicCoherentBornDensity
      exact h.1.1
    · unfold intrinsicCoherentBornDensity
      exact h.1.2
  · simpa only [intrinsicCoherentBornDensity, intrinsicPositiveHusimiMeasure] using h.2

end LiebLiniger.FixedPeriod.Quantum
end
