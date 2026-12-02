import LiebLiniger.FixedPeriod.Spectral.PeriodQuasimomentumUpperCauchy
import NlsGge.Spectral.ActualGapsActionsE02_38
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The lower-half-plane representation is the Schwarz reflection of the
SAME actual period-L upper branch; no values of its totalized upper-branch
choice off the upper half-plane are used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.Analysis NlsGge.SpectralFoundations
variable (L : ℝ) [Fact (0 < L)]

/-- The physical raw full monodromy trace respects Schwarz reflection. -/
theorem rescaledPeriodRawDiscriminant_conj
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :
    periodRawDiscriminant L u (conj z) = conj (periodRawDiscriminant L u z) := by
  let q : PhysicalL2 := periodRescaledPhysicalPotential L u
  have h₁ : periodRawDiscriminant L u (conj z) =
      2 * actualPhysicalUnitHalfTrace32 q ((L : ℂ) * conj z) :=
    periodRawDiscriminant_eq_unit L u (conj z)
  have h₂ : periodRawDiscriminant L u z =
      2 * actualPhysicalUnitHalfTrace32 q ((L : ℂ) * z) :=
    periodRawDiscriminant_eq_unit L u z
  have hz : (L : ℂ) * conj z = conj ((L : ℂ) * z) := by
    rw [map_mul, Complex.conj_ofReal]
  have hc : actualPhysicalUnitHalfTrace32 q ((L : ℂ) * conj z) =
      conj (actualPhysicalUnitHalfTrace32 q ((L : ℂ) * z)) := by
    rw [hz, actualPhysicalUnitHalfTrace32_conj_E02_38]
  calc
    periodRawDiscriminant L u (conj z) =
        2 * actualPhysicalUnitHalfTrace32 q ((L : ℂ) * conj z) := h₁
    _ = 2 * conj (actualPhysicalUnitHalfTrace32 q ((L : ℂ) * z)) :=
      congrArg (fun w : ℂ => 2 * w) hc
    _ = conj (2 * actualPhysicalUnitHalfTrace32 q ((L : ℂ) * z)) := by
      simp only [map_mul, map_ofNat]
    _ = conj (periodRawDiscriminant L u z) := congrArg conj h₂.symm

/-- The reflected branch solves the SAME full physical monodromy equation. -/
theorem rescaledPeriodQuasimomentum_lower_full_trace
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) (hz : z.im < 0) :
    periodRawDiscriminant L u z =
      2 * Complex.cos ((L : ℂ) * conj (rescaledPeriodQuasimomentum L u (conj z))) := by
  have hp : 0 < (conj z).im := by simpa only [Complex.conj_im] using neg_pos.mpr hz
  have hc := congrArg conj (rescaledPeriodQuasimomentum_full_trace L u (conj z) hp)
  rw [rescaledPeriodRawDiscriminant_conj L u z, Complex.conj_conj] at hc
  simpa only [map_mul, map_ofNat, Complex.conj_ofReal, ← Complex.cos_conj] using hc

/-- On the inherited genuine unit-rescaled H¹ domain, the actual reflected
branch has the same absolutely integrable height kernel and 1/π coefficient. -/
theorem rescaledPeriodQuasimomentum_lower_cauchy
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hu : SobolevSquareSummable 1
      (physicalFourier (periodRescaledPhysicalPotential L u)))
    (z : ℂ) (hz : z.im < 0) :
    Integrable (fun t : ℝ => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) ∧
    conj (rescaledPeriodQuasimomentum L u (conj z)) = z +
      (1 / Real.pi : ℂ) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z) := by
  have hp : 0 < (conj z).im := by simpa only [Complex.conj_im] using neg_pos.mpr hz
  have hupp := rescaledPeriodQuasimomentum_upper_cauchy L u hu (conj z) hp
  let F : ℝ → ℂ := fun t => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - conj z)
  let G : ℝ → ℂ := fun t => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)
  have hFG (t : ℝ) : conj (F t) = G t := by
    dsimp only [F, G]
    rw [map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj]
  have hconj : Integrable (fun t : ℝ => conj (F t)) := by
    change Integrable (fun t : ℝ => Complex.conjCLE (F t))
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hupp.1
  have hG : Integrable G := hconj.congr (Eventually.of_forall hFG)
  have hInt : conj (∫ t : ℝ, F t) = ∫ t : ℝ, G t := by
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall hFG)
  refine ⟨hG, ?_⟩
  have heq := congrArg conj hupp.2
  change conj (rescaledPeriodQuasimomentum L u (conj z)) =
    z + (1 / Real.pi : ℂ) * ∫ t : ℝ, G t
  change conj (rescaledPeriodQuasimomentum L u (conj z)) =
    conj (conj z + (1 / Real.pi : ℂ) * ∫ t : ℝ, F t) at heq
  rw [map_add, map_mul, Complex.conj_conj, hInt] at heq
  simpa only [map_div₀, map_one, Complex.conj_ofReal] using heq
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
