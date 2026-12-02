import LiebLiniger.FixedPeriod.Quantum.PeriodPotentialMassScaling
import NlsGge.Definitions.PilotInterfaces

/-! The actual physical period rescaling as a bounded complex-linear map.
It is built from the existing physical-volume/Haar unitary and the genuine
Haar-preserving circle dilation; its value is the existing q=L*u(L·). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot
variable (L : ℝ) [Fact (0 < L)]

/-- The actual S_L is bounded and complex linear, with physical length-L
volume in the domain and unit Haar in the codomain. -/
def periodPhysicalRescalingCLM :
    Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℂ] PhysicalL2 :=
  (Real.sqrt L : ℂ) •
    ((Lp.compMeasurePreservingₗᵢ ℂ (periodDilationEquiv L)
      (periodDilationEquiv_measurePreserving_haar L)).toContinuousLinearMap.comp
        (physicalHaarL2Equiv L).toLinearIsometry.toContinuousLinearMap)

/-- The map is the SAME actual field q=L*u(L·), not a substitute scaling. -/
theorem periodPhysicalRescalingCLM_apply
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    periodPhysicalRescalingCLM L u = periodRescaledPhysicalPotential L u := by
  let U := physicalHaarL2Equiv L u
  let P : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) →ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    Lp.compMeasurePreservingₗᵢ ℂ (periodDilationEquiv L)
      (periodDilationEquiv_measurePreserving_haar L)
  have h1 := Lp.coeFn_smul (Real.sqrt L : ℂ) (P U)
  have h2 := Lp.coeFn_compMeasurePreserving U (periodDilationEquiv_measurePreserving_haar L)
  have h3 := (periodDilationEquiv_measurePreserving_haar L).quasiMeasurePreserving.ae_eq_comp
    (physicalHaarL2Equiv_coeFn L u)
  have h4 := periodRescaledPhysicalPotential_coeFn L u
  have hs : (Real.sqrt L : ℂ)*(Real.sqrt L : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Fact.out : 0 < L).le
  apply Lp.ext
  filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
  change ((Real.sqrt L : ℂ) • P U) y = periodRescaledPhysicalPotential L u y
  rw [hy1]
  change (Real.sqrt L : ℂ) * (P U) y = _
  change (P U) y = U (periodDilationEquiv L y) at hy2
  rw [hy2]
  change (Real.sqrt L : ℂ) * U (periodDilationEquiv L y) = _
  change U (periodDilationEquiv L y) =
    (Real.sqrt L : ℂ) * u (periodDilationEquiv L y) at hy3
  rw [hy3, hy4, ← mul_assoc, hs]

/-- The physical squared norm scales by exactly L, including the zero field. -/
theorem periodPhysicalRescalingCLM_norm_sq
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ‖periodPhysicalRescalingCLM L u‖ ^ 2 = L * ‖u‖ ^ 2 := by
  rw [periodPhysicalRescalingCLM_apply]
  exact periodRescaledPhysicalPotential_norm_sq L u

/-- The full complex inner product, hence its imaginary symplectic part,
scales by exactly L on the actual physical L² carriers. -/
theorem periodPhysicalRescalingCLM_inner
    (h k : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    inner ℂ (periodPhysicalRescalingCLM L h) (periodPhysicalRescalingCLM L k) =
      (L : ℂ) * inner ℂ h k := by
  let P : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) →ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    Lp.compMeasurePreservingₗᵢ ℂ (periodDilationEquiv L)
      (periodDilationEquiv_measurePreserving_haar L)
  change inner ℂ ((Real.sqrt L : ℂ) • P (physicalHaarL2Equiv L h))
      ((Real.sqrt L : ℂ) • P (physicalHaarL2Equiv L k)) = _
  rw [inner_smul_left, inner_smul_right, P.inner_map_map,
    (physicalHaarL2Equiv L).inner_map_map]
  have hs : (Real.sqrt L : ℂ)*(Real.sqrt L : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Fact.out : 0 < L).le
  simp only [Complex.conj_ofReal]
  rw [← mul_assoc, hs]
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
