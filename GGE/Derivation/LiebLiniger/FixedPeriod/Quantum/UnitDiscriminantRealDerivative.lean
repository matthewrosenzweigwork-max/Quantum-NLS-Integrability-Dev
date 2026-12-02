import NlsGge.GK38.PairRealBridge
import NlsGge.GK38.GradFundamental

/-! The real Fréchet derivative of the SAME actual unit physical full
monodromy trace is the restriction of the independently constructed complex
GK pair gradient to the actual real slice. No real-Hamiltonian assertion. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.GK38 NlsGge.SpectralFoundations

/-- Actual real derivative of the full unit physical trace, obtained by
restriction of scalars and the real-slice continuous linear map. -/
theorem hasFDerivAt_unitFullDiscriminant_realSlice (q : PhysicalL2) (z : ℂ) :
    HasFDerivAt (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z)
      (((gradDiscrimCLM (realSlice q) z).restrictScalars ℝ).comp realSlice) q := by
  have h := ((hasFDerivAt_discrim z (realSlice q)).restrictScalars ℝ).comp q
    realSlice.hasFDerivAt
  have heq : (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z) =
      fun v : PhysicalL2 => discrim (realSlice v) z := by
    funext v
    exact (discrim_realSlice v z).symm
  rw [heq]
  exact h

/-- The independent GK pair gradient evaluates the real physical derivative
on the literal real-slice image of each SAME L² direction. -/
theorem fderiv_unitFullDiscriminant_realSlice (q h : PhysicalL2) (z : ℂ) :
    (fderiv ℝ (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z) q) h =
      gradDiscrimCLM (realSlice q) z (realSlice h) := by
  rw [(hasFDerivAt_unitFullDiscriminant_realSlice q z).fderiv]
  rfl

/-- The physical derivative equals the original independent pair-gradient
integral on the real-slice direction. -/
theorem fderiv_unitFullDiscriminant_integral (q h : PhysicalL2) (z : ℂ) :
    (fderiv ℝ (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z) q) h =
      ∫ s in (0 : ℝ)..1,
        gradDiscrim38 (realSlice q) z s 0 * potRepFst38 (realSlice h) s +
          gradDiscrim38 (realSlice q) z s 1 * potRepSnd38 (realSlice h) s := by
  rw [fderiv_unitFullDiscriminant_realSlice, gradDiscrimCLM_apply]
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
