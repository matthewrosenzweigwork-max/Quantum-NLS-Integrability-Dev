import NlsGge.Sobolev.RealBasis
set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace NlsGge.Pilot
open NlsGge.Pilot
variable (w : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < w n)]
def rawCoordinateCLM (n : ℤ) : WeightedRealHilbert w →L[ℝ] ℂ := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let ev : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] ℂ :=
    lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
  let iso : WeightedHilbert w →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
    (weightedIsometry w).toContinuousLinearEquiv.toContinuousLinearMap
  exact (((Real.sqrt (w n) : ℂ)⁻¹) • (ev.comp iso)).restrictScalars ℝ

theorem rawCoordinateCLM_apply (n : ℤ) (x : WeightedRealHilbert w) :
    rawCoordinateCLM w n x = (show WeightedHilbert w from x) n := by
  change (Real.sqrt (w n) : ℂ)⁻¹ *
    ((weightedIsometry w) (show WeightedHilbert w from x)) n = _
  rw [weightedIsometry_apply]
  simp only [weightedCoordinates]
  rw [← mul_assoc, inv_mul_cancel₀ (weightSqrt_ne_zero w n), one_mul]
end NlsGge.Pilot
