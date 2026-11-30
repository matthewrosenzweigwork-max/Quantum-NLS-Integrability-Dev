import NlsGge.Signed.PhysicalPeriodMonodromy
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.Retained.Birkhoff
import NlsGge.Signed.Retained.SpectralTrace
import NlsGge.Spectral.ActualActionSumE02_38

/-! Exact physical actions, mass and every spectral moment, for the same
physicalBirkhoff and the actual physical monodromy. Source/dependency
certification of the imported unit theorems remains a separate gate. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.HierarchyRiccati.Core NlsGge.Hierarchy.Positive
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe

theorem physicalAction_eq_unit_action (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (n : ℤ) :
    physicalAction L u n = L⁻¹ * ‖physicalBirkhoff (unitL2 L u) n‖ ^ 2 := by
  unfold physicalAction physicalPhi
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, inv_pow, Real.sq_sqrt hL.le]

theorem physical_mass_hasSum (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    HasSum (physicalAction L u) (periodCharge 0 L u.val.toFun) := by
  let v := periodUnitize L u
  have htr := (positive_charge_spectral_trace v.val.toFun
    (smoothPeriodic_contDiff 1 v) v.property).2.1 0
  have hn := (actualGapHeight_integral_eq_normSq_E02_38
    (smoothL2_38 v.val.toFun (smoothPeriodic_contDiff 1 v) v.property)
    (smoothL2_38_sobolev v.val.toFun (smoothPeriodic_contDiff 1 v) v.property)).2
  have hm : ‖unitL2 L u‖ ^ 2 = periodCharge 0 1 v.val.toFun := by
    rw [physical_unitL2_eq_smoothL2]
    exact hn.symm.trans (by simpa only [mul_zero, pow_zero, one_mul] using htr.2.1.symm)
  have hs := (actual_birkhoff_interface.2.2.2.2.2.1 (unitL2 L u)).mul_left L⁻¹
  have hq := periodCharge_periodUnitize L hL u 0
  rw [hm, hq] at hs
  rw [show physicalAction L u =
    (fun n => L⁻¹ * ‖physicalBirkhoff (unitL2 L u) n‖ ^ 2) from
      funext (physicalAction_eq_unit_action L hL u)]
  simpa only [mul_zero, zero_add, pow_one, inv_mul_cancel_left₀ hL.ne'] using hs

theorem physicalHeight_eq_unit_height (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (x : ℝ) :
    physicalHeight L u x = L⁻¹ * actualGapHeightE02_38 (unitL2 L u) (L * x) := by
  rw [physicalHeight_period_scaling L hL, inv_mul_cancel_left₀ hL.ne']

theorem physical_gap_action (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℤ) :
    IntervalIntegrable (physicalHeight L u) volume (gapLower L u n) (gapUpper L u n) ∧
    physicalAction L u n = (2 * L / Real.pi) *
      ∫ x in (gapLower L u n)..(gapUpper L u n), physicalHeight L u x := by
  have hc : Continuous (physicalHeight L u) := by
    have hh : Continuous (fun x : ℝ => actualGapHeightE02_38 (unitL2 L u) (L * x)) :=
      (continuous_actualGapHeightE02_38 (unitL2 L u)).comp
        (continuous_const.mul continuous_id : Continuous (fun x : ℝ => L * x))
    have hh' : Continuous (fun x : ℝ => L⁻¹ * actualGapHeightE02_38 (unitL2 L u) (L * x)) :=
      continuous_const.mul hh
    exact hh'.congr (fun x => (physicalHeight_eq_unit_height L hL u x).symm)
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  have htr := (positive_charge_spectral_trace (periodUnitize L u).val.toFun
    (smoothPeriodic_contDiff 1 (periodUnitize L u)) (periodUnitize L u).property).1 n
  rw [← physical_unitL2_eq_smoothL2 L u] at htr
  rw [physicalAction_eq_unit_action L hL, htr.2, htr.1]
  simp_rw [physicalHeight_eq_unit_height L hL]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ hL.ne']
  simp only [gapLower, gapUpper, mul_div_cancel₀ _ hL.ne', smul_eq_mul]
  field_simp

theorem physical_spectral_moment (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    Integrable (fun x : ℝ => (2 * x) ^ (2 * j) * physicalHeight L u x) ∧
    periodCharge j L u.val.toFun = (2 * L / Real.pi) *
      ∫ x : ℝ, (2 * x) ^ (2 * j) * physicalHeight L u x := by
  let g : ℝ → ℝ := fun x => (2 * x) ^ (2 * j) * actualGapHeightE02_38 (unitL2 L u) x
  have htr := (positive_charge_spectral_trace (periodUnitize L u).val.toFun
    (smoothPeriodic_contDiff 1 (periodUnitize L u)) (periodUnitize L u).property).2.1 j
  rw [← physical_unitL2_eq_smoothL2 L u] at htr
  have he : (fun x : ℝ => (2 * x) ^ (2 * j) * physicalHeight L u x) =
      fun x => (L ^ (2 * j + 1))⁻¹ * g (L * x) := by
    funext x
    rw [physicalHeight_eq_unit_height L hL]
    dsimp only [g]
    rw [show 2 * (L * x) = L * (2 * x) by ring, mul_pow, pow_succ]
    field_simp
    simp only [mul_pow]
    ring
  have hg : Integrable g := htr.1
  have hgL := hg.comp_mul_left' hL.ne'
  have hint : Integrable (fun x : ℝ => (2 * x) ^ (2 * j) * physicalHeight L u x) := by
    rw [he]
    exact hgL.const_mul _
  refine ⟨hint, ?_⟩
  have hq := periodCharge_periodUnitize L hL u j
  have hi : (∫ x : ℝ, (2 * x) ^ (2 * j) * physicalHeight L u x) =
      (L ^ (2 * j + 1))⁻¹ * (L⁻¹ * ∫ x : ℝ, g x) := by
    rw [he, integral_const_mul, Measure.integral_comp_mul_left]
    rw [abs_of_pos (inv_pos.mpr hL)]
    rfl
  have ht : L ^ (2 * j + 1) * periodCharge j L u.val.toFun =
      (2 / Real.pi) * ∫ x : ℝ, g x := hq.symm.trans htr.2.1
  rw [hi]
  apply (mul_left_cancel₀ (pow_ne_zero _ hL.ne'))
  rw [ht]
  field_simp

end NlsGge.Signed.Periodic
