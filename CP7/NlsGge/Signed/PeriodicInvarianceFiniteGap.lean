import NlsGge.Signed.PeriodicInvarianceBorel
import NlsGge.Signed.FiniteGapChartDensity

/-! The source finite-active-set NLS argument, in the SAME physical Birkhoff
chart and with the full signed charge energy and ordinary real planar volume.
Summability and positive finite partitions are the actual law's domain witnesses;
this module does not prove FP-02 or existence of those witnesses. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Birkhoff
namespace NlsGge.Signed.Periodic.Invariance
open NlsFlow FiniteGap

theorem unitL2_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    unitL2 L (finiteGapChart L hL Λ z) = unitChartL2 L Λ z := by
  rw [unitL2_eq_unitClass]
  exact toLp_unitize_finiteGapChart L hL Λ z (periodUnitize L (finiteGapChart L hL Λ z))
    (fun _ => rfl)

theorem unitL2_injective (L : ℝ) (hL : 0 < L) : Function.Injective (unitL2 L) := by
  intro u v h
  have he : periodUnitize L u = periodUnitize L v := unitClass_injective h
  simpa only [periodPhysicalize_unitize] using congrArg (periodPhysicalize L hL) he

theorem phiL_injective (L : ℝ) (hL : 0 < L) : Function.Injective (phiL L) := by
  intro u v h
  apply unitL2_injective L hL
  apply G6013.2.1.1
  apply lp.ext
  funext n
  have hn := congrFun h n
  change (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitL2 L u) n =
    (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitL2 L v) n at hn
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  exact mul_left_cancel₀ (inv_ne_zero hs) hn

theorem phiL_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) (n : ℤ) :
    phiL L (finiteGapChart L hL Λ z) n = extZeroFun Λ z n := by
  unfold phiL
  rw [unitL2_finiteGapChart]
  exact chart_coordinates L hL Λ z n

theorem finiteGap_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    NlsGge.ThirdConsultation.finiteGap (unitL2 L (finiteGapChart L hL Λ z)) := by
  rw [unitL2_finiteGapChart]
  apply (G6029 _).1.mp
  rw [physicalBirkhoff_unitChartL2]
  refine (extZeroFun_support_finite Λ z).subset ?_
  intro n hn
  simp only [Function.mem_support] at hn ⊢
  intro hzero
  apply hn
  change ((Real.sqrt L : ℂ) • extZeroLp Λ z) n = 0
  rw [lp.coeFn_smul, Pi.smul_apply]
  change (Real.sqrt L : ℂ) * extZeroFun Λ z n = 0
  rw [hzero, mul_zero]

/-- Actual NLS intertwines with the actual active-set phase rotation. -/
theorem physicalFlow_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) (t : ℝ) :
    physicalFlow L hL t (finiteGapChart L hL Λ z) =
      finiteGapChart L hL Λ (finiteRotation (physicalOmega L) Λ t z) := by
  apply phiL_injective L hL
  funext n
  rw [physical_phase_rotation L hL _ (finiteGap_finiteGapChart L hL Λ z), phiL_finiteGapChart]
  simp_rw [phiL_finiteGapChart]
  change Complex.exp (-Complex.I * ((t * physicalOmega L n
    (fun k => ‖extZero38 Λ z k‖ ^ 2) : ℝ) : ℂ)) * extZeroFun Λ z n =
      extZeroFun Λ (finiteRotation (physicalOmega L) Λ t z) n
  by_cases hn : n ∈ Λ
  · simp only [extZeroFun, hn, dite_true, finiteRotation]
  · simp only [extZeroFun, hn, dite_false, mul_zero]

/-- Conservation of every charge implies conservation of the complete energy;
no sum/integral interchange or charge truncation occurs. -/
theorem finiteGapDensity_nls (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ) (t : ℝ) (z : Λ → ℂ) :
    finiteGapDensity β L hL Λ hE (finiteRotation (physicalOmega L) Λ t z) =
      finiteGapDensity β L hL Λ hE z := by
  unfold finiteGapDensity finiteGapEnergy NlsGge.Signed.chargeEnergy
  rw [← physicalFlow_finiteGapChart L hL Λ z t]
  simp only [physical_all_charge_conservation L hL _ (finiteGap_finiteGapChart L hL Λ z)]

private theorem finiteRotation_eq_twist (L : ℝ) (Λ : Finset ℤ) (t : ℝ) :
    finiteRotation (physicalOmega L) Λ t =
      NlsGge.NLS38.twist (kappaΛ38 (physicalOmega L) Λ t) := by
  funext z i
  unfold finiteRotation NlsGge.NLS38.twist kappaΛ38
  congr 2
  push_cast
  ring

/-- The full signed finite-gap canonical coordinate probability is NLS invariant. -/
theorem finiteGapCoordinateMeasure_nls (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ)
    (hp : 0 < finiteGapPartition β L hL Λ hE) (hf : finiteGapPartition β L hL Λ hE < ⊤) (t : ℝ) :
    (finiteGapCoordinateMeasure β L hL Λ hE hp hf).map (finiteRotation (physicalOmega L) Λ t) =
      finiteGapCoordinateMeasure β L hL Λ hE hp hf := by
  unfold finiteGapCoordinateMeasure
  rw [Measure.map_smul _ (physical_rotation_volume L Λ t).measurable.aemeasurable]
  congr 1
  rw [finiteRotation_eq_twist]
  apply NlsGge.NLS38.map_withDensity_twist _
    (measurable_kappaΛ38 _ (measurable_physicalOmega L) Λ t) (kappaΛ38_rotate _ Λ t) _
    (measurable_finiteGapDensity_ofReal β L hL Λ hE)
  intro z
  rw [← finiteRotation_eq_twist]
  exact congrArg ENNReal.ofReal (finiteGapDensity_nls β L hL Λ hE t z)

/-- Borel pushforward equality on actual smooth periodic fields, for every
finite active set and every real time. -/
theorem finiteGapLaw_nls (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ)
    (hp : 0 < finiteGapPartition β L hL Λ hE) (hf : finiteGapPartition β L hL Λ hE < ⊤) (t : ℝ) :
    (finiteGapLaw β L hL Λ hE hp hf).map (physicalFlow L hL t) =
      finiteGapLaw β L hL Λ hE hp hf := by
  unfold finiteGapLaw
  rw [Measure.map_map (measurable_physicalFlow L hL t) (measurable_finiteGapChart L hL Λ)]
  have he : physicalFlow L hL t ∘ finiteGapChart L hL Λ =
      finiteGapChart L hL Λ ∘ finiteRotation (physicalOmega L) Λ t :=
    funext fun z => physicalFlow_finiteGapChart L hL Λ z t
  rw [he, ← Measure.map_map (measurable_finiteGapChart L hL Λ)
    (physical_rotation_volume L Λ t).measurable, finiteGapCoordinateMeasure_nls]
end NlsGge.Signed.Periodic.Invariance
