import LiebLiniger.FixedPeriod.Conditional.Nls004G30Base
import LiebLiniger.FixedPeriod.Conditional.Nls004G19Laws
import LiebLiniger.FixedPeriod.Conditional.Nls004G20PhysicalMaps
import LiebLiniger.FixedPeriod.Conditional.Nls004G26Law

/-! Witness-independent fixed-period targets and their original Fourier limits.
Support only; independent source-aware review is still required. -/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory Filter Topology NlsGge NlsGge.Pilot NlsGge.Birkhoff
open NlsGge.ThirdConsultation.Common
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal BoundedContinuousFunction

local instance g30TargetGeomTopology {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (s : ℝ) : TopologicalSpace (PhysicalGeomE b d s) :=
  physicalGeomTopology b d s
local instance g30TargetGeomMeasurable {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (s : ℝ) : MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g30TargetGeomBorel {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (s : ℝ) : BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩
local instance g30TargetPhysicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance g30TargetPhysicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩
local instance g30TargetUnitHaarMeasurable : MeasurableSpace
    (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) :=
  physicalL2MeasurableSpace
local instance g30TargetUnitHaarBorel : BorelSpace
    (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) :=
  physicalL2BorelSpace

/-- The inverse physical dilation; its sqrt L factor is retained. -/
def g30U (L : ℝ) [Fact (0 < L)] (v : PhysicalL2) : LLFPPeriodPhysicalL2 L :=
  (periodPhysicalNormalizedUnitary L).symm ((Real.sqrt L : ℂ)⁻¹ • v)

theorem continuous_g30U (L : ℝ) [Fact (0 < L)] : Continuous (g30U L) :=
  (periodPhysicalNormalizedUnitary L).symm.continuous.comp
    (continuous_id.const_smul (Real.sqrt L : ℂ)⁻¹)

/-- The frozen selection is fixed before any supplied bounds witness. -/
def g30TargetNormalizer (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ) : ℝ := by
  classical
  exact if h : Nonempty (CoefficientBounds c) then
    geomCandidateZ (1 / L) (one_div_pos.mpr Fact.out) (g30Base h.some L) g30Aux
  else 0

/-- The frozen physical target selection, with the original inverse dilation. -/
def g30TargetLaw (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ) :
    Measure (LLFPPeriodPhysicalL2 L) := by
  classical
  exact if h : Nonempty (CoefficientBounds c) then
    ((geomCandidateLaw (1 / L) (one_div_pos.mpr Fact.out) (g30Base h.some L) g30Aux).map
      (fun u => u.val)).map (g30U L)
  else 0

/-- Bounds witnesses change only proof arguments in the literal candidate. -/
theorem g30TargetNormalizer_eq (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) :
    g30TargetNormalizer L c =
      geomCandidateZ (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L) g30Aux := by
  unfold g30TargetNormalizer
  rw [dite_eq_left (show Nonempty (CoefficientBounds c) from ⟨hc⟩)]
  rfl

theorem g30TargetLaw_eq (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) :
    g30TargetLaw L c =
      ((geomCandidateLaw (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L) g30Aux).map
        (fun u => u.val)).map (g30U L) := by
  unfold g30TargetLaw
  rw [dite_eq_left (show Nonempty (CoefficientBounds c) from ⟨hc⟩)]
  rfl

theorem g30TargetNormalizer_pos (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) : 0 < g30TargetNormalizer L c := by
  rw [g30TargetNormalizer_eq L hc]
  exact geomCandidateZ_pos _ _ _ _ g30Aux_lt

theorem g30TargetLaw_probability (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) : IsProbabilityMeasure (g30TargetLaw L c) := by
  rw [g30TargetLaw_eq L hc]
  have := geomCandidateLaw_probability (1 / L) (one_div_pos.mpr (Fact.out : 0 < L))
    (g30Base hc L) g30Aux g30Aux_lt
  have hm := (continuous_physicalGeom_val (1 / L) (one_div_pos.mpr (Fact.out : 0 < L))
    (g30Base hc L) g30Aux).measurable
  apply (Measure.isProbabilityMeasure_map_iff
    (continuous_g30U L).measurable.aemeasurable).2
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

private def g30OriginalBase {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    BoundedCoefficients hc.lower hc.upper :=
  ⟨c, hc.lower_pos, hc.lower_le_upper, fun j => ⟨hc.lower_le j, hc.le_upper j⟩⟩

theorem g30Target_relative_limit (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) :
    Tendsto (relativeZL L c) atTop (𝓝 (g30TargetNormalizer L c)) := by
  rw [g30TargetNormalizer_eq L hc]
  have h := (geom_G19 (1 / L) (one_div_pos.mpr (Fact.out : 0 < L))
    (g30Base hc L) g30Aux g30Aux_gt g30Aux_lt).2.1
  have heq : relativeZ (1 / L) (g30Base hc L).val = relativeZL L c := by
    funext N
    exact relativeZ_scale L Fact.out (g30OriginalBase hc) N
  rwa [heq] at h

/-- Inverse dilation recovers the original period-L Fourier field. -/
theorem g30U_planeL2_scale (L : ℝ) [Fact (0 < L)] (N : ℕ) (z : FourierPlane N) :
    g30U L (planeL2 N (fun i => (Real.sqrt L : ℂ) * z i)) =
      periodFourierFieldL2 L N z := by
  have h := periodRescaledPhysicalPotential_periodFourierFieldL2 L N z
  rw [← periodPhysicalRescalingCLM_apply, periodPhysicalRescalingCLM_eq_sqrt_unitary] at h
  unfold g30U
  rw [← h, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'),
    one_smul, LinearIsometryEquiv.symm_apply_apply]

/-- Original raw plane laws converge weakly to the selected physical target. -/
theorem g30Target_l2_weak (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (f : LLFPPeriodPhysicalL2 L →ᵇ ℝ) :
    Tendsto (fun N => ∫ z, f (periodFourierFieldL2 L N z) ∂nuL L c N) atTop
      (𝓝 (∫ u, f u ∂g30TargetLaw L c)) := by
  let d := g30Base hc L
  have hb : 0 < 1 / L := one_div_pos.mpr (Fact.out : 0 < L)
  have hv := continuous_physicalGeom_val (1 / L) hb d g30Aux
  let F : PhysicalGeomE (1 / L) d g30Aux →ᵇ ℝ :=
    f.compContinuous ⟨fun u => g30U L u.val, (continuous_g30U L).comp hv⟩
  have h := geom_G19_weak (1 / L) hb d g30Aux g30Aux_gt g30Aux_lt F
  have hright : (∫ u, F u ∂geomCandidateLaw (1 / L) hb d g30Aux) =
      ∫ u, f u ∂g30TargetLaw L c := by
    rw [g30TargetLaw_eq L hc,
      integral_map (continuous_g30U L).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact (integral_map hv.measurable.aemeasurable
      (f := fun v : PhysicalL2 => f (g30U L v))
      (f.continuous.comp (continuous_g30U L)).aestronglyMeasurable).symm
  have hleft (N : ℕ) : (∫ u, F u ∂geomFourierLaw (1 / L) hb d g30Aux g30Aux_gt N) =
      ∫ z, f (periodFourierFieldL2 L N z) ∂nuL L c N := by
    rw [geomFourierLaw, integral_map
      (continuous_geomFourierPhysicalLift (1 / L) hb d g30Aux g30Aux_gt N).measurable.aemeasurable
      F.continuous.aestronglyMeasurable]
    change (∫ z, f (g30U L (geomFourierPhysicalLift (1 / L) hb d g30Aux g30Aux_gt N z).val)
      ∂nuN (1 / L) d.val N) = _
    simp_rw [geomFourierPhysicalLift_val]
    have hscale : (nuL L c N).map
        (fun z : FourierPlane N => fun i => (Real.sqrt L : ℂ) * z i) =
        nuN (1 / L) d.val N := nuL_map_scale L Fact.out (g30OriginalBase hc) N
    rw [← hscale,
      integral_map (f := fun z : FourierPlane N => f (g30U L (planeL2 N z)))
        (by fun_prop : Measurable (fun z : FourierPlane N =>
        fun i => (Real.sqrt L : ℂ) * z i)).aemeasurable
        ((f.continuous.comp (continuous_g30U L)).comp
          (continuous_planeL2 N)).aestronglyMeasurable]
    simp_rw [g30U_planeL2_scale]
  rw [hright] at h
  exact h.congr hleft

end LiebLiniger.FixedPeriod.Conditional.Nls004
