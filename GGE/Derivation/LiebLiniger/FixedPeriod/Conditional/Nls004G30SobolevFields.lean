import LiebLiniger.FixedPeriod.Conditional.Nls004G30SobolevEmbedding
import LiebLiniger.FixedPeriod.Conditional.Nls004G28FinalLaws
import LiebLiniger.FixedPeriod.Conditional.Nls004G26Law

/-! Frozen G30 finite Sobolev lifts, independent of coefficients and bounds. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff MeasureTheory
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped NNReal

local instance g30SobolevFieldsCarrierMeasurable (r : ℝ) :
    MeasurableSpace (SobolevCarrier38 r) := borel _
local instance g30SobolevFieldsCarrierBorel (r : ℝ) :
    BorelSpace (SobolevCarrier38 r) := ⟨rfl⟩
local instance g30SobolevFieldsHrMeasurable (L r : ℝ) :
    MeasurableSpace (PhysicalHr L r) := borel _
local instance g30SobolevFieldsHrBorel (L r : ℝ) :
    BorelSpace (PhysicalHr L r) := ⟨rfl⟩
local instance g30SobolevFieldsPhysicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance g30SobolevFieldsPhysicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩

private def g30FiniteBase : BoundedCoefficients 1 1 :=
  ⟨fun _ => 1, zero_lt_one, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩

/-- The original finite Fourier field lifted by its physical coefficients.
The geometric parameters in the finite-lift constructor disappear from its
coefficient formula; no coefficient family is used to select this field. -/
def g30SobolevFourierField (L : ℝ) [Fact (0 < L)] (s : ℝ≥0)
    (N : ℕ) (z : FourierPlane N) : SobolevCarrier38 (s : ℝ) :=
  (g30CarrierEquiv L s).symm
    (periodHrFiniteLift L s 1 zero_lt_one g30FiniteBase g30Aux g30Aux_gt N
      (fun i => (Real.sqrt L : ℂ) * z i))

theorem g30SobolevFourierField_eq (L : ℝ) [Fact (0 < L)] (s : ℝ≥0)
    {lo up : ℝ} (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (a : ℝ) (ha : 1 / 2 < a) (N : ℕ) (z : FourierPlane N) :
    g30SobolevFourierField L s N z =
      (g30CarrierEquiv L s).symm
        (periodHrFiniteLift L s b hb d a ha N
          (fun i => (Real.sqrt L : ℂ) * z i)) := by
  unfold g30SobolevFourierField
  congr 1
  apply Subtype.ext
  funext n
  rw [periodHrFiniteLift_coefficient, periodHrFiniteLift_coefficient]

theorem continuous_g30SobolevFourierField (L : ℝ) [Fact (0 < L)]
    (s : ℝ≥0) (N : ℕ) : Continuous (g30SobolevFourierField L s N) :=
  (g30CarrierEquiv L s).symm.continuous.comp
    ((continuous_periodHrFiniteLift L s 1 zero_lt_one g30FiniteBase
      g30Aux g30Aux_gt N).comp (by fun_prop))

theorem g30Sobolev_field_measurable (L : ℝ) [Fact (0 < L)]
    (s : ℝ≥0) (N : ℕ) : Measurable (g30SobolevFourierField L s N) :=
  (continuous_g30SobolevFourierField L s N).measurable

theorem g30Sobolev_field_binding (L : ℝ) [Fact (0 < L)] (s : ℝ≥0)
    (N : ℕ) (z : FourierPlane N) :
    g30SobolevEmbedding L s (g30SobolevFourierField L s N z) =
      nls004FourierField L N z := by
  have h := SLr_synthesis_periodHrFiniteLift L s s.property 1 zero_lt_one
    g30FiniteBase g30Aux g30Aux_gt N (fun i => (Real.sqrt L : ℂ) * z i)
  change physicalHrSynthesis L s s.property
    (g30CarrierEquiv L s ((g30CarrierEquiv L s).symm _)) = _
  rw [(g30CarrierEquiv L s).apply_symm_apply]
  apply (periodPhysicalNormalizedUnitary L).injective
  have hfield := periodRescaledPhysicalPotential_periodFourierFieldL2 L N z
  rw [← periodPhysicalRescalingCLM_apply] at hfield
  have heq := h.trans hfield.symm
  simp_rw [periodPhysicalRescalingCLM_eq_sqrt_unitary] at heq
  exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne')) heq

#print axioms g30FiniteBase

end LiebLiniger.FixedPeriod.Conditional.Nls004
