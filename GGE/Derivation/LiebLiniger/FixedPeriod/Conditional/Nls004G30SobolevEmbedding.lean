import LiebLiniger.FixedPeriod.Conditional.Nls004G30SobolevCarrier
import LiebLiniger.FixedPeriod.Conditional.Nls004G28FinalCore

/-! G30's frozen physical embedding. The continuity proof is the literal
multiplier-at-least-one argument of G20PhysicalMaps, at the given period L. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff MeasureTheory AddCircle
open LiebLiniger.FixedPeriod.Quantum
open scoped NNReal

local instance g30SobolevEmbeddingCarrierMeasurable (r : ℝ) :
    MeasurableSpace (SobolevCarrier38 r) := borel _
local instance g30SobolevEmbeddingCarrierBorel (r : ℝ) :
    BorelSpace (SobolevCarrier38 r) := ⟨rfl⟩
local instance g30SobolevEmbeddingPhysicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance g30SobolevEmbeddingPhysicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩

/-- The frozen coefficient-preserving physical inclusion. -/
def g30SobolevEmbedding (L : ℝ) [Fact (0 < L)] (s : ℝ≥0)
    (u : SobolevCarrier38 (s : ℝ)) : LLFPPeriodPhysicalL2 L :=
  physicalHrSynthesis L s s.property (g30CarrierEquiv L s u)

private theorem g30Synthesis_continuous (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r) :
    Continuous (physicalHrSynthesis L r hr) := by
  have hbound (x : PhysicalHr L r) (n : ℤ) :
      ‖(x : ℤ → ℂ) n‖ ≤
        ‖weightedCoordinates (physicalHrWeight L r) (x : ℤ → ℂ) n‖ := by
    change ‖(x : ℤ → ℂ) n‖ ≤
      ‖(Real.sqrt (physicalHrWeight L r n) : ℂ) * (x : ℤ → ℂ) n‖
    rw [physicalHrWeight, Real.sqrt_sq (sobolevWeight_pos L r n).le,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos L r n)]
    have hw : 1 ≤ LLFPQ3009SobolevWeight L r n :=
      Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _))
        (div_nonneg hr (by norm_num))
    exact le_mul_of_one_le_left (norm_nonneg _) hw
  have hmem (x : PhysicalHr L r) : Memℓp (fun n => (x : ℤ → ℂ) n) 2 :=
    (show WeightedHilbert (physicalHrWeight L r) from x).property.mono' (hbound x)
  let f : PhysicalHr L r →ₗ[ℝ] lp (fun _ : ℤ => ℂ) 2 :=
    { toFun := fun x => ⟨fun n => (x : ℤ → ℂ) n, hmem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf (x : PhysicalHr L r) : ‖f x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    change ‖f x‖ ≤ ‖weightedLinearMap (physicalHrWeight L r) x‖
    exact lp.norm_mono (by norm_num) (hbound x)
  let fc : PhysicalHr L r →L[ℝ] lp (fun _ : ℤ => ℂ) 2 := f.mkContinuous 1 hf
  have hc : Continuous (fun x => (physicalHaarL2Equiv L).symm
      ((fourierBasis (T := L)).repr.symm (fc x))) :=
    (physicalHaarL2Equiv L).symm.continuous.comp
      ((fourierBasis (T := L)).repr.symm.continuous.comp fc.continuous)
  exact hc

theorem continuous_g30SobolevEmbedding (L : ℝ) [Fact (0 < L)] (s : ℝ≥0) :
    Continuous (g30SobolevEmbedding L s) :=
  (g30Synthesis_continuous L s s.property).comp (g30CarrierEquiv L s).continuous

theorem g30Sobolev_embedding_measurable (L : ℝ) [Fact (0 < L)] (s : ℝ≥0) :
    Measurable (g30SobolevEmbedding L s) :=
  (continuous_g30SobolevEmbedding L s).measurable

theorem g30Sobolev_embedding_coefficients (L : ℝ) [Fact (0 < L)] (s : ℝ≥0)
    (u : SobolevCarrier38 (s : ℝ)) (m : ℤ) :
    periodFourierCoefficient L (g30SobolevEmbedding L s u) m = carrierCoe38 (s : ℝ) u m := by
  exact (physicalHrSynthesis_coefficient L (s : ℝ) s.property
    (g30CarrierEquiv L s u) m).trans (g30CarrierEquiv_apply L s u m)

#print axioms g30Synthesis_continuous

end LiebLiniger.FixedPeriod.Conditional.Nls004
