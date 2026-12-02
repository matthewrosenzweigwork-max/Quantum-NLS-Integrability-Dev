import LiebLiniger.FixedPeriod.Conditional.Nls004G30SobolevFields

/-! Frozen G30 Sobolev target selection and original Fourier weak limits.
The selection precedes coefficient bounds, and every binding holds for an
arbitrary bounds witness. This module does not import packet D's targets. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff MeasureTheory Filter Topology
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped NNReal BoundedContinuousFunction

local instance g30SobolevCarrierMeasurable (r : ℝ) :
    MeasurableSpace (SobolevCarrier38 r) := borel _
local instance g30SobolevCarrierBorel (r : ℝ) :
    BorelSpace (SobolevCarrier38 r) := ⟨rfl⟩
local instance g30SobolevHrMeasurable (L r : ℝ) :
    MeasurableSpace (PhysicalHr L r) := borel _
local instance g30SobolevHrBorel (L r : ℝ) :
    BorelSpace (PhysicalHr L r) := ⟨rfl⟩
local instance g30SobolevGeomTopology {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (s : ℝ) : TopologicalSpace (PhysicalGeomE b d s) :=
  physicalGeomTopology b d s
local instance g30SobolevGeomMeasurable {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (s : ℝ) : MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g30SobolevGeomBorel {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (s : ℝ) : BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩
local instance g30SobolevPhysicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance g30SobolevPhysicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩
local instance g30SobolevUnitHaarMeasurable : MeasurableSpace
    (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) :=
  physicalL2MeasurableSpace
local instance g30SobolevUnitHaarBorel : BorelSpace
    (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) :=
  physicalL2BorelSpace

/-- The G28 inverse-dilation target, transported by the coefficient identity.
The selection is independent of any subsequently supplied bounds witness. -/
def g30SobolevTargetLaw (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ) (s : ℝ≥0) :
    Measure (SobolevCarrier38 (s : ℝ)) := by
  classical
  exact if h : Nonempty (CoefficientBounds c) then
    (periodHrTargetLaw L s (1 / L) (one_div_pos.mpr Fact.out)
      (g30Base h.some L) g30Aux).map (g30CarrierEquiv L s).symm
  else 0

theorem g30SobolevTargetLaw_eq (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (s : ℝ≥0) :
    g30SobolevTargetLaw L c s =
      (periodHrTargetLaw L s (1 / L) (one_div_pos.mpr Fact.out)
        (g30Base hc L) g30Aux).map (g30CarrierEquiv L s).symm := by
  unfold g30SobolevTargetLaw
  rw [dite_eq_left (show Nonempty (CoefficientBounds c) from ⟨hc⟩)]
  rfl

theorem g30Sobolev_target_probability (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (s : ℝ≥0) :
    IsProbabilityMeasure (g30SobolevTargetLaw L c s) := by
  rw [g30SobolevTargetLaw_eq L hc s]
  have := periodHrTargetLaw_probability L s (1 / L)
    (one_div_pos.mpr (Fact.out : 0 < L)) (g30Base hc L) g30Aux g30Aux_lt
  exact (Measure.isProbabilityMeasure_map_iff
    (g30CarrierEquiv L s).symm.continuous.measurable.aemeasurable).2 inferInstance

/-- Synthesis agrees with the same normalized-unitary inverse as the L² target. -/
theorem g30Sobolev_synthesis_embed (L : ℝ) [Fact (0 < L)] (s : ℝ≥0)
    {lo up : ℝ} (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (a : ℝ)
    (u : PhysicalGeomE b d a) :
    physicalHrSynthesis L s s.property (embedEToPeriodHr L s b hb d a u) =
      (periodPhysicalNormalizedUnitary L).symm ((Real.sqrt L : ℂ)⁻¹ • u.val) := by
  have h := SLr_synthesis_embedEToPeriodHr L s s.property b hb d a u
  rw [periodPhysicalRescalingCLM_eq_sqrt_unitary] at h
  apply (periodPhysicalNormalizedUnitary L).injective
  rw [(periodPhysicalNormalizedUnitary L).apply_symm_apply]
  calc
    _ = (Real.sqrt L : ℂ)⁻¹ • ((Real.sqrt L : ℂ) •
        (periodPhysicalNormalizedUnitary L)
          (physicalHrSynthesis L s s.property (embedEToPeriodHr L s b hb d a u))) := by
      rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'), one_smul]
    _ = _ := congrArg (fun v : PhysicalL2 => (Real.sqrt L : ℂ)⁻¹ • v) h

private theorem g30Map_inverse_comp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (forward : A → B) (back : B → A) (f : B → C)
    (hf : Measurable f) (hforward : Measurable forward) (hback : Measurable back)
    (hcancel : ∀ x, forward (back x) = x) (μ : Measure B) :
    (μ.map back).map (f ∘ forward) = μ.map f := by
  rw [Measure.map_map (hf.comp hforward) hback]
  apply congrArg (fun g => μ.map g)
  funext x
  exact congrArg f (hcancel x)

private theorem g30Sobolev_map_carrier (L : ℝ) [Fact (0 < L)] (s : ℝ≥0)
    (μ : Measure (PhysicalHr L s)) :
    (μ.map (g30CarrierEquiv L s).symm).map (g30SobolevEmbedding L s) =
      μ.map (physicalHrSynthesis L s s.property) :=
  g30Map_inverse_comp (g30CarrierEquiv L s) (g30CarrierEquiv L s).symm
    (physicalHrSynthesis L s s.property)
    (measurable_physicalHrSynthesis L s s.property)
    (g30CarrierEquiv L s).continuous.measurable
    (g30CarrierEquiv L s).symm.continuous.measurable
    (g30CarrierEquiv L s).apply_symm_apply μ

private theorem g30Sobolev_period_target_binding (L : ℝ) [Fact (0 < L)]
    (s : ℝ≥0) {lo up : ℝ} (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (a : ℝ) :
    (periodHrTargetLaw L s b hb d a).map (physicalHrSynthesis L s s.property) =
      ((geomCandidateLaw b hb d a).map (fun u => u.val)).map
        (fun v => (periodPhysicalNormalizedUnitary L).symm
          ((Real.sqrt L : ℂ)⁻¹ • v)) := by
  let U : PhysicalL2 → LLFPPeriodPhysicalL2 L := fun v =>
    (periodPhysicalNormalizedUnitary L).symm ((Real.sqrt L : ℂ)⁻¹ • v)
  have hU : Measurable U :=
    ((periodPhysicalNormalizedUnitary L).symm.continuous.comp
      (continuous_id.const_smul (Real.sqrt L : ℂ)⁻¹)).measurable
  have hleft := Measure.map_map (measurable_physicalHrSynthesis L s s.property)
    (measurable_embedEToPeriodHr L s b hb d a) (μ := geomCandidateLaw b hb d a)
  have hright := Measure.map_map hU
    (continuous_physicalGeom_val b hb d a).measurable (μ := geomCandidateLaw b hb d a)
  refine hleft.trans ((congrArg (fun f => (geomCandidateLaw b hb d a).map f) ?_).trans hright.symm)
  funext u
  exact g30Sobolev_synthesis_embed L s b hb d a u

/-- The lifted target binds to the literal L² target expression for every bounds
witness. Packet D identifies this expression with its fixed g30TargetLaw. -/
theorem g30Sobolev_target_binding (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (s : ℝ≥0) :
    (g30SobolevTargetLaw L c s).map (g30SobolevEmbedding L s) =
      ((geomCandidateLaw (1 / L) (one_div_pos.mpr Fact.out)
        (g30Base hc L) g30Aux).map (fun u => u.val)).map
          (fun v => (periodPhysicalNormalizedUnitary L).symm
            ((Real.sqrt L : ℂ)⁻¹ • v)) := by
  calc
    _ = ((periodHrTargetLaw L s (1 / L) (one_div_pos.mpr Fact.out)
        (g30Base hc L) g30Aux).map (g30CarrierEquiv L s).symm).map
          (g30SobolevEmbedding L s) :=
      congrArg (fun μ => μ.map (g30SobolevEmbedding L s))
        (g30SobolevTargetLaw_eq L hc s)
    _ = (periodHrTargetLaw L s (1 / L) (one_div_pos.mpr Fact.out)
        (g30Base hc L) g30Aux).map (physicalHrSynthesis L s s.property) :=
      g30Sobolev_map_carrier L s _
    _ = _ := g30Sobolev_period_target_binding L s (1 / L)
      (one_div_pos.mpr Fact.out) (g30Base hc L) g30Aux

private def g30SobolevOriginalBase {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    BoundedCoefficients hc.lower hc.upper :=
  ⟨c, hc.lower_pos, hc.lower_le_upper, fun j => ⟨hc.lower_le j, hc.le_upper j⟩⟩

/-- The original physical Fourier-plane laws converge in every nonnegative real
Sobolev order; the geometric carrier exponent remains internal. -/
theorem g30Sobolev_weak (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (s : ℝ≥0) (f : SobolevCarrier38 (s : ℝ) →ᵇ ℝ) :
    Tendsto (fun N => ∫ z, f (g30SobolevFourierField L s N z) ∂nuL L c N) atTop
      (𝓝 (∫ u, f u ∂g30SobolevTargetLaw L c s)) := by
  let d := g30Base hc L
  have hb : 0 < 1 / L := one_div_pos.mpr (Fact.out : 0 < L)
  let F : PhysicalHr L s →ᵇ ℝ :=
    f.compContinuous ⟨(g30CarrierEquiv L s).symm, (g30CarrierEquiv L s).symm.continuous⟩
  have h := geom_G28_weak L s s.property (1 / L) hb d g30Aux g30Aux_gt g30Aux_lt F
  have hright : (∫ u, F u ∂periodHrTargetLaw L s (1 / L) hb d g30Aux) =
      ∫ u, f u ∂g30SobolevTargetLaw L c s := by
    rw [g30SobolevTargetLaw_eq L hc s,
      integral_map (g30CarrierEquiv L s).symm.continuous.measurable.aemeasurable
        f.continuous.aestronglyMeasurable]
    rfl
  have hleft (N : ℕ) :
      (∫ u, F u ∂periodHrFourierLaw L s (1 / L) hb d g30Aux g30Aux_gt N) =
        ∫ z, f (g30SobolevFourierField L s N z) ∂nuL L c N := by
    rw [periodHrFourierLaw_eq_plane,
      integral_map (measurable_periodHrFiniteLift L s (1 / L) hb d g30Aux g30Aux_gt N).aemeasurable
        F.continuous.aestronglyMeasurable]
    have hscale : (nuL L c N).map
        (fun z : FourierPlane N => fun i => (Real.sqrt L : ℂ) * z i) =
        nuN (1 / L) d.val N := nuL_map_scale L Fact.out (g30SobolevOriginalBase hc) N
    rw [← hscale, integral_map (f := fun z => F (periodHrFiniteLift L s (1 / L) hb d g30Aux g30Aux_gt N z))
      (by fun_prop : Measurable (fun z : FourierPlane N =>
        fun i => (Real.sqrt L : ℂ) * z i)).aemeasurable
      (F.continuous.comp (continuous_periodHrFiniteLift L s (1 / L) hb d
        g30Aux g30Aux_gt N)).aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => congrArg f
      (g30SobolevFourierField_eq L s (1 / L) hb d g30Aux g30Aux_gt N z).symm)
  rw [hright] at h
  exact h.congr hleft

#print axioms g30Map_inverse_comp
#print axioms g30Sobolev_map_carrier
#print axioms g30Sobolev_period_target_binding
#print axioms g30SobolevOriginalBase

end LiebLiniger.FixedPeriod.Conditional.Nls004
