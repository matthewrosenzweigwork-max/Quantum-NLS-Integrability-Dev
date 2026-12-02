import LiebLiniger.FixedPeriod.Conditional.Nls004G28FinalEmbedding
import LiebLiniger.FixedPeriod.Conditional.Nls004G20Final

/-! G28 final assembly, part 3. These are the inverse-SLr pushforwards of the
accepted geometric Fourier and candidate laws, first identified at period one.
No convergence premise is assumed: the only convergence input is geom_G20.
The period-L raw-density/energy change of variables is G26's separate binding;
these declarations identify the transported laws and their same L² fields. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Birkhoff MeasureTheory Filter Topology
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped BoundedContinuousFunction
variable {lo up : ℝ}
local instance g28FinalLawsUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance g28FinalLawsTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance g28FinalLawsMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g28FinalLawsBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩
local instance g28FinalLawsHrMeasurableSpace (L r : ℝ) :
    MeasurableSpace (PhysicalHr L r) := borel _
local instance g28FinalLawsHrBorelSpace (L r : ℝ) :
    BorelSpace (PhysicalHr L r) := ⟨rfl⟩
local instance g28FinalLawsL2MeasurableSpace (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance g28FinalLawsL2BorelSpace (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩

/-- G20's original Fourier law, transported into the literal period-L H^r. -/
def periodHrFourierLaw (L r : ℝ) [Fact (0 < L)] (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    Measure (PhysicalHr L r) :=
  (geomFourierLaw b hb d s hs N).map (embedEToPeriodHr L r b hb d s)

/-- G20's independently identified candidate law transported by the same map. -/
def periodHrTargetLaw (L r : ℝ) [Fact (0 < L)] (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) : Measure (PhysicalHr L r) :=
  (geomCandidateLaw b hb d s).map (embedEToPeriodHr L r b hb d s)

theorem periodHrFourierLaw_one (r : ℝ) (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    periodHrFourierLaw 1 r b hb d s hs N =
      (geomFourierLaw b hb d s hs N).map (embedEToHr b hb d s r) := by
  unfold periodHrFourierLaw
  congr 1
  exact funext (embedEToPeriodHr_one r b hb d s)

theorem periodHrTargetLaw_one (r : ℝ) (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    periodHrTargetLaw 1 r b hb d s =
      (geomCandidateLaw b hb d s).map (embedEToHr b hb d s r) := by
  unfold periodHrTargetLaw
  congr 1
  exact funext (embedEToPeriodHr_one r b hb d s)

theorem periodHrFourierLaw_eq_transport (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) :
    periodHrFourierLaw L r b hb d s hs N =
      ((geomFourierLaw b hb d s hs N).map (embedEToHr b hb d s r)).map
        (SLr L r).symm := by
  rw [Measure.map_map (SLr L r).symm.continuous.measurable
    (measurable_embedEToHr b hb d s r)]
  rfl

theorem periodHrTargetLaw_eq_transport (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    periodHrTargetLaw L r b hb d s =
      ((geomCandidateLaw b hb d s).map (embedEToHr b hb d s r)).map
        (SLr L r).symm := by
  rw [Measure.map_map (SLr L r).symm.continuous.measurable
    (measurable_embedEToHr b hb d s r)]
  rfl

theorem periodHrFourierLaw_probability (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) :
    IsProbabilityMeasure (periodHrFourierLaw L r b hb d s hs N) := by
  let g28FinalFourierProbability := geomFourierLaw_probability b hb d s hs N
  unfold periodHrFourierLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_embedEToPeriodHr L r b hb d s).aemeasurable).2 inferInstance

theorem periodHrTargetLaw_probability (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs' : s < 3 / 4) :
    IsProbabilityMeasure (periodHrTargetLaw L r b hb d s) := by
  let g28FinalTargetProbability := geomCandidateLaw_probability b hb d s hs'
  unfold periodHrTargetLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_embedEToPeriodHr L r b hb d s).aemeasurable).2 inferInstance

/-- The law is still the pushforward of the original finite-plane measure. -/
theorem periodHrFourierLaw_eq_plane (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) :
    periodHrFourierLaw L r b hb d s hs N =
      (nuN b d.val N).map (periodHrFiniteLift L r b hb d s hs N) := by
  unfold periodHrFourierLaw geomFourierLaw
  rw [Measure.map_map (measurable_embedEToPeriodHr L r b hb d s)
    (continuous_geomFourierPhysicalLift b hb d s hs N).measurable]
  rfl

theorem periodHrFourierLaw_map_SLr (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) :
    (periodHrFourierLaw L r b hb d s hs N).map (SLr L r) =
      (geomFourierLaw b hb d s hs N).map (embedEToHr b hb d s r) := by
  unfold periodHrFourierLaw
  rw [Measure.map_map (SLr L r).continuous.measurable
    (measurable_embedEToPeriodHr L r b hb d s)]
  congr 1
  exact funext (SLr_embedEToPeriodHr L r b hb d s)

theorem periodHrTargetLaw_map_SLr (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    (periodHrTargetLaw L r b hb d s).map (SLr L r) =
      (geomCandidateLaw b hb d s).map (embedEToHr b hb d s r) := by
  unfold periodHrTargetLaw
  rw [Measure.map_map (SLr L r).continuous.measurable
    (measurable_embedEToPeriodHr L r b hb d s)]
  congr 1
  exact funext (SLr_embedEToPeriodHr L r b hb d s)

/-- G28's weak convergence, using G20 without any added convergence hypothesis. -/
theorem geom_G28_weak (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (hs' : s < 3 / 4) (F : PhysicalHr L r →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ u, F u ∂periodHrFourierLaw L r b hb d s hs N) atTop
      (𝓝 (∫ u, F u ∂periodHrTargetLaw L r b hb d s)) := by
  simp_rw [periodHrFourierLaw_eq_transport, periodHrTargetLaw_eq_transport,
    integral_map (SLr L r).symm.continuous.measurable.aemeasurable
      F.continuous.aestronglyMeasurable]
  simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using
    (geom_G20 b hb d s hs hs').2 r hr
      (F.compContinuous ⟨(SLr L r).symm, (SLr L r).symm.continuous⟩)

/-- Synthesis and the same L² rescaling recover the original Fourier-plane law. -/
theorem periodHrFourierLaw_map_L2 (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) :
    ((periodHrFourierLaw L r b hb d s hs N).map (physicalHrSynthesis L r hr)).map
      (periodPhysicalRescalingCLM L) = (nuN b d.val N).map (planeL2 N) := by
  rw [periodHrFourierLaw_eq_plane,
    Measure.map_map (measurable_physicalHrSynthesis L r hr)
      (measurable_periodHrFiniteLift L r b hb d s hs N),
    Measure.map_map (periodPhysicalRescalingCLM L).continuous.measurable
      ((measurable_physicalHrSynthesis L r hr).comp
        (measurable_periodHrFiniteLift L r b hb d s hs N))]
  congr 1
  exact funext (SLr_synthesis_periodHrFiniteLift L r hr b hb d s hs N)

/-- The target lift synthesizes to the same independently identified L² law. -/
theorem periodHrTargetLaw_map_L2 (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    ((periodHrTargetLaw L r b hb d s).map (physicalHrSynthesis L r hr)).map
      (periodPhysicalRescalingCLM L) =
        (geomCandidateLaw b hb d s).map (fun u : PhysicalGeomE b d s => u.val) := by
  unfold periodHrTargetLaw
  rw [Measure.map_map (measurable_physicalHrSynthesis L r hr)
      (measurable_embedEToPeriodHr L r b hb d s),
    Measure.map_map (periodPhysicalRescalingCLM L).continuous.measurable
      ((measurable_physicalHrSynthesis L r hr).comp
        (measurable_embedEToPeriodHr L r b hb d s))]
  congr 1
  exact funext (SLr_synthesis_embedEToPeriodHr L r hr b hb d s)

end LiebLiniger.FixedPeriod.Conditional.Nls004
