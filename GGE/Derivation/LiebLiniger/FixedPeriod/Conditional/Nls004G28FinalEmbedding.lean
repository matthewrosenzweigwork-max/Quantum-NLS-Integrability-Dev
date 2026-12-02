import LiebLiniger.FixedPeriod.Conditional.Nls004G28FinalCore
import LiebLiniger.FixedPeriod.Conditional.Nls004G20PhysicalMaps
import LiebLiniger.FixedPeriod.Conditional.Nls004G19Laws

/-! G28 final assembly, part 2: coefficient-preserving period-L embeddings and
finite-plane lifts obtained by the inverse of the same SLr. The coefficient
factor is 1/√L and synthesis uses the literal physical L² inverse. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot MeasureTheory LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
variable {lo up : ℝ}
local instance g28FinalEmbeddingUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance g28FinalEmbeddingTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance g28FinalEmbeddingMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g28FinalEmbeddingBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩
local instance g28FinalEmbeddingHrMeasurableSpace (L r : ℝ) :
    MeasurableSpace (PhysicalHr L r) := borel _
local instance g28FinalEmbeddingHrBorelSpace (L r : ℝ) :
    BorelSpace (PhysicalHr L r) := ⟨rfl⟩
local instance g28FinalEmbeddingL2MeasurableSpace (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance g28FinalEmbeddingL2BorelSpace (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩

/-- The period-L lift of G20's actual physical embedding. -/
def embedEToPeriodHr (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (u : PhysicalGeomE b d s) : PhysicalHr L r :=
  (SLr L r).symm (embedEToHr b hb d s r u)

theorem continuous_embedEToPeriodHr (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    Continuous (embedEToPeriodHr L r b hb d s) :=
  (SLr L r).symm.continuous.comp (continuous_embedEToHr b hb d s r)

theorem measurable_embedEToPeriodHr (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    Measurable (embedEToPeriodHr L r b hb d s) :=
  (continuous_embedEToPeriodHr L r b hb d s).measurable

theorem embedEToPeriodHr_coefficient (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (u : PhysicalGeomE b d s) (n : ℤ) :
    (embedEToPeriodHr L r b hb d s u : ℤ → ℂ) n =
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * physicalFourier u.val n := by
  rw [embedEToPeriodHr, SLr_symm_apply, embedEToHr_coefficient]

theorem SLr_embedEToPeriodHr (L r : ℝ) [Fact (0 < L)]
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (u : PhysicalGeomE b d s) :
    SLr L r (embedEToPeriodHr L r b hb d s u) = embedEToHr b hb d s r u :=
  (SLr L r).apply_symm_apply _

theorem embedEToPeriodHr_one (r : ℝ) (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (u : PhysicalGeomE b d s) :
    embedEToPeriodHr 1 r b hb d s u = embedEToHr b hb d s r u := by
  apply (SLr 1 r).injective
  rw [SLr_embedEToPeriodHr, SLr_one]

/-- Every real nonnegative physical Sobolev inclusion into L² is continuous. -/
theorem continuous_physicalHrSynthesis (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r) :
    Continuous (physicalHrSynthesis L r hr) := by
  have heq : physicalHrSynthesis L r hr =
      fun x => (periodPhysicalNormalizedUnitary L).symm
        ((Real.sqrt L : ℂ)⁻¹ • geomHrPhysicalSynthesis r hr (SLr L r x)) := by
    funext x
    simpa only [geomHrPhysicalSynthesis, (SLr L r).symm_apply_apply] using
      SLr_symm_synthesis L r hr (SLr L r x)
  rw [heq]
  exact (periodPhysicalNormalizedUnitary L).symm.continuous.comp
    (((continuous_geomHrPhysicalSynthesis r hr).comp (SLr L r).continuous).const_smul (Real.sqrt L : ℂ)⁻¹)

theorem measurable_physicalHrSynthesis (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r) :
    Measurable (physicalHrSynthesis L r hr) :=
  (continuous_physicalHrSynthesis L r hr).measurable

/-- The embedding realizes the original field after the same L² dilation. -/
theorem SLr_synthesis_embedEToPeriodHr (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (u : PhysicalGeomE b d s) :
    periodPhysicalRescalingCLM L
      (physicalHrSynthesis L r hr (embedEToPeriodHr L r b hb d s u)) = u.val := by
  rw [SLr_synthesis, SLr_embedEToPeriodHr]
  exact physicalHrSynthesis_embedEToHr b hb d s r hr u

/-- The original normalized Fourier plane lifted to physical period-L H^r. -/
def periodHrFiniteLift (L r : ℝ) [Fact (0 < L)] (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s)
    (N : ℕ) (z : FourierPlane N) : PhysicalHr L r :=
  embedEToPeriodHr L r b hb d s (geomFourierPhysicalLift b hb d s hs N z)

theorem continuous_periodHrFiniteLift (L r : ℝ) [Fact (0 < L)] (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    Continuous (periodHrFiniteLift L r b hb d s hs N) :=
  (continuous_embedEToPeriodHr L r b hb d s).comp
    (continuous_geomFourierPhysicalLift b hb d s hs N)

theorem measurable_periodHrFiniteLift (L r : ℝ) [Fact (0 < L)] (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s) (N : ℕ) :
    Measurable (periodHrFiniteLift L r b hb d s hs N) :=
  (continuous_periodHrFiniteLift L r b hb d s hs N).measurable

theorem periodHrFiniteLift_coefficient (L r : ℝ) [Fact (0 < L)] (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s)
    (N : ℕ) (z : FourierPlane N) (n : ℤ) :
    (periodHrFiniteLift L r b hb d s hs N z : ℤ → ℂ) n =
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * physicalFourier (NlsGge.Pilot.planeL2 N z) n := by
  rw [periodHrFiniteLift, embedEToPeriodHr_coefficient, geomFourierPhysicalLift_val]

theorem SLr_synthesis_periodHrFiniteLift (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : 1 / 2 < s) (N : ℕ) (z : FourierPlane N) :
    periodPhysicalRescalingCLM L
      (physicalHrSynthesis L r hr (periodHrFiniteLift L r b hb d s hs N z)) =
        NlsGge.Pilot.planeL2 N z := by
  rw [periodHrFiniteLift, SLr_synthesis_embedEToPeriodHr, geomFourierPhysicalLift_val]

end LiebLiniger.FixedPeriod.Conditional.Nls004
