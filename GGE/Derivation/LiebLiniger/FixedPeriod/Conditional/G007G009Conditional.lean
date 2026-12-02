import LiebLiniger.FixedPeriod.Conditional.TraceBActionAngle
import LiebLiniger.FixedPeriod.Conditional.BirkhoffContract
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds

/-!
# G-007 / G-009 measurability parts on the TRACEB infrastructure (SUPPORT-ONLY, no node credit)

This module states, on the quotient trace-class space `LLFPB6_TraceClass`, the measurability
halves of the two original nodes.  It credits nothing: it is NOT the original statement of either
node.  What is missing is listed in `TraceB.NOTES.md`; in short

* G-007: the fixed-label reduced density matrix `γ^(k)` of the Bethe state (the object
  `scaledEigenstateRDM` of the atomic record does not exist in the repository) and its lift to the
  trace-class space.  Here that lift is the hypothesis-parameter `rdm : (ℤ →₀ ℕ) → LLFPB6_TraceClass K`;
  the conclusion is exactly the skeleton's third step (countable-valued map with measurable
  fibers is strongly measurable) composed with the accepted occupation map of S4-017.
* G-009: the inverse Birkhoff map at UNIT period (the contract `LLFPExtBirkhoffContract Φ` of the
  consolidated conditional tree, fields BK1 `analytic_symm` and BK2 `mass` only), the period-`L`
  rescaling (F0-006), the angular Haar integral `E ↦ T(E)` and the identity `‖T(E)‖₁ = M(E)^k`
  (the Bochner part L).  What is proved here is the joint integrand: `(E, θ) ↦ |u^{⊗k}⟩⟨u^{⊗k}|`
  is strongly measurable into the trace-class space, with pointwise norm `M(E)^k`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open LiebLiniger.FixedPeriod.Spectral NlsGge NlsGge.Pilot

section G007

/-- The countable configuration carrier has the discrete sigma algebra (the same convention as the
accepted S4-017 module). -/
local instance LLFPCond_aux_TB_configMeasurableSpace : MeasurableSpace (ℤ →₀ ℕ) := ⊤

local instance LLFPCond_aux_TB_configSingleton : MeasurableSingletonClass (ℤ →₀ ℕ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {c : ℕ → ℝ}

/-- G-007, measurability half.  For ANY assignment `rdm` of a trace-class element to every finite
occupation configuration, the scaled map `E ↦ ε^k • rdm (n^ε(E))` over the accepted occupation map
(vacuum off the admissible set) is strongly measurable, and off the admissible set it takes the
value `ε^k • rdm 0` (the measurable zero extension). -/
theorem LLFPG007_rdm_stronglyMeasurable (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) (ε : ℝ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (rdm : (ℤ →₀ ℕ) → LLFPB6_TraceClass K) (k : ℕ) :
    MeasureTheory.StronglyMeasurable (fun E : ℤ → ℝ =>
      (ε ^ k) • rdm (admissibleOccupationConfiguration b L hL ε E)) ∧
    ∀ E : ℤ → ℝ, E ∉ admissibleActionSet c L →
      (ε ^ k) • rdm (admissibleOccupationConfiguration b L hL ε E) = (ε ^ k) • rdm 0 := by
  refine ⟨?_, fun E hE => by rw [admissibleOccupationConfiguration_eq_zero b L hL ε E hE]⟩
  exact LLFPB6_stronglyMeasurable_countable_factor
    (admissibleOccupationConfiguration b L hL ε)
    (admissibleOccupationConfiguration_measurable b L hL ε)
    (fun n => (ε ^ k) • rdm n)

end G007

section G009

variable {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

local instance LLFPCond_aux_TB_spatialProb : IsProbabilityMeasure spatialMeasure := by
  unfold spatialMeasure
  infer_instance

/-- BK1 gives continuity of the inverse Birkhoff map on `ℓ²` (real analytic implies continuous). -/
theorem LLFPG009_symm_continuous (h : LLFPBirkhoffCanonicalMap Φ) : Continuous Φ.symm :=
  continuousOn_univ.mp h.analytic_symm.continuousOn

/-- The inverse Birkhoff map preserves the norm (BK2 read at `Φ.symm z`). -/
theorem LLFPG009_symm_norm (h : LLFPBirkhoffCanonicalMap Φ) (z : LLFPBirkhoffCoordinates) :
    ‖Φ.symm z‖ = ‖z‖ := by
  have := h.mass (Φ.symm z)
  rw [Φ.apply_symm_apply] at this
  exact this.symm

/-- G-009, joint integrand (unit period, `σ = n ↦ -n` the source's reflection).  The map
`(E, θ) ↦ |u^{⊗k}⟩⟨u^{⊗k}|`, with `u = Φ⁻¹ ((√E_{-n} e^{iθ_n})_n)`, is strongly measurable into the
trace-class space on every measurable parameter space carrying finite-mass actions. -/
theorem LLFPG009_integrand_stronglyMeasurable (h : LLFPBirkhoffCanonicalMap Φ)
    {α : Type*} [MeasurableSpace α]
    (E : α → ℤ → ℝ) (θ : α → ℤ → Circle) (hEm : Measurable E) (hθm : Measurable θ)
    (hE : ∀ a, E a ∈ LLFPB6_FiniteMass) (k : ℕ) (hk : 1 ≤ k) :
    StronglyMeasurable (fun a =>
      LLFPB6_physicalTC spatialMeasure k
        (Φ.symm (LLFPB6_actionAngleCoord (Equiv.neg ℤ) (E a) (θ a) (hE a)))) ∧
    ∀ a, ‖LLFPB6_physicalTC spatialMeasure k
        (Φ.symm (LLFPB6_actionAngleCoord (Equiv.neg ℤ) (E a) (θ a) (hE a)))‖ =
      (∑' m, E a m) ^ k :=
  ⟨LLFPB6_actionAngle_physicalTC_stronglyMeasurable spatialMeasure (Equiv.neg ℤ) E θ hEm hθm hE
      Φ.symm (LLFPG009_symm_continuous h) k hk,
    fun a => LLFPB6_actionAngle_physicalTC_norm spatialMeasure (Equiv.neg ℤ) (E a) (θ a) (hE a)
      Φ.symm (LLFPG009_symm_norm h) k⟩

end G009

end LiebLiniger.FixedPeriod.Conditional
