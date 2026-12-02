import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargeTests
import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargeMixture
import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargeSpectral

/-! Support-only S5-014: finite joint spectral-charge convergence in the
exact gge state, with the original physical charge vector under g30TargetLaw.
Conditional/support parent status and independent review remain separate gates.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology
namespace LiebLiniger.FixedPeriod.S5Charge
open Conditional Conditional.Nls004 NlsGge.Pilot Quantum S5003

attribute [local instance] physicalMeasurable physicalBorel

/-- Every finite family and every bounded continuous test, for the
occupation-induced quantum charge law and the retained classical Gibbs law.
The positive-epsilon filter and the original coefficient class are retained. -/
theorem exact_charge_vector_distribution_tendsto
    (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (F : Finset ℕ) (f : (F → ℝ) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
        ∫ x, f x ∂quantumChargeLaw L ε hε c F else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u, f (classicalChargeVector L F u) ∂g30TargetLaw L c)) := by
  rw [integral_classical_charge L hc F f]
  exact quantumChargeLaw_test_tendsto L hc F f

/-- Identification with the original named physical charge, not a new target. -/
theorem classicalChargeVector_eq_physical (L : ℝ) [Fact (0 < L)]
    (F : Finset ℕ) (u : LLFPPeriodPhysicalL2 L) :
    classicalChargeVector L F u = fun j : F => LLFPB4_physicalCharge L j.val u := by
  funext j
  exact (g30_physicalCharge_eq L j.val u).symm

/-- The exact gge expectation of the joint functional calculus of the
original scaled commuting charge operators converges to the original
physical charge-vector expectation, for every finite family and bounded
continuous real test, including charge order zero. -/
theorem exact_charge_joint_spectral_tendsto
    (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (F : Finset ℕ) (f : (F → ℝ) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
      TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
        (gge L ε hε c hc * jointChargeFunctionalCalculus L ε hε F f) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ u, f (fun j : F => LLFPB4_physicalCharge L j.val u)
        ∂g30TargetLaw L c : ℝ) : ℂ)) := by
  have h := exact_charge_vector_distribution_tendsto L hc F f
  simp_rw [classicalChargeVector_eq_physical] at h
  have ht := (Complex.continuous_ofReal.tendsto _).comp h
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [Function.comp_apply, dite_eq_left hε]
  exact (exactState_joint_test L ε hε F hc f).2.1.symm

/-- The same exact-state expectation in an arbitrary Hilbert basis, using
the basis-independent positive trace pairing from G-001. -/
theorem exact_charge_joint_spectral_pair_tendsto
    (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (F : Finset ℕ) (f : (F → ℝ) →ᵇ ℝ)
    (ι : Type) (d : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
      positiveOperatorTracePair d (gge L ε hε c hc)
        (jointChargeFunctionalCalculus L ε hε F f) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ u, f (fun j : F => LLFPB4_physicalCharge L j.val u)
        ∂g30TargetLaw L c : ℝ) : ℂ)) := by
  have h := exact_charge_vector_distribution_tendsto L hc F f
  simp_rw [classicalChargeVector_eq_physical] at h
  have ht := (Complex.continuous_ofReal.tendsto _).comp h
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [Function.comp_apply, dite_eq_left hε]
  exact (exactState_joint_test L ε hε F hc f).2.2 ι d |>.symm

end LiebLiniger.FixedPeriod.S5Charge
