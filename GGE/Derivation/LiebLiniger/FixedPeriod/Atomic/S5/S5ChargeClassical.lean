import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargePointwise
import NlsGge.GK38.EigenvalueCompactnessHeight
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingCLM

/-! Support-only S5-014: measurable physical charge vectors.
The measurability argument uses the existing joint gap-height continuity;
it parallels the source proof in S5TiltPhysical without importing that module,
which is outside this task's authorized compile closure.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Charge
open Conditional Conditional.Nls004 Quantum Quantum.PeriodSpectralRescaling
open Spectral S5Density NlsGge.Pilot

local instance physicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance physicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩

variable (L : ℝ) [Fact (0 < L)]

/-- Joint height continuity gives measurability before any real conversion. -/
theorem measurable_chargeENN (j : ℕ) : Measurable (QENN L j) := by
  have hh : Continuous (fun p : LLFPPeriodPhysicalL2 L × ℝ =>
      rescaledPeriodHeight L p.1 p.2) := by
    simp_rw [rescaledPeriodHeight_eq_unit, ← periodPhysicalRescalingCLM_apply]
    exact (NlsGge.GK38.gapHeight_joint_continuous_L2_38.comp
      (((periodPhysicalRescalingCLM L).continuous.comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd))).div_const L
  have hd : Measurable (fun p : LLFPPeriodPhysicalL2 L × ℝ =>
      ENNReal.ofReal ((2 * L / Real.pi) *
        ((2 * p.2) ^ (2 * j) * rescaledPeriodHeight L p.1 p.2))) :=
    (continuous_const.mul
      (((continuous_const.mul continuous_snd).pow (2 * j)).mul hh)).measurable.ennreal_ofReal
  exact hd.lintegral_prod_right'

/-- The physical spectral-charge vector; finiteness on admissible tori is
proved separately in admissible_charge_limit before its use in a limit. -/
def classicalChargeVector (F : Finset ℕ) (u : LLFPPeriodPhysicalL2 L) : F → ℝ :=
  fun j => (QENN L j.val u).toReal

theorem classicalChargeVector_measurable (F : Finset ℕ) :
    Measurable (classicalChargeVector L F) :=
  measurable_pi_iff.mpr fun j => (measurable_chargeENN L j.val).ennreal_toReal

/-- A fixed phase section of the same physical inverse, without a new target law. -/
def actionChargeVector (F : Finset ℕ) (E : ℤ → ℝ) : F → ℝ :=
  classicalChargeVector L F (g30InverseActionAngle L (E, fun _ => 1))

theorem actionChargeVector_measurable (F : Finset ℕ) :
    Measurable (actionChargeVector L F) :=
  (classicalChargeVector_measurable L F).comp ((g30_inverse_measurable L).comp
    (measurable_id.prodMk measurable_const))

/-- Uniqueness of the common quantum limit identifies every phase on an
admissible torus with the same charge vector. -/
theorem classicalChargeVector_phase_eq {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (F : Finset ℕ) (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L)
    (θ : ℤ → Circle) :
    classicalChargeVector L F (g30InverseActionAngle L (E, θ)) =
      actionChargeVector L F E := by
  funext j
  exact tendsto_nhds_unique
    (admissible_charge_limit L hc E hE θ j.val).2
    (admissible_charge_limit L hc E hE (fun _ => 1) j.val).2

end LiebLiniger.FixedPeriod.S5Charge
