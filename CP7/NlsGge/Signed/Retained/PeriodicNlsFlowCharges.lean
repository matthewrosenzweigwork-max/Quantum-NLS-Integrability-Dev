import NlsGge.Signed.Retained.PeriodicNlsFlowUnit
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormBridge
import NlsGge.Atomic.PDE.PDE061
import NlsGge.Atomic.PDE.PDE072
import NlsGge.Birkhoff.S04FiniteGapInvariance38

/-! Unit-period all-charge conservation in the same concrete chart, and assembly
of the unit-period specialization of the independently approved flow statement.
This uses the separately accounted hard-chain action-to-charge bridge.
Physical-period transport and source acceptance of the Birkhoff closure remain separate. -/

set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.NLS38 NlsGge.Birkhoff
noncomputable section
namespace NlsGge.Signed.Periodic.NlsFlow

/-- Exactly normalized coordinates in the approved physical-period statement. -/
def phiL (L : ℝ) (u : SmoothPeriodic L) : ℤ → ℂ :=
  fun n => (Real.sqrt L : ℂ)⁻¹ * NlsGge.GKDefinitionDesign.physicalBirkhoff (unitL2 L u) n

/-- Literal finite-plane rotation, with inactive coordinates extended by zero. -/
def finiteRotation (Ω : ℤ → (ℤ → ℝ) → ℝ) (Λ : Finset ℤ) (t : ℝ)
    (z : Λ → ℂ) : Λ → ℂ :=
  fun i => Complex.exp (-Complex.I *
    ((t * Ω i (fun n => ‖extZero38 Λ z n‖ ^ 2) : ℝ) : ℂ)) * z i

theorem phiL_one (u : SmoothPeriodic 1) (n : ℤ) :
    phiL 1 u n = NlsGge.GKDefinitionDesign.physicalBirkhoff (unitClass u) n := by
  simp only [phiL, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, unitL2_one]

/-- Finite-gap phase rotations in the SAME concrete physicalBirkhoff chart. -/
theorem unit_phase_rotation (u : SmoothPeriodic 1)
    (hu : NlsGge.ThirdConsultation.finiteGap (unitL2 1 u)) (t : ℝ) (n : ℤ) :
    phiL 1 (smoothFlow t u) n = Complex.exp (-Complex.I *
      ((t * NlsGge.ThirdConsultation.PDE.actualOmega n (fun k => ‖phiL 1 u k‖ ^ 2) : ℝ) : ℂ)) *
        phiL 1 u n := by
  have hf : NlsGge.ThirdConsultation.Common.FiniteSupportSequence
      (NlsGge.ThirdConsultation.Common.actualPhi (unitClass u)) :=
    (NlsGge.GKDefinitionDesign.G6029 (unitClass u)).1.mpr (by rwa [unitL2_one] at hu)
  simp only [phiL_one, unitClass_smoothFlow]
  exact NlsGge.ThirdConsultation.PDE.actual_finitegap_rotation (unitClass u) hf t n

/-- Unit-period conservation of every Birkhoff action, including zero modes. -/
theorem unit_action_conservation (u : SmoothPeriodic 1)
    (hu : NlsGge.ThirdConsultation.finiteGap (unitL2 1 u)) (t : ℝ) (n : ℤ) :
    ‖phiL 1 (smoothFlow t u) n‖ ^ 2 = ‖phiL 1 u n‖ ^ 2 := by
  rw [unit_phase_rotation u hu t n, norm_mul]
  have hphase : ‖Complex.exp (-Complex.I *
      ((t * NlsGge.ThirdConsultation.PDE.actualOmega n (fun k => ‖phiL 1 u k‖ ^ 2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  rw [hphase, one_mul]

/-- Ordinary real Lebesgue volume on every active complex plane is preserved. -/
theorem unit_rotation_volume (Λ : Finset ℤ) (t : ℝ) :
    MeasurePreserving (finiteRotation NlsGge.ThirdConsultation.PDE.actualOmega Λ t)
      (volume : Measure (Λ → ℂ)) volume := by
  have he : finiteRotation NlsGge.ThirdConsultation.PDE.actualOmega Λ t =
      twist (kappaΛ38 NlsGge.ThirdConsultation.PDE.actualOmega Λ t) := by
    funext z i
    unfold finiteRotation twist kappaΛ38
    congr 2
    push_cast
    ring
  rw [he]
  exact measurePreserving_twist _
    (measurable_kappaΛ38 _ NlsGge.ThirdConsultation.PDE.measurable_actualOmega Λ t)
    (kappaΛ38_rotate _ Λ t)

/-- Every fixed charge is conserved, with no charge cutoff and with j=0 included. -/
theorem unit_all_charge_conservation (u : SmoothPeriodic 1)
    (hu : NlsGge.ThirdConsultation.finiteGap (unitL2 1 u)) (t : ℝ) (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j 1 (smoothFlow t u).val.toFun =
      NlsGge.Hierarchy.Positive.periodCharge j 1 u.val.toFun := by
  apply NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.periodCharge_eq_of_birkhoff_norm_eq_smoothPeriodic
    (smoothFlow t u) u _ j
  intro n
  simpa only [phiL_one, unitClass] using unit_action_conservation u hu t n

/-- Complete unit-period specialization of the approved IN-PERIODIC-NLS-FLOW statement.
The SAME smooth group and SAME concrete Phi occur in all clauses. -/
theorem unit_periodic_nls_flow :
    ∃ S : ℝ → SmoothPeriodic 1 → SmoothPeriodic 1,
      (∀ u, S 0 u = u) ∧
      (∀ (s t : ℝ) u, S (s + t) u = S s (S t u)) ∧
      (∀ u t, unitL2 1 (S t u) = nlsFlowL2 (t / (1 : ℝ) ^ 2) (unitL2 1 u)) ∧
      (∀ u : SmoothPeriodic 1,
        Continuous (fun p : ℝ × ℝ => (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => iteratedDeriv 2 (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ =>
          -Complex.I * (-iteratedDeriv 2 (S p.1 u).val.toFun p.2 +
            2 * ((‖(S p.1 u).val.toFun p.2‖ ^ 2 : ℝ) : ℂ) * (S p.1 u).val.toFun p.2))) ∧
      (∀ (u : SmoothPeriodic 1) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) ∧
      (∀ (m : ℕ), 1 ≤ m →
        ∃ F : ℝ → PeriodicSobolev 1 m → PeriodicSobolev 1 m,
          (∀ t, Continuous (F t)) ∧
          (∀ t u, F t (physicalSobolevEmbedding 1 one_pos m u) =
            physicalSobolevEmbedding 1 one_pos m (S t u))) ∧
      (∃ Ω : ℤ → (ℤ → ℝ) → ℝ,
        (∀ (u : SmoothPeriodic 1), NlsGge.ThirdConsultation.finiteGap (unitL2 1 u) →
          ∀ (t : ℝ) (n : ℤ),
            phiL 1 (S t u) n = Complex.exp (-Complex.I *
              ((t * Ω n (fun k => ‖phiL 1 u k‖ ^ 2) : ℝ) : ℂ)) * phiL 1 u n) ∧
        (∀ (u : SmoothPeriodic 1), NlsGge.ThirdConsultation.finiteGap (unitL2 1 u) →
          ∀ (t : ℝ) (n : ℤ), ‖phiL 1 (S t u) n‖ ^ 2 = ‖phiL 1 u n‖ ^ 2) ∧
        (∀ (Λ : Finset ℤ) (t : ℝ),
          MeasurePreserving (finiteRotation Ω Λ t)
            (volume : Measure (Λ → ℂ)) volume) ∧
        (∀ (u : SmoothPeriodic 1), NlsGge.ThirdConsultation.finiteGap (unitL2 1 u) →
          ∀ (t : ℝ) (j : ℕ),
            NlsGge.Hierarchy.Positive.periodCharge j 1 (S t u).val.toFun =
              NlsGge.Hierarchy.Positive.periodCharge j 1 u.val.toFun)) := by
  refine ⟨smoothFlow, smoothFlow_zero, smoothFlow_add, ?_, ?_, ?_, unit_sobolev_clause,
    NlsGge.ThirdConsultation.PDE.actualOmega, unit_phase_rotation, unit_action_conservation,
    unit_rotation_volume, unit_all_charge_conservation⟩
  · intro u t
    exact unitL2_smoothFlow t u
  · intro u
    exact (smoothFlow_classical u).1
  · intro u t x
    exact (smoothFlow_classical u).2 t x

end NlsGge.Signed.Periodic.NlsFlow
