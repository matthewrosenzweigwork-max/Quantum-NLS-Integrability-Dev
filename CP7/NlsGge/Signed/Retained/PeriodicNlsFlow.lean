import NlsGge.Signed.Retained.PeriodicNlsFlowPeriod

/-! The exact IN-PERIODIC-NLS-FLOW interface at every positive physical period.
Proof assembly uses the actual NLS38 flow and the SAME physicalBirkhoff.
Dependency/source certification is a separate gate. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.NLS38 NlsGge.Signed.Periodic.NlsFlow
open NlsGge.ThirdConsultation (finiteGap)
noncomputable section
namespace NlsGge.Signed.Periodic

/-- thm:IN-PERIODIC-NLS-FLOW, including actual PDE, group, all integer Sobolev
levels, same-chart finite-gap rotations, ordinary real volume, and every fixed charge.
The NLS38 compatibility clause pins the solution map to the actual unprojected flow. -/
theorem actual_nls_flow_interface :
    ∀ (L : ℝ) (hL : 0 < L),
    ∃ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) ∧
      (∀ (s t : ℝ) u, S (s + t) u = S s (S t u)) ∧
      (∀ u t, unitL2 L (S t u) = nlsFlowL2 (t / L ^ 2) (unitL2 L u)) ∧
      (∀ u : SmoothPeriodic L,
        Continuous (fun p : ℝ × ℝ => (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => iteratedDeriv 2 (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ =>
          -Complex.I * (-iteratedDeriv 2 (S p.1 u).val.toFun p.2 +
            2 * ((‖(S p.1 u).val.toFun p.2‖ ^ 2 : ℝ) : ℂ) * (S p.1 u).val.toFun p.2))) ∧
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) ∧
      (∀ (m : ℕ), 1 ≤ m →
        ∃ F : ℝ → PeriodicSobolev L m → PeriodicSobolev L m,
          (∀ t, Continuous (F t)) ∧
          (∀ t u, F t (physicalSobolevEmbedding L hL m u) =
            physicalSobolevEmbedding L hL m (S t u))) ∧
      (∃ Ω : ℤ → (ℤ → ℝ) → ℝ,
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (n : ℤ),
            phiL L (S t u) n = Complex.exp (-Complex.I *
              ((t * Ω n (fun k => ‖phiL L u k‖ ^ 2) : ℝ) : ℂ)) * phiL L u n) ∧
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (n : ℤ), ‖phiL L (S t u) n‖ ^ 2 = ‖phiL L u n‖ ^ 2) ∧
        (∀ (Λ : Finset ℤ) (t : ℝ),
          MeasurePreserving (finiteRotation Ω Λ t)
            (volume : Measure (Λ → ℂ)) volume) ∧
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (j : ℕ),
            NlsGge.Hierarchy.Positive.periodCharge j L (S t u).val.toFun =
              NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun)) := by
  intro L hL
  refine ⟨physicalFlow L hL, physicalFlow_zero L hL, physicalFlow_add L hL, ?_, ?_, ?_,
    physical_sobolev_clause L hL, physicalOmega L, physical_phase_rotation L hL,
    physical_action_conservation L hL, physical_rotation_volume L, physical_all_charge_conservation L hL⟩
  · intro u t
    exact unitL2_physicalFlow L hL t u
  · intro u
    exact (physicalFlow_classical L hL u).1
  · intro u t x
    exact (physicalFlow_classical L hL u).2 t x

end NlsGge.Signed.Periodic
