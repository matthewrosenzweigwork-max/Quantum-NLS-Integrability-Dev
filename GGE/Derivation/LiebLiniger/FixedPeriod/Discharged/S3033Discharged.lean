import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.S3033ZeroMass
import LiebLiniger.FixedPeriod.Conditional.S3033Limits

/-! Dry-run specialization for LLFP-S3-033. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Set
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.S5003
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal ContDiff
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPS3033_conditional`; all other source binders are retained. -/
theorem LLFPS3033_discharged_1
    (L : ℝ)
    [Fact (0 < L)]
    {c : ℕ → ℝ}
    (hc : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L LiebLiniger.FixedPeriod.Conditional.Phi_actual u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (hE0 : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (hM : (∑' m, E m) = 0) :
    (∀ m, E m = 0) ∧
    (∀ (ε : ℝ) (m : ℤ), occupation ε E m = 0) ∧
    (∀ ε : ℝ, particleNumber E hE0 (Spectral.admissible_mass_energy_summable hc L (Fact.out : 0 < L) E hE0 hAdm).1 ε = 0) ∧
    (∀ ε : ℝ, occupationMass E hE0 (Spectral.admissible_mass_energy_summable hc L (Fact.out : 0 < L) E hE0 hAdm).1 ε = 0) ∧
    (∀ (ε : ℝ) (hε : 0 < ε),
      admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E = 0 ∧
      configurationSize (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E) = 0 ∧
      ∀ j : ℕ, ε * ∑ a : Fin (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).1,
        (LLFPB5_G_canonicalRoots L ε hε
          (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).2 a) ^ (2 * j) = 0) ∧
    u = 0 ∧ reflectedGapMeasure L u = 0 ∧
    (∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U → Function.Periodic U L →
      ((u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U) →
      ∀ j : ℕ, periodLocalCharge L U j = 0) := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPS3033_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (L := L)
    (c := c)
    (hc := hc)
    (u := u)
    (E := E)
    (hE := hE)
    (hE0 := hE0)
    (hAdm := hAdm)
    (hM := hM)

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPS3033_limits`; all other source binders are retained. -/
theorem LLFPS3033_discharged_2
    (L : ℝ)
    [Fact (0 < L)]
    {c : ℕ → ℝ}
    (hc : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L LiebLiniger.FixedPeriod.Conditional.Phi_actual u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (hE0 : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (hM : (∑' m, E m) = 0) :
    (∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U → Function.Periodic U L →
      ((u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U) →
      ∀ j : ℕ,
        Tendsto (quantumEvenCharge L hc E j) (𝓝[>] 0) (𝓝 (periodLocalCharge L U j)) ∧
        Tendsto (quantumEvenCharge L hc E j) (𝓝[>] 0)
          (𝓝 (∫ r : ℝ, r ^ (2 * j) ∂(reflectedGapMeasure L u)))) ∧
    ∀ m : ℤ,
      (∀ ε : ℝ, 0 < ε → labelledRootMeasureAt L hc E m ε = 0) ∧
      (reflectedGapMeasure L u).restrict (reflectedGap L u m) = 0 ∧
      ∀ F : ℝ →ᵇ ℝ,
        Tendsto (fun ε : ℝ => ∫ x : ℝ, F x ∂(labelledRootMeasureAt L hc E m ε)) (𝓝[>] 0)
          (𝓝 (∫ x : ℝ, F x ∂((reflectedGapMeasure L u).restrict (reflectedGap L u m)))) := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPS3033_limits
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (L := L)
    (c := c)
    (hc := hc)
    (u := u)
    (E := E)
    (hE := hE)
    (hE0 := hE0)
    (hAdm := hAdm)
    (hM := hM)

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPS3033_labelled_weak`; all other source binders are retained. -/
theorem LLFPS3033_discharged_3
    (L : ℝ)
    [Fact (0 < L)]
    {c : ℕ → ℝ}
    (hc : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L LiebLiniger.FixedPeriod.Conditional.Phi_actual u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (hE0 : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (hM : (∑' m, E m) = 0)
    (m : ℤ) :
    ∃ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) = (reflectedGapMeasure L u).restrict (reflectedGap L u m) ∧
      Tendsto (labelledRootFiniteMeasureAt L hc E m) (𝓝[>] 0) (𝓝 ν) := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPS3033_labelled_weak
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (L := L)
    (c := c)
    (hc := hc)
    (u := u)
    (E := E)
    (hE := hE)
    (hE0 := hE0)
    (hAdm := hAdm)
    (hM := hM)
    (m := m)

end LiebLiniger.FixedPeriod.Discharged
