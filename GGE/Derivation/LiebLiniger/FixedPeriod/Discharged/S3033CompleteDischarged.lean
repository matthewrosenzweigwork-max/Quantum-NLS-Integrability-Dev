import LiebLiniger.FixedPeriod.Discharged.S3033Discharged

/-!
# LLFP-S3-033: complete vacuum export (support-only)

Retains the three existing discharged conclusions and adds the unscaled exact
quantum eigenvalue from manuscript line 92, on the same canonical Bethe roots.
Source SHA-256: 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
The empty-index proof includes j = 0 and uses no normalized quantile.
Author compilation is not independent statement review or node acceptance.
-/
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

/-- All three existing vacuum conclusions and the unscaled exact quantum even charge. -/
theorem LLFPS3033_complete_discharged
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
    ((∀ m, E m = 0) ∧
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
      ∀ j : ℕ, periodLocalCharge L U j = 0)) ∧
    ((∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U → Function.Periodic U L →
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
          (𝓝 (∫ x : ℝ, F x ∂((reflectedGapMeasure L u).restrict (reflectedGap L u m))))) ∧
    (∀ m : ℤ,
    ∃ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) = (reflectedGapMeasure L u).restrict (reflectedGap L u m) ∧
      Tendsto (labelledRootFiniteMeasureAt L hc E m) (𝓝[>] 0) (𝓝 ν)) ∧
    ((∀ (ε : ℝ) (hε : 0 < ε) (j : ℕ),
      ∑ a : Fin (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).1,
        (LLFPB5_G_canonicalRoots L ε hε
          (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).2 a) ^ (2 * j) = 0)) := by
  have h1 := LLFPS3033_discharged_1 L hc u E hE hE0 hAdm hM
  refine ⟨h1, LLFPS3033_discharged_2 L hc u E hE hE0 hAdm hM,
    (fun m => LLFPS3033_discharged_3 L hc u E hE hE0 hAdm hM m), ?_⟩
  intro ε hε j
  have hsize : configurationSize
      (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E) = 0 :=
    (h1.2.2.2.2.1 ε hε).2.1
  have : IsEmpty
      (Fin (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).1) :=
    ⟨fun a => absurd a.2 (by
      show ¬ a.1 < configurationSize
        (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)
      rw [hsize]
      exact Nat.not_lt_zero _)⟩
  exact Finset.sum_of_isEmpty _

end LiebLiniger.FixedPeriod.Discharged
