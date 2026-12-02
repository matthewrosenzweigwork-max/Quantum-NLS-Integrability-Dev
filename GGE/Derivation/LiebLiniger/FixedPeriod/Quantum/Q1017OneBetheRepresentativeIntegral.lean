import LiebLiniger.FixedPeriod.Quantum.Q1017OneBethePhaseIntegral

/-! Transfer the explicit one-particle source wave into an actual physical
L² representative under source-interval integration. The proof uses the
one-coordinate measure-preserving equivalence and restriction, not pointwise
representatives on null sets. No Bethe eigenvalue is assumed. SOURCE ONLY. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The accepted one-particle physical representative, pulled back by the
actual singleton-coordinate measurable equivalence, is the source plane wave
almost everywhere for the same mass-L interval measure. -/
theorem q1017OneBethe_physicalRepresentative_interval_ae (k : ℝ) :
    (fun y : ℝ => physicalTransferWavefunction L 1 (q1017OneBetheVector L k)
      (fun _ : Fin 1 => y)) =ᵐ[transferIntervalMeasure L] q1017OneBetheIntervalWave L k := by
  have hmp := (measurePreserving_piUnique (fun _ : Fin 1 => transferIntervalMeasure L)).symm
  have h := hmp.quasiMeasurePreserving.ae_eq_comp (q1017OneBetheVector_coordinate_ae L k)
  filter_upwards [h] with y hy
  change physicalTransferWavefunction L 1 (q1017OneBetheVector L k)
    (fun _ : Fin 1 => y) = q1017OneBetheIntervalWave L k ((fun _ : Fin 1 => y) 0) at hy
  exact hy

/-- Exact input representative substitution and source phase evaluation for
every subinterval of the SAME centered physical interval. The endpoint
bounds are discharged in the source A/D applications from x∈[−L/2,L/2]. -/
theorem q1017OneBethe_physicalRepresentative_phase_integral
    (ζ : ℂ) (k x a b : ℝ) (hz : ζ.im ≠ 0)
    (ha : -L / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ L / 2) :
    (∫ y in a..b, Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) *
      physicalTransferWavefunction L 1 (q1017OneBetheVector L k) (fun _ : Fin 1 => y)) =
    ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ζ * (x : ℂ))) *
      ((Complex.exp (Complex.I * ((k : ℂ) - ζ) * (b : ℂ)) -
        Complex.exp (Complex.I * ((k : ℂ) - ζ) * (a : ℂ))) /
        (Complex.I * ((k : ℂ) - ζ))) := by
  have hrep := q1017OneBethe_physicalRepresentative_interval_ae L k
  change (fun y : ℝ => physicalTransferWavefunction L 1 (q1017OneBetheVector L k)
      (fun _ : Fin 1 => y)) =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (-L / 2) (L / 2))]
      q1017OneBetheIntervalWave L k at hrep
  calc
    _ = ∫ y in a..b, Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) *
        q1017OneBetheIntervalWave L k y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hrep] with y hy
      intro hyab
      rw [Set.uIoc_of_le hab] at hyab
      have hyI : y ∈ Set.Icc (-L / 2) (L / 2) :=
        ⟨le_trans ha (le_of_lt hyab.1), le_trans hyab.2 hb⟩
      rw [hy hyI]
    _ = _ := q1017OneBethe_phase_integral L ζ k x a b hz
end LiebLiniger.FixedPeriod.Quantum
end
