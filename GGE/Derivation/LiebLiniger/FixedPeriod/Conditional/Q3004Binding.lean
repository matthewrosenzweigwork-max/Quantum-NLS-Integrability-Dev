/-
LLFP-Q3-004 support (contract-free): the SAME-FAMILY binding between the action data `D : Actions` and the explicit
Bethe vector, and the quantum side of the node (exact variance zero + Q3-002 uniform error).

* `LLFPQ3004_labels D ε`: the source Bethe quantum numbers `I_a = m_a + a + 1 - (N+1)/2` of the sorted occupied modes
  `m_a` of `D` (`betheQuantumOfIntegerLabels`); they are admissible labels (`LLFPBetheLabels`) and
  `D.roots ε` are exactly the ordered real Bethe roots of these labels (`LLFPBetheRoots`): the residual in
  `Actions.roots` is taken with the sorted free frequencies `2 π m_a / L` which equal
  `betheOccupationFrequency L I` (`betheOccupationFrequency_quantumOfIntegerLabels`).
* Consequently a Bethe vector for the roots `D.roots ε` is a unit eigenvector of `τ̂_ε(ζ)|_N` with eigenvalue
  `quantumTransferEigenvalue D ε ζ` (accepted Q1-017, `llfp_q1_017`), i.e. the exact variance is `0`.
* With the accepted Q3-002 (`llfp_q3_002_bethe`) the truncated variance is bounded by `η_R (4C + η_R)`.
No Birkhoff / contract field is used here.
-/
import LiebLiniger.FixedPeriod.Conditional.Q1022Conditional
import LiebLiniger.FixedPeriod.Conditional.Q3003Transfer
import LiebLiniger.FixedPeriod.Atomic.Q3.LLFP_Q3_002

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Filter
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

/-- The source Bethe quantum numbers of the occupation configuration of `D` at `ε`
(`I_a = m_a + a + 1 - (N+1)/2` for the sorted occupied modes `m_a`). -/
def LLFPQ3004_labels (D : Actions) (ε : ℝ) : Fin (D.count ε) → ℝ :=
  betheQuantumOfIntegerLabels (configurationMode (D.configuration ε))

theorem LLFPQ3004_labels_ok (D : Actions) (ε : ℝ) : LLFPBetheLabels (LLFPQ3004_labels D ε) :=
  (bethe_quantum_labels_iff_integer_occupations _).mpr
    ⟨configurationMode (D.configuration ε), configurationMode_monotone _, fun _ => rfl⟩

theorem LLFPQ3004_frequency (D : Actions) (ε : ℝ) :
    betheOccupationFrequency D.L (LLFPQ3004_labels D ε) = D.labels ε := by
  funext a
  exact betheOccupationFrequency_quantumOfIntegerLabels D.L (N := D.count ε)
    (configurationMode (D.configuration ε)) a

/-- `D.roots ε` are the ordered real Bethe roots of the admissible labels `LLFPQ3004_labels D ε`. -/
theorem LLFPQ3004_roots_ok (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    LLFPBetheRoots D.L ε (LLFPQ3004_labels D ε) (D.roots ε hε) := by
  obtain ⟨hs, hr⟩ := D.roots_spec ε hε
  refine ⟨hs, fun a => ?_⟩
  rw [LLFPQ3004_frequency]
  exact hr a

/-- A Bethe vector for the roots of `D` is a unit eigenvector of `τ̂_ε(ζ)|_N` with eigenvalue
`quantumTransferEigenvalue D ε ζ` (accepted Q1-017). -/
theorem LLFPQ3004_bethe_eigen (D : Actions) [Fact (0 < D.L)] {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) (hζ : ζ.im ≠ 0)
    (ψ : SymmetricSector (volume : Measure (AddCircle D.L)) (D.count ε))
    (hψ : LLFPIsBetheVector D.L ε (D.roots ε hε) ψ) :
    ‖ψ‖ = 1 ∧ quantumTransferSector D.L ε ζ (D.count ε) ψ = quantumTransferEigenvalue D ε ζ • ψ := by
  obtain ⟨-, hn, he⟩ := llfp_q1_017 D.L ε hε (LLFPQ3004_labels D ε) (D.roots ε hε)
    (LLFPQ3004_labels_ok D ε) (LLFPQ3004_roots_ok D hε) ψ hψ ζ hζ
  exact ⟨hn, by rw [quantumTransferEigenvalue_of_pos D hε]; exact he⟩

/-- The exact variance `⟪ψ, (τ̂ - t)^*(τ̂ - t) ψ⟫` of a Bethe vector vanishes. -/
theorem LLFPQ3004_variance_exact_zero (D : Actions) [Fact (0 < D.L)] {ε : ℝ} (hε : 0 < ε) (ζ : ℂ)
    (hζ : ζ.im ≠ 0) (ψ : SymmetricSector (volume : Measure (AddCircle D.L)) (D.count ε))
    (hψ : LLFPIsBetheVector D.L ε (D.roots ε hε) ψ) :
    LLFPQ3003.VarianceExpectation ψ (quantumTransferSector D.L ε ζ (D.count ε))
      (quantumTransferEigenvalue D ε ζ) = 0 := by
  rw [LLFPQ3003.varianceExpectation_eq, (LLFPQ3004_bethe_eigen D hε ζ hζ ψ hψ).2, sub_self, inner_zero_right]

theorem LLFPQ3004_mass_nonneg (D : Actions) : 0 ≤ D.mass :=
  tsum_nonneg D.nonnegative

/-- **Q3-002 on the Bethe vectors of `D`, with the exact variance `0`** (`C`, `η` fixed before `ε`, `ψ`, `R`):
`‖⟨ψ,(τ̂_{≤R}-t)^*(τ̂_{≤R}-t)ψ⟩‖ ≤ η_R (4C + η_R)`. -/
theorem LLFPQ3004_quantum_bound (D : Actions) [Fact (0 < D.L)] (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    ∃ (C : ℝ) (η : ℕ → ℝ), 0 ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (ψ : SymmetricSector (volume : Measure (AddCircle D.L)) (D.count ε)),
        LLFPIsBetheVector D.L ε (D.roots ε hε) ψ → ∀ R : ℕ,
        ‖LLFPQ3003.VarianceExpectation ψ (quantumTransferSectorTruncation D.L ε ζ (D.count ε) R)
            (quantumTransferEigenvalue D ε ζ)‖ ≤ η R * (4 * C + η R) := by
  obtain ⟨C, η, hC0, hη, hu⟩ := llfp_q3_002_bethe D.L ζ (LLFPQ3004_mass_nonneg D) hζ
  refine ⟨C, η, hC0, hη, fun ε hε ψ hψ R => ?_⟩
  have h := (hu ε hε (D.count ε) (count_mul_le_mass D hε) R (LLFPQ3004_labels D ε) (D.roots ε hε)
    (LLFPQ3004_labels_ok D ε) (LLFPQ3004_roots_ok D hε) ψ hψ).2.2.2
  have h0 := LLFPQ3004_variance_exact_zero D hε ζ hζ ψ hψ
  rw [quantumTransferEigenvalue_of_pos D hε]
  rw [quantumTransferEigenvalue_of_pos D hε] at h0
  have h0' : inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSector D.L ε ζ (D.count ε) -
      LLFPTransferEigenvalue D.L ε (D.roots ε hε) ζ • ContinuousLinearMap.id ℂ (LLFPCondSector D.L (D.count ε)))
      ((quantumTransferSector D.L ε ζ (D.count ε) -
        LLFPTransferEigenvalue D.L ε (D.roots ε hε) ζ • ContinuousLinearMap.id ℂ
          (LLFPCondSector D.L (D.count ε))) ψ)) = 0 := h0
  rw [h0', sub_zero] at h
  exact h

end LiebLiniger.FixedPeriod.Conditional
