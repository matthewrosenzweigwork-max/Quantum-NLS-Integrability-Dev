import LiebLiniger.FixedPeriod.Atomic.Q4.LLFP_Q4_007Pairing

/-! LLFP-Q4-007 (support): the Fock pairing as a bounded linear functional of the sector map, its
bound, its identification with the fixed-number Wick expectation of Q2-018 on sector blocks of the
literal output grade, and the termwise expansion of the expectation of the Poisson-bracket Wick
series `Wick_ε({τ_ζ,b})` (Q4-005) from the summability of Q4-004. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ4007

variable (L : ℝ) [Fact (0 < L)]

/-- The pairing with a fixed vector is a bounded linear functional of the sector map. -/
def fockSectorPairingCLM {N ℓ : ℕ}
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :
    (SymmetricSector (volume : Measure (AddCircle L)) N →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ℓ) →L[ℂ] ℂ :=
  (innerSL ℂ (lp.single (E := fun n => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ :
      FockSpace (volume : Measure (AddCircle L)))).comp
    ((lp.singleContinuousLinearMap ℂ
        (fun n => SymmetricSector (volume : Measure (AddCircle L)) n) 2 ℓ).comp
      (ContinuousLinearMap.apply ℂ _ ψ))

theorem fockSectorPairingCLM_apply {N ℓ : ℕ}
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N)
    (T : SymmetricSector (volume : Measure (AddCircle L)) N →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ℓ) :
    fockSectorPairingCLM L ψ T = fockSectorPairing L T ψ := rfl

theorem norm_fockSectorPairing_le {N ℓ : ℕ}
    (T : SymmetricSector (volume : Measure (AddCircle L)) N →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ℓ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) (hψ : ‖ψ‖ = 1) :
    ‖fockSectorPairing L T ψ‖ ≤ ‖T‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (lp.single (E := fun n => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ :
      FockSpace (volume : Measure (AddCircle L)))
    (lp.single (E := fun n => SymmetricSector (volume : Measure (AddCircle L)) n) 2 ℓ (T ψ) :
      FockSpace (volume : Measure (AddCircle L)))
  simp only [lp.norm_single (show (0 : ENNReal) < 2 by norm_num)] at h
  calc
    ‖fockSectorPairing L T ψ‖ ≤ ‖ψ‖ * ‖T ψ‖ := h
    _ = ‖T ψ‖ := by rw [hψ, one_mul]
    _ ≤ ‖T‖ * ‖ψ‖ := T.le_opNorm ψ
    _ = ‖T‖ := by rw [hψ, mul_one]

/-- A sector block whose output grade is the literal Wick output grade pairs to exactly the
fixed-number Wick expectation of Q2-018. -/
theorem fockSectorPairing_sourceWickSectorBlock {p q : ℕ} (ε : ℝ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (N ℓ : ℕ) (h : N + q - p = ℓ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :
    fockSectorPairing L (sourceWickSectorBlock (volume : Measure (AddCircle L)) ε A N ℓ) ψ =
      fixedNSectorWickExpectation (volume : Measure (AddCircle L)) ε A N ψ := by
  subst h
  simp only [fockSectorPairing, sourceWickSectorBlock,
    fixedNSectorWickExpectation]
  rfl

/-- The expectation of the Poisson-bracket Wick series is the sum of the expectations of its terms,
whenever the sector-block series is summable (Q4-004). -/
theorem transferPoissonWickExpectation_eq_tsum (ε : ℝ) (ζ : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (N : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N)
    (hs : Summable (fun r : ℕ => sourceWickSectorBlock (volume : Measure (AddCircle L)) ε
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) N (N + q - p))) :
    transferPoissonWickExpectation L ε ζ B N ψ =
      ∑' r : ℕ, fockSectorPairing L (sourceWickSectorBlock (volume : Measure (AddCircle L)) ε
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L ζ r) B) N (N + q - p)) ψ := by
  have h := (hs.hasSum.mapL (fockSectorPairingCLM L ψ)).tsum_eq
  exact h.symm

end LLFPQ4007
end LiebLiniger.FixedPeriod.Quantum
end
