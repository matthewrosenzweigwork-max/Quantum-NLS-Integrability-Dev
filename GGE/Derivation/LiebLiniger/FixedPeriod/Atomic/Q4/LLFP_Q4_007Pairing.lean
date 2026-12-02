import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_018Physical
import LiebLiniger.FixedPeriod.Quantum.Q2027CompactProduct
import LiebLiniger.FixedPeriod.Quantum.Q4005PhysicalPoissonSeries
import LiebLiniger.FixedPeriod.Quantum.Q4004ArbitraryMassSummability

/-! LLFP-Q4-007 (support): the first Poisson kernels are compact, the `r = 0` kernel vanishes, and the
Fock pairing of a fixed-number vector with a sector block.

Source: frozen TeX Proposition `fld:prop:stationarity` (proof, lines 1130-1140) and Lemma
`fld:lem:commutator`.  The quantum object `Wick_ε({τ_ζ,b})` restricted to the particle-number sector
`n` is `transferPoissonWickSectorSeries L ε ζ B n : Sym^n →L Sym^{n+q-p}` (Q4-005), the sum over the
transfer degree `r` of the sector blocks of `q4001FirstPoissonKernel (coefficient r) B`.  The
expectation in `ψ ∈ Sym^N` is the Fock-space pairing of `ψ` (placed in sector `N`) with the image
(placed in sector `N+q-p`); for `p ≠ q` the two sectors differ and the pairing is `0`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ4007

variable (L : ℝ) [Fact (0 < L)]

/-- The finite-mode kernel of Q4-004: the arbitrary bounded sector kernel `B0` compressed to the
symmetric tensors of the span of the orthonormal modes `e` (both input and output). -/
abbrev finiteModeKernel {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (p q : ℕ)
    (B0 : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q :=
  ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
    (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection

/-- The fixed-number expectation `⟨ψ, T ψ⟩` of a sector map `T : Sym^N → Sym^ℓ`, computed in the Fock
space: `ψ` is placed in sector `N`, `Tψ` in sector `ℓ`. -/
def fockSectorPairing {N ℓ : ℕ}
    (T : SymmetricSector (volume : Measure (AddCircle L)) N →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ℓ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) : ℂ :=
  inner ℂ (lp.single (E := fun n => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ :
      FockSpace (volume : Measure (AddCircle L)))
    (lp.single (E := fun n => SymmetricSector (volume : Measure (AddCircle L)) n) 2 ℓ (T ψ) :
      FockSpace (volume : Measure (AddCircle L)))

/-- `⟨ψ, Wick_ε({τ_ζ,b}) ψ⟩` for `ψ ∈ Sym^N`: the Fock pairing with the Poisson-bracket Wick series
of Q4-005, restricted to the sector `N → N+q-p`. -/
def transferPoissonWickExpectation (ε : ℝ) (ζ : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (N : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) : ℂ :=
  fockSectorPairing L (transferPoissonWickSectorSeries L ε ζ B N) ψ

/-- The first Poisson kernel of two compact physical kernels is compact. -/
theorem q4001FirstPoissonKernel_isCompact {p q r s : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (q4001FirstPoissonKernel (volume : Measure (AddCircle L)) A B) := by
  have h1 := compactKernel_sourceDerivativeContraction_isCompact L p q r s 1 A B hA hB
  have h2 := compactKernel_sourceDerivativeContraction_isCompact L r s p q 1 B A hB hA
  have h2' := (h2.comp_clm
      ((symmetricSectorCast (volume : Measure (AddCircle L))
        (show p + r - 1 = r + p - 1 by omega)).toLinearIsometry.toContinuousLinearMap)).clm_comp
      ((symmetricSectorCast (volume : Measure (AddCircle L))
        (show s + q - 1 = q + s - 1 by omega)).toLinearIsometry.toContinuousLinearMap)
  have h3 := (h1.sub h2').smul (1 / Complex.I)
  exact h3

/-- At transfer degree `0` (a scalar), the first Poisson kernel is `0`. -/
theorem q4001FirstPoissonKernel_transferCoefficient_zero (ζ : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    q4001FirstPoissonKernel (volume : Measure (AddCircle L))
      (transferCoefficientOperator L ζ 0) B = 0 := by
  have h1 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
    (transferCoefficientOperator L ζ 0) B 1 (by simp)
  have h2 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
    B (transferCoefficientOperator L ζ 0) 1 (by simp)
  unfold q4001FirstPoissonKernel
  rw [h1, h2]
  ext x
  simp

end LLFPQ4007
end LiebLiniger.FixedPeriod.Quantum
end
